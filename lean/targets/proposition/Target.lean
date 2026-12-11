import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (n degree : ℕ) (G : SimpleGraph (Fin n)),
    (degree = 6 ∨ degree = 8) ∧
    3 ≤ n ∧
    G.Connected ∧
    (∀ removed : Fin n, (G.induce {v : Fin n | v ≠ removed}).Connected) ∧
    (∀ v : Fin n, Nat.card {u : Fin n // G.Adj v u} = degree) ∧
    Even (Nat.card {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}) ∧
    ¬ (∃ (cycleCount : ℕ) (length : Fin cycleCount → ℕ)
        (vertex : (i : Fin cycleCount) → Fin (length i) → Fin n),
      let next (i : Fin cycleCount) (j : Fin (length i)) : Fin (length i) :=
        ⟨(j.val + 1) % length i, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
      let usesEdge (i : Fin cycleCount) (u v : Fin n) : Prop :=
        ∃ j : Fin (length i),
          (vertex i j = u ∧ vertex i (next i j) = v) ∨
          (vertex i j = v ∧ vertex i (next i j) = u)
      (∀ i : Fin cycleCount,
        4 ≤ length i ∧ Even (length i) ∧ Function.Injective (vertex i)) ∧
      (∀ (i : Fin cycleCount) (j : Fin (length i)),
        G.Adj (vertex i j) (vertex i (next i j))) ∧
      (∀ (u v : Fin n), u < v → G.Adj u v → ∃! i : Fin cycleCount, usesEdge i u v))
