import MUB.CombinatorialGluing

namespace MUB.CombinatorialGluing

/-- A quartet has six indexed transitions. One locally excluded pair suffices. -/
theorem noFourOfTransitionLanding {Basis : Type} (mu covered : Basis → Basis → Prop)
    (landing : ∀ B : Fin 4 → Basis, PairwiseMU mu B →
      ∃ i j : Fin 4, i < j ∧ covered (B i) (B j))
    (localExclusion : ∀ a b c d, covered a b →
      mu a c → mu b c → mu a d → mu b d → ¬ mu c d) :
    NoFourMUB6 mu := by
  intro ⟨B, hB⟩
  obtain ⟨i, j, hij, hcov⟩ := landing B hB
  have rest : ∀ i j : Fin 4, i < j → ∃ k l : Fin 4,
      i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l := by decide
  obtain ⟨k, l, hik, hjk, hil, hjl, hkl⟩ := rest i j hij
  exact localExclusion _ _ _ _ hcov (hB i k hik) (hB j k hjk)
    (hB i l hil) (hB j l hjl) (hB k l hkl)

#print axioms noFourOfTransitionLanding

end MUB.CombinatorialGluing
