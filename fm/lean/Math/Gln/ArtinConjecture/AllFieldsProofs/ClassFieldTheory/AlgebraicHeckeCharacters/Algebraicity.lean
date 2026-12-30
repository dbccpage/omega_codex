import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleCharacters.AlgebraicValues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

theorem ArtinAllFieldsProofs.Z.G.algOfEqAll_holds : ArtinAllFieldsProofs.Z.G.AlgOfEqAll := by
  intro p _ ι K _ _ S η k χ ⟨n, hn⟩ h
  refine ⟨⟨n, fun y hy => ?_⟩, fun y => ?_⟩
  · rw [h y, hn y hy]
    simp
  · rw [ArtinAllFieldsProofs.Z.sm, h y, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one, mul_one]
    intro σ _
    rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.emb_ne_zero σ y))]
