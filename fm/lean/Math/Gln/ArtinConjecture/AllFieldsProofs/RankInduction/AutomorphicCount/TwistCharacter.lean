import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.Existence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem e1a {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k)
    (hN : p - 1 ∣ 2 * C.b) (hp : p < C.N) (hw : 2 * (p ^ 2 - 1) ∣ w) (ι : PadicAlgCl p ≃+* ℂ) (f : RamanujanSelberg.Form k)
    (r : DworkFamily.St.Rep p C.N) (hL : Linked C k w ι f r) : ∃ χ, TwChar C k r χ := by
  obtain ⟨D⟩ := ArtinAllFieldsProofs.DeterminantTwistingCharacter.AlgebraicHeckeCharacterData.data hk hL
  obtain ⟨T⟩ := ArtinAllFieldsProofs.DeterminantTwistingCharacter.FiniteOrderTwistCharacter.exists_th D hk hw
  exact ArtinAllFieldsProofs.DeterminantTwistingCharacter.TwistingCharacterExistence₂.exists_chi hk hw hp hL T

end ArtinAllFieldsProofs.EligibleFormCount
