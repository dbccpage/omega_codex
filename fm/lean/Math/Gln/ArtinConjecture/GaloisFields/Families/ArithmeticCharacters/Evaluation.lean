import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticCharacters.Statement
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.CharacterPoint
set_option autoImplicit false
open Filter ArtinGalois.Fam
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.ArithmeticCharacterExtension.pEv_holds : ArtinGalois.Fam.ArithmeticCharacterExtension.PEv := by
  intro B D A c hO η hη
  have : ArtinSoluble.IsFiniteZpModule B.p A.Wax :=
    ArtinSoluble.IsFiniteZpModule.of_equiv (ContinuousMulEquiv.refl (Multiplicative (Fin _ → ℤ_[B.p])))
  obtain ⟨f, hf, -⟩ := ArtinGaloisProofs.F8R_S.existsUnique_characterEvaluation (fun c => ArtinGaloisProofs.F8R_S.ok_of_coefficientRingProperties hO c) c hη
  exact ⟨f, hf.1, hf.2.1⟩
