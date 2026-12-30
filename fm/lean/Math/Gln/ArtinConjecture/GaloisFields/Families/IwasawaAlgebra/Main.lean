import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.ArithmeticCharacterExt
set_option autoImplicit false
open Filter ArtinGalois.Fam
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.weightRingImplication_holds : ArtinGalois.Fam.WeightRingImplication := by
  intro _ hA B D c
  obtain ⟨hW, m, ⟨b⟩⟩ := ArtinGaloisProofs.F8R_S.exists_weightGroup_equiv_padicInt_pi D
  have hok : ∀ c : ArtinGalois.Fam.Coef B, ArtinGaloisProofs.F8R_S.CoefficientRingFacts c := ArtinGaloisProofs.F8R_S.ok_of_coefficientRingProperties hA
  exact ⟨⟨m, ⟨b⟩⟩, ArtinGaloisProofs.F8R_S.exists_lim (hok c).fin, fun χ => ArtinGaloisProofs.F8R_S.exists_points hok c χ,
    fun μ δ hμ hδ => ArtinGaloisProofs.F8R_S.exists_arith μ δ hμ hδ b, fun χ χ' => ArtinGaloisProofs.F8R_S.arith_ext,
    fun β => ArtinGaloisProofs.F8R_S.exists_base hok β, fun G _ _ _ x => ArtinGaloisProofs.F8R_S.exists_iwLim (hok c).fin x⟩
