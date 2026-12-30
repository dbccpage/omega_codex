import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.IsobaricSums
set_option autoImplicit false
open NumberField Filter
open ArtinGalois.Par

theorem ArtinGalois.ComparisonReductions.nComp_holds : ArtinGalois.ComparisonReductions.NComp := by
  intro _ _ hL hB a ε r h F _ _ S hS
  have hw : AutomorphicRepresentation.WellDefined r := (hL.fn.1.2.2 a ε r h).1
  obtain ⟨⟨-, hfl, hmo, hex⟩, ⟨-, -, hsat, -, -, -⟩, -, -, -, hmain, -⟩ := hL.ck
  have hop : WeilDeligneDictionary.Operations := hmain.1
  have hbr : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison := hB
  have hΦ : ∀ v : RamanujanSelberg.Pl F, ∃ Φ : (LocalCorrespondence.lf v).W, LocalCorrespondence.LF.deg Φ = -1 := fun v => (hL.fn.1.1.2.1.1 (LocalCorrespondence.lf v)).2.2
  choose π hπ using fun i => ArtinGaloisProofs.e_comp.ex_rep hfl (S.f i) (hS i)
  choose θ hθ using fun i => ArtinGaloisProofs.e_comp.ex_theta hw hfl hsat h hbr (hπ i)
  refine ⟨ArtinGaloisProofs.e_comp.sum_ex hop S θ hθ, fun φ hφ => ⟨ArtinGaloisProofs.e_comp.sum_rank hφ,
    ArtinGaloisProofs.e_comp.sum_dat hfl hmo hsat h hΦ hS hφ, ArtinGaloisProofs.e_comp.detOK_of_ofSum hw hfl hmo hsat hex hbr hop h hS hφ,
    fun ψ hψ => ArtinGaloisProofs.e_comp.sum_unique hw hfl hmo hbr hop hφ hψ⟩⟩
