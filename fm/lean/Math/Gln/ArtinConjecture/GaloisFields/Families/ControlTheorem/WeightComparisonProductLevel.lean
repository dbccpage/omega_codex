import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.FiniteModel
import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.IntegralFormControl
import Gln.ArtinConjecture.GaloisFields.Families.ControlTheorem.IntegralFormTensorSpan
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightLatticeComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem productLevelComparison_of (hR : ProductLevelRestriction) (hL : IntegralFormModuleComparison) : ProductLevelComparison := by
  unfold ProductLevelComparison
  intro B D c lam W ε cc U Uw _ _ hAct hLev hUle hε
  have hcl : ClassAt2 D c cc (WeylModuleLattice (CoeffIntegerSubring c) W) ε U Uw := ⟨Vlam_integral_form_of_tensor_span c W, hAct, hLev, hUle, hε⟩
  obtain ⟨hMajorantActionUnitary, hres⟩ := hR B D c cc lam W (WeylModuleLattice (CoeffIntegerSubring c) W) ε U Uw hcl
  obtain ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, hwt, he, hint, hl6⟩ :=
    hL B D c lam W (WeylModuleLattice (CoeffIntegerSubring c) W) U Uw (Vlam_integral_form_of_tensor_span c W) hLev hMajorantActionUnitary
  obtain ⟨h, hinj, hT⟩ := hres D.β
  obtain ⟨h', hinj', hT'⟩ := hl6 D.β
  refine ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, hwt, he, hint, h'.comp h, hinj'.comp hinj, ?_⟩
  intro w j ψ hψ ϖ hϖ t ht φp hφ x
  obtain ⟨T', hT'top, hcomm⟩ := hT w j ψ hψ
  exact (congrArg h' (hcomm x)).trans (hT' w j T' hT'top ϖ hϖ t ht φp hφ (h x))
end ArtinGaloisProofs.WeightLatticeComparison
