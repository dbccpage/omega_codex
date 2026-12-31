import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataExistence.ProductXi
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataExistence.SpecialFibreClosed
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EmbeddingComponentSubfield
open PadicHodge PadicHodge.O ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

def mkK (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) :
    DistinguishedElementData B.𝒦 E :=
  { ξ := ArtinAllFieldsProofs.SpecialFibreStepConstruction.componentXiElement B
    j := ArtinAllFieldsProofs.SpecialFibreStepConstruction.jK
    u := B.x
    nice := ArtinAllFieldsProofs.SpecialFibreStepConstruction.nice_componentXiElement B
    ker := fun σ τ f hl hf => by
      rw [hf.eq]
      exact ⟨ArtinAllFieldsProofs.SpecialFibreStepConstruction.theta_componentXiElement B hE hl, fun r hr h0 => ArtinAllFieldsProofs.SpecialFibreStepConstruction.ker_b B hE hl hr h0⟩
    prod := ArtinAllFieldsProofs.SpecialFibreStepConstruction.prod_componentXiElement_associated_one_tmul_xi B hE
    u0 := (ArtinAllFieldsProofs.SpecialFibreStepConstruction.specialFibre_B B).ne
    u1 := (ArtinAllFieldsProofs.SpecialFibreStepConstruction.specialFibre_B B).lt
    act := ArtinAllFieldsProofs.SpecialFibreStepConstruction.associated_red_componentXiElement B
    inact := ArtinAllFieldsProofs.SpecialFibreStepConstruction.isUnit_red_componentXiElement_of_ne B
    fix := fun g hg hu τ => ArtinAllFieldsProofs.SpecialFibreStepConstruction.galois_fixes_componentXiElement B hE hg hu τ
    S := ArtinAllFieldsProofs.SpecialFibreStepConstruction.BreuilKisinImageInTilt (ArtinAllFieldsProofs.SpecialFibreStepConstruction.WittSubringOfBase B) B.x
    isDiscreteValuationRing₈ := ArtinAllFieldsProofs.SpecialFibreStepConstruction.specialFibre_isDiscreteValuationRing (ArtinAllFieldsProofs.SpecialFibreStepConstruction.hWB B) (ArtinAllFieldsProofs.SpecialFibreStepConstruction.specialFibre_B B)
    uS := ArtinAllFieldsProofs.SpecialFibreStepConstruction.self_mem_breuilKisinImageInTilt (ArtinAllFieldsProofs.SpecialFibreStepConstruction.hWB B) (ArtinAllFieldsProofs.SpecialFibreStepConstruction.specialFibre_B B)
    unifS := ArtinAllFieldsProofs.SpecialFibreStepConstruction.u_irr (ArtinAllFieldsProofs.SpecialFibreStepConstruction.hWB B) (ArtinAllFieldsProofs.SpecialFibreStepConstruction.specialFibre_B B)
    frobS := fun _ hy => ArtinAllFieldsProofs.SpecialFibreStepConstruction.frobenius_mem_breuilKisinImageInTilt B hy
    piS := fun _ hy => ArtinAllFieldsProofs.SpecialFibreStepConstruction.constantTerm_mem_breuilKisinImageInTilt B hy
    fixes_series_ring := fun _ hg hu _ hr => ArtinAllFieldsProofs.SpecialFibreStepConstruction.fixes_series_ring' B hg hu hr
    fixS := fun _ hg hu _ hy => ArtinAllFieldsProofs.SpecialFibreStepConstruction.galois_fixes_breuilKisinImageInTilt B hg hu hy
    cst := fun ψ y hy hp => ArtinAllFieldsProofs.SpecialFibreStepConstruction.cst' B hE ψ y hy hp
    ξS := ArtinAllFieldsProofs.SpecialFibreStepConstruction.xiK_breuilKisinCoeffSubmodule B hE
    redS := fun ψ _ hr => ArtinAllFieldsProofs.SpecialFibreStepConstruction.red_mem_breuilKisinImageInTilt B hE ψ hr
    liftS := fun b hb => ArtinAllFieldsProofs.SpecialFibreStepConstruction.exists_breuilKisin_lift_of_red B b hb hE
    unitS := fun _ hr hu => ArtinAllFieldsProofs.SpecialFibreStepConstruction.exists_breuilKisin_inv_of_isUnit_red B hE hr hu }

theorem stepData_u_eq_base_x (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) :
    (mkK B ϖ hE).u = B.x := rfl

theorem eq_of_theta_stepData_xi_eq_zero (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    {i j : SgK B.𝒦 E} (h : thS (ArtinAllFieldsProofs.SpecialFibreStepConstruction.σOf i) ((mkK B ϖ hE).ξ j) = 0) : i = j :=
  ArtinAllFieldsProofs.SpecialFibreStepConstruction.tau_eq B hE h

theorem chosenEmbedding_lies_over (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (i : SgK B.𝒦 E) :
    Lies (ArtinAllFieldsProofs.SpecialFibreStepConstruction.σOf i) i := ArtinAllFieldsProofs.SpecialFibreStepConstruction.σOf_lies i

end ArtinAllFieldsProofs.EmbeddingComponentSubfield
