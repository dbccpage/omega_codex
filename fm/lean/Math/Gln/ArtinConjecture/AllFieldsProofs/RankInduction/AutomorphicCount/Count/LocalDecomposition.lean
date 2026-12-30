import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.SplitPlaceElements.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem splitPlaceDecomposition_holds : SplitPlaceDecomposition := by
  unfold SplitPlaceDecomposition
  intro k _ _ n unr so w hw hn hc
  let := UnitaryBaseChange.DefiniteFrameBoxes.dS k n
  have := UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra k n
  intro Z
  have sp : ∀ x, Z.gl hw (UnitaryBaseChange.prW w (unitaryElementAtSplitPlace Z w hw x).1) = x ∧
      ∀ u, u ≠ w → u ≠ UnitaryLift.cP w → UnitaryBaseChange.prW u (unitaryElementAtSplitPlace Z w hw x).1 = 1 :=
    fun x => Classical.epsilon_spec (ArtinAllFieldsProofs.SplitPlaceComponent.exists_gl Z w hw hc x)
  have at_w : ∀ g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), UnitaryBaseChange.prW w (unitaryElementAtSplitPlace Z w hw (Z.gl hw (UnitaryBaseChange.prW w g.1))).1 = UnitaryBaseChange.prW w g.1 :=
    fun g => ArtinAllFieldsProofs.SplitPlaceComponent.gl_inj Z hw (sp _).1
  refine ⟨fun x => (sp x).1, fun x => (sp x).2, fun x y => ?_, fun x => ?_, fun g => ?_, fun x h h1 h2 => ?_,
    fun γ h => ArtinAllFieldsProofs.SplitPlaceComponent.eq_one_of_localComponent_rationalPoint_eq_one w h⟩
  · refine ArtinAllFieldsProofs.SplitPlaceComponent.eq_of Z w (ArtinAllFieldsProofs.SplitPlaceComponent.gl_inj Z hw ?_) fun u h1 h2 => ?_
    · rw [Subgroup.coe_mul, map_mul, map_mul, (sp _).1, (sp x).1, (sp y).1]
    · rw [Subgroup.coe_mul, map_mul, (sp _).2 u h1 h2, (sp x).2 u h1 h2, (sp y).2 u h1 h2, mul_one]
  · rw [Z.K_spl w hw]
    show Z.gl hw _ ∈ _ ↔ _
    rw [(sp x).1]
  · refine ⟨(unitaryElementAtSplitPlace Z w hw (Z.gl hw (UnitaryBaseChange.prW w g.1)))⁻¹ * g, ?_, ?_, by group⟩
    · rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, at_w, inv_mul_cancel]
    · rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, ArtinAllFieldsProofs.SplitPlaceComponent.localComponent_conjPlace_eq Z w (at_w g), inv_mul_cancel]
  · refine Subtype.ext (Z.ext _ _ fun u => ?_)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
    by_cases e1 : u = w
    · rw [e1, h1, one_mul, mul_one]
    by_cases e2 : u = UnitaryLift.cP w
    · rw [e2, h2, one_mul, mul_one]
    rw [(sp x).2 u e1 e2, one_mul, mul_one]

end ArtinAllFieldsProofs.EligibleFormCount.Count
