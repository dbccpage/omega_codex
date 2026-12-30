import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRochDuality.Defs

universe u

namespace PadicSections
namespace K

open B

theorem riemann_roch_of_linear_forms (hB : V.CurveBasicProperties.{u}) (hR : RiemannRochLargeDegree.{u}) (hMul : MulMapsOrderBoundedSum.{u})
    (hD : CodimEqIndexOfSpeciality.{u}) (hK : ExistsMaximalDivisorOfForm.{u}) (hS : AnnihilatorEqRiemannRochSmul.{u}) : V.RiemannRochAlgClosed.{u} := by
  intro k F _ _ _ _ hF g hg
  obtain ⟨-, -, -, -, hinf, -, -⟩ := hB k F hF
  have : Nonempty (HPlace k F) := Infinite.nonempty _
  obtain ⟨P0⟩ := (inferInstance : Nonempty (HPlace k F))
  obtain ⟨K, ω, hω0, hωK, hmax⟩ := hK hB hR k F hF P0
  refine ⟨K, fun D => ?_⟩
  have hmem : ∀ f ∈ LSp (K - D), DualMulLeft f ω ∈ OrderBoundedSumAnnihilator P0 D := by
    intro f hf
    rw [OrderBoundedSumAnnihilator, Submodule.mem_dualAnnihilator]
    intro x hx
    have h := hMul k F P0 D (K - D) f x hf hx
    rw [add_sub_cancel] at h
    exact (Submodule.mem_dualAnnihilator _).1 hωK _ h
  let φ : LSp (K - D) →ₗ[k] OrderBoundedSumAnnihilator P0 D :=
    { toFun := fun f => ⟨DualMulLeft f.1 ω, hmem f.1 f.2⟩
      map_add' := fun f f' => by
        ext x; simp [DualMulLeft, add_mul]
      map_smul' := fun c f => by
        ext x; simp [DualMulLeft] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    by_contra hne
    have hf0 : (f : F) ≠ 0 := fun h => hne (Subtype.ext h)
    apply hω0
    ext y
    have := congrArg (fun w : OrderBoundedSumAnnihilator P0 D => (w : Module.Dual k F) ((f : F)⁻¹ * y)) hf
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, DualMulLeft, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulLeft_apply, ZeroMemClass.coe_zero,
      LinearMap.zero_apply] at this
    rw [← mul_assoc, mul_inv_cancel₀ hf0, one_mul] at this
    simpa using this
  have hsurj : Function.Surjective φ := by
    rintro ⟨ω', hω'⟩
    obtain ⟨f, hf, rfl⟩ := hS hB hR k F hF P0 K ω hω0 hωK hmax D ω' hω'
    exact ⟨⟨f, hf⟩, rfl⟩
  let e := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  obtain ⟨hfin, hdim⟩ := hD hB hR k F hF g hg P0 D
  have h1 : Module.finrank k (LSp (K - D)) = Module.finrank k (OrderBoundedSumAnnihilator P0 D) :=
    e.finrank_eq
  have h2 : Module.finrank k (OrderBoundedSumAnnihilator P0 D) = Module.finrank k (F ⧸ OrderBoundedSumSubmodule P0 D) := by
    rw [OrderBoundedSumAnnihilator, ← (Submodule.dualQuotEquivDualAnnihilator (OrderBoundedSumSubmodule P0 D)).finrank_eq]
    exact Subspace.dual_finrank_eq
  rw [h1, h2, hdim, IndexOfSpeciality]
  ring

end K
end PadicSections
