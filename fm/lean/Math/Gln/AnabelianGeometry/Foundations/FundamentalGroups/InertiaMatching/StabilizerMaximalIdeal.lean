import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricInertia.ConjugateInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.ResidueActionReduction

noncomputable section

namespace PadicSections
namespace G

theorem automorphismKeepsMaximalIdeal_holds : AutomorphismKeepsMaximalIdeal := by
  intro M _ g W hgW e he
  rw [glGeoA1_lt_iff] at he ⊢
  refine ⟨(hgW e).2 he.1, fun h0 hi => ?_⟩
  have h0' : e ≠ 0 := fun h => h0 (by rw [h, map_zero])
  apply he.2 h0'
  rw [← hgW, map_inv₀]
  exact hi

theorem sbResTop_holds : SbResTop := by
  intro k M _ _ _ E W hE hA
  have hv : Valuation.Integers W.valuation W :=
    ⟨Subtype.val_injective, fun x => W.valuation_le_one x,
      fun r hr => ⟨⟨r, (W.valuation_le_one_iff r).1 hr⟩, rfl⟩⟩
  let f : E →+* W :=
    { toFun := fun e => ⟨(e : M), hE e.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra E W := f.toAlgebra
  have : IsScalarTower E W M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine eq_top_iff.2 fun x _ => ?_
  have hxE : IsIntegral E x := (hA.isAlgebraic x).isIntegral
  have hxW : IsIntegral W x := hxE.tower_top
  exact (W.valuation_le_one_iff x).1 (hv.isIntegral_iff_v_le_one.1 hxW)

end G
end PadicSections

end
