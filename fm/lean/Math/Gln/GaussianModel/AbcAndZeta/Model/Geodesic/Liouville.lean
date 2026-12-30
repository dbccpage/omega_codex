import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.ValuedPoints.Segments
import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.NormedPlane.Minimal
import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.ValuedPoints.Smoothing
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Main

open Finset Filter Real Topology

namespace Tensor

open Classes

variable {O : Type} [NormedDomain O]

namespace GeodesicFunctional

open Functional

variable {F : GeodesicFunctional O}

variable (F) in
def ObeysLiouville : Prop :=
  ∀ 𝒱 : WeightedValuedPoints O, 𝒱.adelicLogBounds (P := Plane) F.logBounds ⊆ F.logBounds

theorem IsMinimal.obeysLiouville (hF : F.IsMinimal) : F.ObeysLiouville := by
  intro 𝒱
  set U := 𝒱.adelicLogBounds (P := Plane) F.logBounds
  have invariant (q) (hq : q ∈ U) (a) : (.push (· + a) q.1, q.2) ∈ U :=
    𝒱.push_mem_adelicLogBounds hq fun z hz => by simpa [F.comap_add_const] using hz
  have short (f : Functional O Plane) (below : U ⊆ f.logBounds) (v p) :
      f.dist p (p + v) ≤ F.norm v + 𝒱.massCoeff := by
    simpa [F.dist_eq_norm_sub] using 𝒱.dist_le below p (p + v)
  obtain ⟨H, below : U ⊆ H.logBounds, dist_eq⟩ := exists_le_logBounds_dist_eq invariant short
    fun _ _ _ => exists_le_logBounds_sum_dist F.dist_eq_norm_sub
  have same : H.dist = F.dist := funext₂ fun p q => by rw [dist_eq, F.dist_eq_norm_sub]
  suffices le : H ≤ F.toFunctional from fun q hq => (hF.le_of_le same le q.1).trans (below hq)
  refine fun a => le_of_forall_lt_exp (F.nonneg a) fun x lt => ?_
  obtain ⟨h, mass : (a, h) ∈ logMassBounds O Plane⟩ := a.exists_mem_logMassBounds
  have kroneckerWithIdentity (t : ℝ) (ht : 1 ≤ t) : H a ≤ exp (x + 𝒱.massCoeff * h / t) := by
    have pos := one_pos.trans_le ht
    have bound : F.comap (t • id) a ≤ exp (x * t) := by
      grw [hF.isHomogeneous.comap_smul id a pos, F.comap_id, lt, exp_mul]
      exact F.nonneg a
    have priced : (.push (t • id) a, x * t + 𝒱.massCoeff * h) ∈ U :=
      𝒱.add_massCoeff_mul_mem_adelicLogBounds bound (push_mem_logMassBounds mass _)
    refine (rpow_le_rpow_iff (H.nonneg a) (exp_nonneg _) pos).1 ?_
    calc H a ^ t ≤ H.comap (t • id) a := by
          simpa using! (F.ofDistEq H same).rpow_le_comap_smul id a ht
      _ ≤ exp (x * t + 𝒱.massCoeff * h) := (below priced :)
      _ = _ := by rw [← exp_mul, add_mul, div_mul_cancel₀ _ pos.ne']
  have limit : Tendsto (fun t => exp (x + 𝒱.massCoeff * h / t)) atTop (𝓝 (exp x)) := by
    simpa using ((tendsto_id.const_div_atTop _).const_add x).rexp
  exact ge_of_tendsto limit ((eventually_ge_atTop 1).mono kroneckerWithIdentity)

end GeodesicFunctional

theorem exists_obeysLiouville (O : Type) [NormedDomain O] :
    ∃ F : GeodesicFunctional O, F.IsCurved ∧ F.IsHomogeneous ∧ F.ObeysLiouville :=
  have ⟨F, curveThetaIntegral, minimal⟩ := (PlaneNet.hasNonTreeFunctional O).exists_isCurved_isMinimal
  ⟨F, curveThetaIntegral, minimal.isHomogeneous, minimal.obeysLiouville⟩

end Tensor
