import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralLeibnizRule
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
open scoped TensorProduct

theorem twist_props {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : Scal O} {G : Type} [CommGroup G]
    [TopologicalSpace G] [IsFiniteZpModule p G] (ξ : G →ₜ* Multiplicative ℤ_[p]) :
    (∀ x y, algebraMap O E.Λ (padicIntHom p O (ξ (x * y)).toAdd) =
      algebraMap O E.Λ (padicIntHom p O (ξ x).toAdd) + algebraMap O E.Λ (padicIntHom p O (ξ y).toAdd)) ∧
    (∀ n : ℕ, ∃ U : OpenSubgroup G, ∀ u ∈ U, algebraMap O E.Λ (padicIntHom p O (ξ u).toAdd) ∈ maximalIdeal E.Λ ^ n) ∧
    (∀ g, ξ g = 1 → algebraMap O E.Λ (padicIntHom p O (ξ g).toAdd) = 0) := by
  refine ⟨fun x y => by rw [map_mul, toAdd_mul, map_add, map_add], fun n => ?_, fun g hg => by
    rw [hg, toAdd_one, map_zero, map_zero]⟩
  have hV : {z : Multiplicative ℤ_[p] | Multiplicative.toAdd z ∈ Ideal.span {(p : ℤ_[p]) ^ n}} ∈ nhds (1 : Multiplicative ℤ_[p]) := by
    have hb : Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(n : ℤ))) ∈ nhds (0 : ℤ_[p]) :=
      Metric.closedBall_mem_nhds _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    have := continuous_toAdd.continuousAt (x := (1 : Multiplicative ℤ_[p])) |>.preimage_mem_nhds (by rw [toAdd_one]; exact hb)
    refine Filter.mem_of_superset this fun z hz => ?_
    have hz' : ‖Multiplicative.toAdd z‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by simpa using hz
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 hz'
  have hW := (map_continuous ξ).continuousAt (x := (1 : G)) |>.preimage_mem_nhds (by rw [map_one ξ]; exact hV)
  obtain ⟨U, hU⟩ := exists_openSubgroup_le (p := p) hW
  refine ⟨U, fun u hu => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hU hu)
  rw [← hc, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p E.Λ) n)
end ArtinAllFieldsProofs.KuranishiAtP
