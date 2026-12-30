import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.Factorization
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.ReductionModPrime
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.RelationVector
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.VectorQuotient

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W : Subgroup F} {L : SurfaceTowerFloor p ρ W} {V : Subgroup F}
open MvPowerSeries

theorem ex_cl_rel (L : SurfaceTowerFloor p ρ W) : cl L L.rel = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _)

theorem ex_cl_zero (L : SurfaceTowerFloor p ρ W) (z : L.P) (h : cl L z = 0) : ∃ c : padicIntMvPowerSeries p L.h, z = c • L.rel := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp h)
  exact ⟨c, hc.symm⟩

theorem ex_cl_surj (L : SurfaceTowerFloor p ρ W) (t : TT L) : ∃ z : L.P, cl L z = t := Submodule.mkQ_surjective _ t

theorem ex_X_rel (A : Act L V) (i : Fin L.h) :
    ∃ c : L.P, (X i : padicIntMvPowerSeries p L.h) = ∑ j : ProPSurfaceGroupDuality.Gen L.g 0, c j * L.rel j := by
  obtain ⟨y, hy⟩ := exists_quotBoundary_chain_eq_X A i
  obtain ⟨k, hk⟩ := ex_cl_surj L (A.D y)
  rw [← hk, A.degree_class] at hy
  have hm : (X i : padicIntMvPowerSeries p L.h) ∈ Ideal.span (Set.range L.rel) := by
    rw [← hy]
    show ∑ j : ProPSurfaceGroupDuality.Gen L.g 0, ((L.u j : padicIntMvPowerSeries p L.h) - 1) * k j ∈ Ideal.span (Set.range L.rel)
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
    rcases j with j | j | j
    · obtain ⟨v, hv⟩ := relationVector_snd_eq_unit_mul L.u j
      exact (Ideal.unit_mul_mem_iff_mem _ v.isUnit).mp (Ideal.subset_span ⟨ProPSurfaceGroupDuality.gb j, hv⟩)
    · obtain ⟨v, hv⟩ := relationVector_fst_eq_unit_mul L.u j
      exact (Ideal.unit_mul_mem_iff_mem _ v.isUnit).mp (Ideal.subset_span ⟨ProPSurfaceGroupDuality.ga j, hv⟩)
    · exact j.elim0
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  exact ⟨c, hc.symm⟩

theorem ex_X_rel_red (A : Act L V) (i : Fin L.h) : ∃ c : ProPSurfaceGroupDuality.Gen L.g 0 → MvPowerSeries (Fin L.h) (ZMod p),
    X i = ∑ j : ProPSurfaceGroupDuality.Gen L.g 0, c j * ex_red L.h (L.rel j) := by
  obtain ⟨c, hc⟩ := ex_X_rel A i
  refine ⟨fun j => ex_red L.h (c j), ?_⟩
  rw [← ex_red_X, hc, map_sum]
  simp only [map_mul]

theorem ex_mp_iff (L : SurfaceTowerFloor p ρ W) (y : L.P) : (∃ s : TT L, cl L y = (p : padicIntMvPowerSeries p L.h) • s) ↔
    ∃ c : MvPowerSeries (Fin L.h) (ZMod p), ∀ j : ProPSurfaceGroupDuality.Gen L.g 0,
      ex_red L.h (y j) = c * ex_red L.h (L.rel j) := by
  have hp : ex_red L.h (p : padicIntMvPowerSeries p L.h) = 0 := (ex_red_eq_zero _).mpr dvd_rfl
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨z, rfl⟩ := ex_cl_surj L s
    obtain ⟨c, hc⟩ := ex_cl_zero L (y - (p : padicIntMvPowerSeries p L.h) • z) (by rw [map_sub, map_smul, hs, sub_self])
    refine ⟨ex_red L.h c, fun j => ?_⟩
    have := congrArg (ex_red L.h) (congrFun hc j)
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hp, zero_mul, sub_zero] using this
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := ex_red_surj c
    have hd : ∀ j : ProPSurfaceGroupDuality.Gen L.g 0, (p : padicIntMvPowerSeries p L.h) ∣ y j - c * L.rel j := by
      intro j
      rw [← ex_red_eq_zero, map_sub, map_mul, hc, sub_self]
    choose q hq using hd
    have e : y = (p : padicIntMvPowerSeries p L.h) • (q : L.P) + c • L.rel := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hq j
    exact ⟨cl L q, by rw [e, map_add, map_smul, map_smul, ex_cl_rel, smul_zero, add_zero]⟩

theorem ex_T1 (A : Act L V) (hh : 2 ≤ L.h) (a : padicIntMvPowerSeries p L.h) (ha : ¬ (p : padicIntMvPowerSeries p L.h) ∣ a) (t s : TT L)
    (h : a • t = (p : padicIntMvPowerSeries p L.h) • s) : ∃ s' : TT L, t = (p : padicIntMvPowerSeries p L.h) • s' := by
  obtain ⟨y, rfl⟩ := ex_cl_surj L t
  obtain ⟨c, hc⟩ := (ex_mp_iff L (a • y)).mp ⟨s, by rw [map_smul, h]⟩
  simp only [Pi.smul_apply, smul_eq_mul, map_mul] at hc
  have ha' : ex_red L.h a ≠ 0 := fun e => ha ((ex_red_eq_zero a).mp e)
  obtain ⟨c0, h0⟩ := ex_X_rel_red A ⟨0, by omega⟩
  obtain ⟨c1, h1⟩ := ex_X_rel_red A ⟨1, by omega⟩
  refine (ex_mp_iff L y).mpr (ex_prop (by simp) (fun j => ex_red L.h (L.rel j)) (fun j => ex_red L.h (y j))
    c0 c1 h0 h1 fun i j => ?_)
  apply mul_left_cancel₀ ha'
  linear_combination ex_red L.h (L.rel j) * hc i - ex_red L.h (L.rel i) * hc j

theorem ex_T2 (A : Act L V) {i0 i1 i2 : Fin L.h} (h01n : i0 ≠ i1) (h02n : i0 ≠ i2) (h12n : i1 ≠ i2)
    (f0 f1 f2 : TT L)
    (h01 : ∃ s : TT L, (X i0 : padicIntMvPowerSeries p L.h) • f1 - (X i1 : padicIntMvPowerSeries p L.h) • f0 = (p : padicIntMvPowerSeries p L.h) • s)
    (h02 : ∃ s : TT L, (X i0 : padicIntMvPowerSeries p L.h) • f2 - (X i2 : padicIntMvPowerSeries p L.h) • f0 = (p : padicIntMvPowerSeries p L.h) • s)
    (h12 : ∃ s : TT L, (X i1 : padicIntMvPowerSeries p L.h) • f2 - (X i2 : padicIntMvPowerSeries p L.h) • f1 = (p : padicIntMvPowerSeries p L.h) • s) :
    ∃ m s : TT L, f0 - (X i0 : padicIntMvPowerSeries p L.h) • m = (p : padicIntMvPowerSeries p L.h) • s := by
  obtain ⟨b0, rfl⟩ := ex_cl_surj L f0
  obtain ⟨b1, rfl⟩ := ex_cl_surj L f1
  obtain ⟨b2, rfl⟩ := ex_cl_surj L f2
  rw [← map_smul, ← map_smul, ← map_sub, ex_mp_iff] at h01 h02 h12
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, ex_red_X] at h01 h02 h12
  obtain ⟨c01, h01⟩ := h01
  obtain ⟨c02, h02⟩ := h02
  obtain ⟨c12, h12⟩ := h12
  obtain ⟨c0, h0⟩ := ex_X_rel_red A i0
  obtain ⟨β, m, hm⟩ := koszul_relations_mod_vector h01n h02n h12n (fun j => ex_red L.h (L.rel j)) (fun j => ex_red L.h (b0 j))
    (fun j => ex_red L.h (b1 j)) (fun j => ex_red L.h (b2 j)) c01 c02 c12 (ex_vec_ne _ c0 h0) h01 h02 h12
  choose m' hm' using fun j : ProPSurfaceGroupDuality.Gen L.g 0 => ex_red_surj (m j)
  refine ⟨cl L m', ?_⟩
  rw [← map_smul, ← map_sub, ex_mp_iff]
  refine ⟨β, fun j => ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, ex_red_X, hm']
  exact hm j

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
