import Gln.GaussianModel.FiniteCovers.Assembly.RealRepresentations
import Gln.GaussianModel.FiniteCovers.Rigidity.Frames

noncomputable section
namespace FiniteCoverTheory.Rigid.Purity
open GaussianFoundations GaussianFoundations.Motives Filter Topology MeasureTheory
open Integers (placesOver)
variable {Z Z' : Flow}

def hom (R : Rep Z) (m : ∀ z, z ∈ R.H) : Z →ₜ* Matrix (Fin R.d) (Fin R.d) ℂ where
  toFun := R.Θ
  map_one' := by simpa using Join.theta_pow R (m 1) 0
  map_mul' x y := by
    simp only [Join.theta_of_mem R (m _), smul_mul_smul, ← Submonoid.coe_mul, ← map_mul]
    simp [Join.size, mul_add, add_div, Real.exp_add]
  continuous_toFun := by
    rw [funext fun z => Join.theta_of_mem R (m z)]
    unfold Join.size
    fun_prop

theorem theta_real (R : Rep Z) (t) : R.Θ (Z.real t) = Real.exp (R.a / 2 * t) • 1 := by
  rw [Join.theta_of_mem R (Cells.real_mem R.H.isOpen t), R.ρ_real, Complex.coe_smul, Join.size, Z.pos_real, div_mul_eq_mul_div]; rfl

theorem tr_real_mul (R : Rep Z) (a : R.a = 0) (t z) : R.tr (Z.real t * z) = R.tr z := by
  have r : Z.real t ∈ R.H := Cells.real_mem R.H.isOpen t
  by_cases m : z ∈ R.H
  · rw [Join.tr_of_mem R m, Join.tr_of_mem R (mul_mem r m), show R.ρ ⟨_, mul_mem r m⟩ = _ from map_mul R.ρ ⟨_, r⟩ ⟨z, m⟩]
    simp [Join.size, a, R.ρ_real]
  · rw [Join.tr_of_notMem R m, Join.tr_of_notMem R (by rwa [mul_mem_cancel_left r])]

theorem continuous_tr (R : Rep Z) : Continuous R.tr := by
  have a : ContinuousOn R.tr R.H := continuousOn_iff_continuous_domRestrict.2 (Continuous.congr (by simp only [Join.size, Subtype.coe_eta]; fun_prop) fun z => (Join.tr_of_mem R z.2).symm)
  simpa using a.union_of_isClosed (t := (R.H)ᶜ) (continuousOn_const.congr fun _ => Join.tr_of_notMem R) R.H.isClosed R.H.isOpen.isClosed_compl

open scoped ComplexOrder in
theorem finite_range_of_tr (R : Rep Z) (a : R.a = 0) (f : (Set.range R.tr).Finite) : (Set.range R.ρ).Finite := by
  have : IsLocallyConstant R.ρ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have c : Continuous fun y : R.H => R.tr (y * x⁻¹ : R.H) := (continuous_tr R).comp (by fun_prop)
    filter_upwards [c.tendsto x ((f.sdiff (t := {(R.d : ℂ)})).isClosed.compl_mem_nhds (by simp [Join.tr_one]))] with y e
    have e : R.tr (y * x⁻¹ : R.H) = R.d := by simpa using e
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    generalize y * x⁻¹ = z at e
    have e : (R.ρ z).1.trace = R.d := by simpa [Join.tr_of_mem R z.2, Join.size, a] using e
    have u : (R.ρ z).1.conjTranspose * _ = 1 := (R.ρ z).2.1
    exact Subtype.ext (sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (by simp [mul_sub, sub_mul, u, e])))
  have c := isCompact_iff_compactSpace.1 (R.H.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage Z.isCompact_ker)
  refine (@IsLocallyConstant.range_finite _ _ _ c _ (this.comp_continuous continuous_subtype_val)).subset (Set.range_subset_iff.2 fun z => ?_)
  exact ⟨⟨(⟨_, Cells.real_mem R.H.isOpen (-Z.pos z)⟩ * z : R.H), Z.pos_phase z⟩, (map_mul R.ρ _ _).trans (by rw [R.ρ_real, one_mul])⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

theorem ae_isConj {S : Stage L Z} {q : Onto Z Z'} {Λ : Local Z'} (h : S.HasClasses q Λ) {p} (g : p ∈ Λ.good) :
    ∀ᵐ v ∂placesOver S.Θ.primes p, IsConj (Λ.cls p) (q (S.T.θ (p, v))) := by
  have m : MeasurableSet {z | IsConj (Λ.cls p) z} := by
    obtain ⟨K, c, e⟩ := isSigmaCompact_range (f := fun g => g * Λ.cls p * g⁻¹) (by fun_prop)
    simp only [isConj_iff]
    exact show MeasurableSet (Set.range _) from e ▸ .iUnion fun n => (c n).measurableSet
  refine ae_iff.2 ((S.T.law p (m.compl.preimage (map_continuous q.hom).measurable) fun z n u i => by simpa [h.good p g u i] using n).trans
    (measure_mono_null (fun u n => n.2 ((h.cls p g).symm.trans (isConj_iff.2 ⟨q u, by simp⟩))) measure_empty))

theorem eq_zero_of_ae (T : SlidingFunctions.Tower D Z) {f : Z → ℂ} (c : Continuous f) (r : ∀ t z, f (Z.real t * z) = f z)
    (h : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, f (T.θ (p, v)) = 0) (z) : f z = 0 := by_contra fun ne => by
  obtain ⟨g, k, n, pos⟩ := exists_continuous_nonneg_pos z
  have c : Continuous fun z => ‖f z‖ * g z := by fun_prop
  obtain ⟨a, h⟩ := eventually_log h
  obtain ⟨b, l⟩ := IsCompact.bddBelow_image k Z.continuous_pos.continuousOn
  refine (c.integral_pos_of_hasCompactSupport_nonneg_nonzero k.mul_left (fun z => mul_nonneg (norm_nonneg _) (n z)) (x := z) (by simp [ne, pos])).ne'
    (tendsto_nhds_unique (T.equidistributed _ c k.mul_left) (tendsto_nhds_of_eventually_eq ?_))
  filter_upwards [eventually_gt_atTop (a - b)] with t big
  refine (tsum_congr fun p => mul_eq_zero_of_right _ (integral_eq_zero_of_ae ?_)).trans tsum_zero
  filter_upwards [eventually_imp_distrib_left.2 (h p)] with v h
  refine mul_eq_zero.2 (or_iff_not_imp_right.2 fun m => ?_)
  have := l ⟨_, subset_tsupport _ m, rfl⟩
  rw [Z.pos_mul, Z.pos_real, T.pos_θ] at this
  rw [r, h (by linarith), norm_zero]

end FiniteCoverTheory.Rigid.Purity
