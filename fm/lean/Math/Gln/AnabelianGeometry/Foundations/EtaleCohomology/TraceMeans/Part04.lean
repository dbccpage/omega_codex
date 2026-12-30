import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TraceMeans.Part02
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TraceMeans.ProductMeanLimit
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.TwoByTwoEigenvalues
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.TraceMeansPart04
open Function PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements PadicSections.G.FunctionFieldLanglands
theorem main : Pts → Lin → Mean → HomSystemPurityStatement → PositiveDegreeSpanStatement → PairMeanDetectsIsomorphism := by
  intro hp _ hM _ _ ka kb _ _ _ l _ A _ _ _ a d io hb h hd R R' γ hR hR' hγ
  obtain ⟨c, c0, hc⟩ := TraceMeansPart02.exc hM io hb h hd
  obtain ⟨B, b1, b2, b3, b4⟩ := ProductMeanLimit.pr (io := io) hp hb h hM c0 hc hd (ι := {S : FunctionFieldLanglands.LocalSystemEquidistribution.LadicGaloisSystem l A // S.IsNormalizedPureSystem ka kb a}) (·.1) (·.2) ⟨R, hR⟩ ⟨R', hR'⟩
  have dv : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, c ∣ n := fun n hn z hz => by
    obtain ⟨g, hg⟩ := FrobeniusElementExistence₄.exists_Frb_of_mem_PQ hp hb h hz
    exact (hc n hn).2 ⟨g, FrobeniusElementExistence₄.deg_of hp hb h hz.1 hg⟩
  refine ⟨B.bind fun μ => Polynomial.nthRoots c (io (γ ^ c * μ)), fun x hx => ?_, ?_, fun h1 n hn z hz => ?_, ?_⟩
  · obtain ⟨μ, hμ, hx⟩ := Multiset.mem_bind.1 hx
    have := congrArg norm ((Polynomial.mem_nthRoots c0).1 hx)
    rw [map_mul, map_pow, norm_mul, norm_pow, norm_pow, hγ, b1 μ hμ, one_pow, one_mul] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
  · have t := ((tendsto_zero_iff_norm_tendsto_zero.1 b4).comp (Nat.tendsto_div_const_atTop (n := c) (by omega))).const_mul (c : ℝ)
    rw [mul_zero] at t
    refine squeeze_zero_norm' ?_ t
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Multiset.map_bind, Multiset.sum_bind]
    simp only [TwoByTwoEigenvalues.nthRoots_psum _ _ _ hn]
    by_cases e : c ∣ n
    · obtain ⟨k, rfl⟩ := e
      have hf := ContinuousUnramifiedFunctions.finite_PQ hp hb h hd hn
      simp only [comp, if_pos (dvd_mul_right c k), Nat.mul_div_cancel_left k c0]
      rw [finsum_mem_eq_finite_toFinset_sum _ hf, ContinuousUnramifiedFunctions.fs, dif_pos hf]
      have c1 : (c : ℝ) = ‖(c : ℂ) * io γ ^ (c * k)‖ := by simp [hγ]
      rw [c1, ← norm_mul]
      apply le_of_eq
      congr 1
      have c2 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [mul_sub, psm, Multiset.map_map, ← Multiset.sum_map_mul_left]
      congr 1
      · rw [mul_inv]; field_simp
      · congr 1
        refine Multiset.map_congr rfl fun μ _ => ?_
        simp only [map_mul, map_pow, comp]; ring
    · have : RationalPointsOfBasicOpen ka kb a n = ∅ := Set.eq_empty_of_forall_notMem fun z hz => e (dv n hn z hz)
      simp only [if_neg e, this, finsum_mem_empty]
      simp only [mul_zero, zero_div, Multiset.map_const', Multiset.sum_replicate, smul_zero, sub_zero, norm_zero, comp]
      positivity
  · obtain ⟨μ, hμ, hx⟩ := Multiset.mem_bind.1 h1
    have e : γ ^ c * μ = 1 := io.injective (by rw [← (Polynomial.mem_nthRoots c0).1 hx]; simp)
    obtain ⟨k, rfl⟩ := dv n hn z hz
    have := b3 μ hμ k z hz
    simp only at this
    rw [this, ← mul_assoc, pow_mul, ← mul_pow, e, one_pow, one_mul]
  · rintro rfl rfl
    exact Multiset.mem_bind.2 ⟨1, b2 rfl, (Polynomial.mem_nthRoots c0).2 (by simp)⟩
end PadicSections.G.TraceMeansPart04
