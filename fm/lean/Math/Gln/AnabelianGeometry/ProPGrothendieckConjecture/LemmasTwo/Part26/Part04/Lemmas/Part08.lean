import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open PowerSeries ProPGrothendieck.CurveTowers.C
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]

def rsK (K : IntermediateField ℚ_[p] (Qb p)) : Subring (Qb p)⟦X⟧ where
  carrier := {G | ∀ n, coeff n G ∈ K}
  zero_mem' := fun n => by simp
  one_mem' := fun n => by rw [coeff_one]; split_ifs <;> simp
  add_mem' := fun ha hb n => by rw [map_add]; exact add_mem (ha n) (hb n)
  neg_mem' := fun ha n => by rw [map_neg]; exact neg_mem (ha n)
  mul_mem' := fun ha hb n => by rw [coeff_mul]; exact sum_mem fun i _ => mul_mem (ha _) (hb _)

theorem X_mem_seriesOverSubfield (K : IntermediateField ℚ_[p] (Qb p)) : (X : (Qb p)⟦X⟧) ∈ rsK K := fun n => by
  rw [coeff_X]; split_ifs <;> simp

variable (p) in
def variableSeries : integralSeriesOverFiniteExtensions p := ⟨X, ⟨⊥, inferInstance, X_mem_seriesOverSubfield ⊥⟩, fun n => by rw [coeff_X]; split_ifs <;> simp⟩

variable (p) in
def oneAddXPowSubOne : integralSeriesOverFiniteExtensions p := (1 + variableSeries p) ^ p - 1

theorem oneAddXPowSubOne_pow_mem_seriesOverSubfield (K : IntermediateField ℚ_[p] (Qb p)) (d : ℕ) : ((oneAddXPowSubOne p) ^ d).1 ∈ rsK K := by
  have : (oneAddXPowSubOne p).1 ∈ rsK K := sub_mem (pow_mem (add_mem (one_mem _) (X_mem_seriesOverSubfield K)) p) (one_mem _)
  exact pow_mem this d

theorem constantCoeff_oneAddXPowSubOne : constantCoeff (oneAddXPowSubOne p).1 = 0 := by
  change constantCoeff ((1 + X) ^ p - 1 : (Qb p)⟦X⟧) = 0
  simp

theorem hasSubst_oneAddXPowSubOne : HasSubst (oneAddXPowSubOne p).1 := HasSubst.of_constantCoeff_zero' constantCoeff_oneAddXPowSubOne

theorem coeff_oneAddXPowSubOne_pow_eq_zero_of_lt {d e : ℕ} (h : e < d) : coeff e ((oneAddXPowSubOne p) ^ d).1 = 0 := by
  obtain ⟨q, hq⟩ := X_dvd_iff.2 (constantCoeff_oneAddXPowSubOne (p := p))
  rw [Subring.coe_pow, hq, mul_pow, coeff_X_pow_mul', if_neg (by omega)]

theorem gaussNorm_oneAddXPowSubOne_sub_X_pow_le : integralSeriesGaussNorm p (oneAddXPowSubOne p - variableSeries p ^ p) ≤ ‖(p : Qb p)‖ := integralSeriesGaussNorm_le_of_norm_coeff_le fun n => by
  have h1 := norm_coeff_one_add_pow_prime_sub_le (variableSeries p) n
  have h2 : integralSeriesGaussNorm p (variableSeries p) ≤ 1 := integralSeriesGaussNorm_le_one _
  have e : coeff n (variableSeries p ^ p).1 = if p ∣ n then coeff (n / p) (variableSeries p).1 ^ p else 0 := by
    change coeff n (X ^ p : (Qb p)⟦X⟧) = if p ∣ n then coeff (n / p) (X : (Qb p)⟦X⟧) ^ p else 0
    rw [coeff_X_pow, coeff_X]
    have pp := hp.out.pos
    by_cases hn : n = p
    · subst hn
      simp [Nat.div_self pp]
    · rw [if_neg hn]
      split_ifs with h3 h4
      · exact absurd (by rw [← Nat.div_mul_cancel h3, h4, one_mul]) hn
      · rw [zero_pow hp.out.ne_zero]
      · rfl
  rw [AddSubgroupClass.coe_sub, map_sub, e]
  exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) h2)

theorem gaussNorm_oneAddXPowSubOne_pow_sub_pow_le (d : ℕ) : integralSeriesGaussNorm p (oneAddXPowSubOne p ^ d - (variableSeries p ^ p) ^ d) ≤ ‖(p : Qb p)‖ := by
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (oneAddXPowSubOne p) (variableSeries p ^ p) d
  rw [hq, map_mul]
  exact (mul_le_of_le_one_right ((integralSeriesGaussNorm p).nonneg _) (integralSeriesGaussNorm_le_one q)).trans gaussNorm_oneAddXPowSubOne_sub_X_pow_le

theorem coeff_subst_oneAddXPowSubOne (F : (Qb p)⟦X⟧) (e : ℕ) :
    coeff e (F.subst (oneAddXPowSubOne p).1) = ∑ d ∈ Finset.range (e + 1), coeff d F * coeff e ((oneAddXPowSubOne p) ^ d).1 := by
  rw [coeff_subst' hasSubst_oneAddXPowSubOne]
  refine (finsum_eq_sum_of_support_subset _ fun d hd => ?_).trans (Finset.sum_congr rfl fun d _ => by
    rw [smul_eq_mul, Subring.coe_pow])
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hc
  apply hd
  have := coeff_oneAddXPowSubOne_pow_eq_zero_of_lt (p := p) (d := d) (e := e) (by omega)
  rw [Subring.coe_pow] at this
  rw [this, smul_zero]

theorem subst_oneAddXPowSubOne_mem_integralSeries (F : integralSeriesOverFiniteExtensions p) : F.1.subst (oneAddXPowSubOne p).1 ∈ integralSeriesOverFiniteExtensions p := by
  obtain ⟨⟨K, hK, hF⟩, h1⟩ := F.2
  refine ⟨⟨K, hK, fun n => ?_⟩, fun n => ?_⟩
  · rw [coeff_subst_oneAddXPowSubOne]; exact sum_mem fun d _ => mul_mem (hF d) (oneAddXPowSubOne_pow_mem_seriesOverSubfield K d n)
  · rw [coeff_subst_oneAddXPowSubOne]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (h1 d) (norm_nonneg _) (((oneAddXPowSubOne p) ^ d).2.2 n)

variable (p) in
def rsS : integralSeriesOverFiniteExtensions p →+* integralSeriesOverFiniteExtensions p :=
  (((substAlgHom (R := Qb p) (hasSubst_oneAddXPowSubOne (p := p))).toRingHom).comp (integralSeriesOverFiniteExtensions p).subtype).codRestrict (integralSeriesOverFiniteExtensions p) fun F => by
    change substAlgHom (R := Qb p) (hasSubst_oneAddXPowSubOne (p := p)) F.1 ∈ integralSeriesOverFiniteExtensions p
    rw [coe_substAlgHom]
    exact subst_oneAddXPowSubOne_mem_integralSeries F

theorem coe_substHom_eq_subst_oneAddXPowSubOne (F : integralSeriesOverFiniteExtensions p) : (rsS p F).1 = F.1.subst (oneAddXPowSubOne p).1 := by
  change substAlgHom (R := Qb p) (hasSubst_oneAddXPowSubOne (p := p)) F.1 = _
  rw [coe_substAlgHom]

theorem substHom_variableSeries_eq_oneAddXPowSubOne : rsS p (variableSeries p) = oneAddXPowSubOne p := Subtype.ext (by rw [coe_substHom_eq_subst_oneAddXPowSubOne]; exact subst_X hasSubst_oneAddXPowSubOne)

theorem coe_substHom_eq_C_of_eq_C {F : integralSeriesOverFiniteExtensions p} {c : Qb p} (h : F.1 = C c) : (rsS p F).1 = C c := by
  rw [coe_substHom_eq_subst_oneAddXPowSubOne, h]; exact subst_C c

theorem norm_coeff_mul_substHom_sub_coeff_le (F : integralSeriesOverFiniteExtensions p) (n : ℕ) : ‖coeff (p * n) (rsS p F).1 - coeff n F.1‖ ≤ ‖(p : Qb p)‖ * integralSeriesGaussNorm p F := by
  have pp := hp.out.pos
  have hn : n ∈ Finset.range (p * n + 1) := Finset.mem_range.2 (by nlinarith)
  have e1 : coeff n F.1 = ∑ d ∈ Finset.range (p * n + 1), coeff d F.1 * coeff (p * n) ((variableSeries p ^ p) ^ d).1 := by
    rw [Finset.sum_eq_single_of_mem n hn]
    · change _ = _ * coeff (p * n) ((X ^ p) ^ n : (Qb p)⟦X⟧)
      rw [← pow_mul, coeff_X_pow, if_pos rfl, mul_one]
    · intro d _ hd
      change _ * coeff (p * n) ((X ^ p) ^ d : (Qb p)⟦X⟧) = 0
      rw [← pow_mul, coeff_X_pow, if_neg (fun h => hd (Nat.eq_of_mul_eq_mul_left pp h).symm), mul_zero]
  rw [coe_substHom_eq_subst_oneAddXPowSubOne, coeff_subst_oneAddXPowSubOne, e1, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (norm_nonneg _) ((integralSeriesGaussNorm p).nonneg _)) fun d _ => ?_
  rw [← mul_sub, norm_mul, mul_comm]
  refine mul_le_mul ?_ (norm_coeff_le_integralSeriesGaussNorm F d) (norm_nonneg _) (norm_nonneg _)
  have := norm_coeff_le_integralSeriesGaussNorm (oneAddXPowSubOne p ^ d - (variableSeries p ^ p) ^ d) (p * n)
  rw [AddSubgroupClass.coe_sub, map_sub] at this
  exact this.trans (gaussNorm_oneAddXPowSubOne_pow_sub_pow_le d)

theorem integralSeriesGaussNorm_substHom (F : integralSeriesOverFiniteExtensions p) : integralSeriesGaussNorm p (rsS p F) = integralSeriesGaussNorm p F := by
  apply le_antisymm
  · refine integralSeriesGaussNorm_le_of_norm_coeff_le fun n => ?_
    rw [coe_substHom_eq_subst_oneAddXPowSubOne, coeff_subst_oneAddXPowSubOne]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((integralSeriesGaussNorm p).nonneg _) fun d _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (((oneAddXPowSubOne p) ^ d).2.2 n)).trans (norm_coeff_le_integralSeriesGaussNorm F d)
  · obtain ⟨n, hn, -⟩ := exists_first_norm_coeff_eq_iSup F
    have hN : ‖coeff n F.1‖ = integralSeriesGaussNorm p F := hn
    by_cases h0 : integralSeriesGaussNorm p F = 0
    · rw [h0]; exact (integralSeriesGaussNorm p).nonneg _
    have hpos : 0 < integralSeriesGaussNorm p F := lt_of_le_of_ne ((integralSeriesGaussNorm p).nonneg _) (Ne.symm h0)
    have hp1 : ‖(p : Qb p)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] (Qb p)) p, norm_algebraMap', Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have h1 := norm_coeff_mul_substHom_sub_coeff_le F n
    have h2 : ‖coeff (p * n) (rsS p F).1 - coeff n F.1‖ < ‖coeff n F.1‖ := by
      rw [hN]; exact h1.trans_lt (mul_lt_of_lt_one_left hpos hp1)
    have h3 : ‖coeff (p * n) (rsS p F).1‖ = ‖coeff n F.1‖ := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne
      rw [sub_add_cancel, max_eq_right h2.le] at this
      exact this
    rw [← hN, ← h3]
    exact norm_coeff_le_integralSeriesGaussNorm _ _

end ProPGrothendieck.MotivicMarkedExtensions.T1.D
