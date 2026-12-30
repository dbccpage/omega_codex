import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField UniqueFactorizationMonoid

theorem abs_primeIdealSeries_sub_log_le (hE : EulerProductEstimate) (hZ : DedekindZetaPoleEstimate) (L : Type) [Field L] [NumberField L] :
    ∃ C, ∀ s, 1 < s → s < 2 → |Ps (fun _ : Ideal (𝓞 L) => 1) s - Real.log (1 / (s - 1))| ≤ C := by
  obtain ⟨C, hC⟩ := hE L 1 (fun _ => 1) one_ne_zero
  obtain ⟨c, c', hc, h⟩ := hZ L
  refine ⟨C + |Real.log c| + |Real.log c'|, fun s h1 h2 => ?_⟩
  obtain ⟨-, h4, h5⟩ := h s h1 h2
  have e : IdealLSeries 1 (fun _ : Ideal (𝓞 L) => 1) s = (∑' I : Ideal (𝓞 L), (Ideal.absNorm I : ℝ) ^ (-s) : ℝ) := by
    rw [Complex.ofReal_tsum, IdealLSeries]
    refine tsum_congr fun I => ?_
    by_cases hI : I = ⊥
    · simp [hI, IsNonzeroCoprimeIdeal, Real.zero_rpow (show -s ≠ 0 by linarith)]
    · simp [hI, IsNonzeroCoprimeIdeal, idealExtension_const_one]
  have h3 := (hC s h1 h2).2
  rw [e] at h3
  generalize (∑' I : Ideal (𝓞 L), (Ideal.absNorm I : ℝ) ^ (-s) : ℝ) = Z at h3 h4 h5
  have hs : 0 < s - 1 := by linarith
  have hz : 0 < Z := (mul_pos_iff_of_pos_left hs).1 (hc.trans_le h4)
  have h6 := Real.log_le_log hc h4
  have h7 := Real.log_le_log (hc.trans_le h4) h5
  rw [Real.log_mul hs.ne' hz.ne'] at h6 h7
  simp only [Circle.coe_one, Complex.one_re, Complex.norm_real, Real.norm_of_nonneg hz.le] at h3
  rw [one_div, Real.log_inv]
  rw [abs_le] at h3 ⊢
  constructor <;> linarith [neg_abs_le (Real.log c), le_abs_self (Real.log c'), abs_nonneg (Real.log c), abs_nonneg (Real.log c')]

theorem tsum_le_finrank_mul_tsum_under (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (f : Ideal (𝓞 L) → ℝ) (h : Ideal (𝓞 K) → ℝ) (hs : Summable h)
    (h0 : ∀ v, 0 ≤ h v) (f0 : ∀ Q, 0 ≤ f Q) (f1 : ∀ Q, ¬ Q.IsMaximal → f Q = 0) (hf : ∀ Q, Q.IsMaximal → f Q ≤ h (Q.under (𝓞 K))) :
    ∑' Q, f Q ≤ Module.finrank K L * ∑' v, h v := by
  classical
  refine Real.tsum_le_of_sum_le f0 fun u => ?_
  rw [← Finset.sum_filter_of_ne (p := Ideal.IsMaximal) fun Q _ => not_imp_comm.1 (f1 Q)]
  refine (Finset.sum_le_sum fun Q hQ => hf Q (Finset.mem_filter.1 hQ).2).trans ?_
  rw [Finset.sum_comp h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum ((u.filter Ideal.IsMaximal).image (Ideal.under (𝓞 K))) fun v _ => h0 v) (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hv
  have := (Finset.mem_filter.1 hQ).2
  have hm : (Q.under (𝓞 K)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
  have : NoZeroSMulDivisors (𝓞 K) (𝓞 L) := ⟨fun {c x} e => smul_eq_zero.1 e⟩
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (Finset.card_le_card fun P hP => ?_) (Ideal.card_primesOverFinset_le_finrank (𝓞 L) K L (ringOfIntegers_ne_bot_of_isMaximal hm)))) (h0 _)
  simp only [Finset.mem_filter] at hP
  exact (IsDedekindDomain.mem_primesOverFinset_iff (ringOfIntegers_ne_bot_of_isMaximal hm) _).2 ⟨hP.1.2.isPrime, ⟨hP.2.symm⟩⟩

theorem conclusion_of_zetaEstimate : EulerProductEstimate → DedekindZetaPoleEstimate → IdealSetExtensionLemma := by
  rintro hE hZ K L _ _ _ _ _ T m t hm hT ⟨C, hC⟩
  classical
  obtain ⟨C₁, h₁⟩ := abs_primeIdealSeries_sub_log_le hE hZ L
  obtain ⟨c, c', -, hz⟩ := hZ K
  have hm' : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by simpa using hm
  let b : Ideal (𝓞 K) → ℝ := fun v => (Ideal.absNorm v : ℝ) ^ (-(3 / 2 : ℝ)) + if v ∈ (normalizedFactors (Ideal.span {(m : 𝓞 K)})).toFinset then 1 else 0
  have hb : Summable b := (hz (3 / 2) (by norm_num) (by norm_num)).1.add (summable_of_ne_finset_zero fun v hv => if_neg hv)
  have key : ∀ s, 1 < s → s < 2 → Ps (fun _ : Ideal (𝓞 L) => 1) s ≤ Module.finrank K L * (Ps (T.indicator 1) s + ∑' v, b v) := fun s h1 h2 => by
    have r0 : ∀ (n : ℕ) (x : ℝ), 0 ≤ (n : ℝ) ^ x := fun n x => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have g0 : ∀ v : Ideal (𝓞 K), 0 ≤ if v.IsMaximal then T.indicator 1 v * (Ideal.absNorm v : ℝ) ^ (-s) else 0 := fun v => by
      by_cases e : v ∈ T <;> split_ifs <;> simp [e, r0]
    have i0 : ∀ P : Prop, ∀ _ : Decidable P, (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by split_ifs <;> simp
    have hg := (hz s h1 h2).1.of_nonneg_of_le g0 fun v => by by_cases e : v ∈ T <;> split_ifs <;> simp [e, r0]
    rw [Ps, Ps, ← hg.tsum_add hb]
    refine tsum_le_finrank_mul_tsum_under K L _ _ (hg.add hb) (fun v => add_nonneg (g0 v) (add_nonneg (r0 _ _) (i0 _ _))) (fun Q => by split_ifs <;> simp [r0]) (fun Q hQ => if_neg hQ) fun Q hQ => ?_
    have hv : (Q.under (𝓞 K)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
    obtain ⟨f, hf⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime Q (Q.under (𝓞 K))
    have hN : Ideal.absNorm Q = Ideal.absNorm (Q.under (𝓞 K)) ^ f := by rw [← Ideal.absNorm_relNorm (𝓞 K), hf, map_pow]
    have n1 : ∀ {F : Type} [Field F] [NumberField F] {q : Ideal (𝓞 F)}, q.IsMaximal → (1 : ℝ) ≤ Ideal.absNorm q := fun hq => by
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (ringOfIntegers_ne_bot_of_isMaximal hq))
    rw [if_pos hQ, one_mul]
    by_cases e : (m : 𝓞 L) ∈ Q
    · have : Q.under (𝓞 K) ∈ (normalizedFactors (Ideal.span {(m : 𝓞 K)})).toFinset :=
        Multiset.mem_toFinset.2 ((mem_normalizedFactors_iff_isMaximal_and_le hm').2 ⟨hv, (Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using e)⟩)
      refine le_add_of_nonneg_of_le (g0 _) (le_add_of_nonneg_of_le (r0 _ _) ?_)
      rw [if_pos this]
      exact Real.rpow_le_one_of_one_le_of_nonpos (n1 hQ) (by linarith)
    obtain rfl | rfl | h3 : f = 0 ∨ f = 1 ∨ 2 ≤ f := by omega
    · exact absurd (Ideal.absNorm_eq_one_iff.1 (by simpa using hN)) hQ.ne_top
    · rw [pow_one] at hf hN
      have := hT Q hQ e (hf ▸ hv)
      rw [hf] at this
      rw [if_pos hv, Set.indicator_of_mem this, Pi.one_apply, one_mul, hN]
      exact le_add_of_nonneg_right (add_nonneg (r0 _ _) (i0 _ _))
    · refine le_add_of_nonneg_of_le (g0 _) (le_add_of_le_of_nonneg ?_ (i0 _ _))
      rw [hN, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      have : (2 : ℝ) ≤ f := by exact_mod_cast h3
      exact Real.rpow_le_rpow_of_exponent_le (n1 hv) (by nlinarith)
  by_contra! hlt
  generalize (∑' v, b v) = B at key
  have hn : (0 : ℝ) ≤ Module.finrank K L := Nat.cast_nonneg _
  generalize (Module.finrank K L : ℝ) = n at key hlt hn
  obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 < x ∧ n * C + t * (n * B + C₁) < (t - n) * x := by
    refine ⟨max 1 ((n * C + t * (n * B + C₁)) / (t - n) + 1), lt_max_of_lt_left one_pos, ?_⟩
    rw [← div_lt_iff₀' (by linarith)]
    exact lt_max_of_lt_right (lt_add_one _)
  have a1 : 1 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
  have a2 : 1 + Real.exp (-x) < 2 := by linarith [Real.exp_lt_one_iff.2 (show -x < 0 by linarith)]
  have b1 := hC _ a1 a2
  have b2 := (abs_le.1 (h₁ _ a1 a2)).1
  have b3 := key _ a1 a2
  rw [add_sub_cancel_left, one_div, Real.log_inv, Real.log_exp, neg_neg] at b1 b2
  nlinarith [mul_le_mul_of_nonneg_left b1 hn, mul_le_mul_of_nonneg_left (show x ≤ _ + C₁ from (by linarith : x ≤ n * (Ps (T.indicator 1) (1 + Real.exp (-x)) + B) + C₁)) (show 0 ≤ t by linarith)]
end ProPGrothendieck.MeasureValuedCocycles
