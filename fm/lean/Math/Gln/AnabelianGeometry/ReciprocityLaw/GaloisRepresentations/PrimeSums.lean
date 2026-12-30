import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.PrimeSums
open NumberField Filter Topology Set Complex

theorem exists_tendsto_of_exp {f : ℝ → ℂ} {c : ℂ} (hf : ContinuousOn f (Ioi 1)) (hc : c ≠ 0)
    (h : Tendsto (fun s => exp (f s)) (𝓝[>] 1) (𝓝 c)) : ∃ y, Tendsto f (𝓝[>] 1) (𝓝 y) := by
  have h1 : Tendsto (fun s => exp (f s) / c) (𝓝[>] 1) (𝓝 1) := div_self hc ▸ h.div_const c
  obtain ⟨b, hb, hs⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.1 (h1 (isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  have hf' : ContinuousOn f (Ioc 1 b) := hf.mono Ioc_subset_Ioi_self
  have he (s) : exp (f s - log (exp (f s) / c)) = c := by
    rw [exp_sub, exp_log (div_ne_zero (exp_ne_zero _) hc), div_div_cancel₀ (exp_ne_zero _)]
  refine ⟨_, ((h1.clog one_mem_slitPlane).const_add (f b - log (exp (f b) / c))).congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hb] with s h
  exact eq_sub_iff_add_eq.1 (isCoveringMap_exp.constOn_of_comp isPreconnected_Ioc
    (hf'.sub ((hf'.cexp.div_const c).clog hs))
    (fun s _ t _ => Subtype.ext ((he s).trans (he t).symm)) (right_mem_Ioc.2 hb) h)

theorem exists_log_factor {x : ℝ → ℂ} {r : ℝ} (hx : Continuous x) (hr : r ≤ 2⁻¹)
    (hxr : ∀ s > 1, ‖x s‖ ≤ r) (Z : Multiset ℂ) (hZ : ∀ z ∈ Z, ‖z‖ = 1) :
    ∃ e : ℝ → ℂ, ContinuousOn e (Ioi 1) ∧ ∀ s > 1, ‖e s‖ ≤ Z.card * r ^ 2 ∧
      exp (Z.sum * x s + e s) = (Z.map fun z => 1 - z * x s).prod⁻¹ := by
  induction Z using Multiset.induction with
  | empty => exact ⟨0, continuousOn_const, by simp⟩
  | cons z Z ih =>
    rw [Multiset.forall_mem_cons] at hZ
    obtain ⟨e, he, h⟩ := ih hZ.2
    have hle (s) (hs : 1 < s) : ‖-(z * x s)‖ ≤ r := by simpa [hZ.1] using hxr s hs
    have hlt (s) (hs : 1 < s) : ‖-(z * x s)‖ < 1 := by linarith [hle s hs]
    have hsl (s) (hs : 1 < s) := mem_slitPlane_of_norm_lt_one (hlt s hs)
    refine ⟨fun s => e s - (log (1 + -(z * x s)) - -(z * x s)),
      he.sub ((ContinuousOn.clog (by fun_prop) hsl).sub (by fun_prop)), fun s hs => ⟨?_, ?_⟩⟩
    · have : ‖log (1 + -(z * x s)) - -(z * x s)‖ ≤ r ^ 2 * (1 - 2⁻¹)⁻¹ / 2 := by
        refine (norm_log_one_add_sub_self_le (hlt s hs)).trans ?_
        have := sub_pos.2 (hlt s hs)
        gcongr
        exacts [hle s hs, (hle s hs).trans hr]
      refine (norm_sub_le_of_le (h s hs).1 this).trans_eq ?_
      rw [Multiset.card_cons]
      push_cast
      ring
    · rw [Multiset.map_cons, Multiset.prod_cons, mul_inv, ← (h s hs).2, sub_eq_add_neg 1]
      conv_rhs => rw [← exp_log (slitPlane_ne_zero (hsl s hs)), ← exp_neg, ← exp_add]
      rw [Multiset.sum_cons]
      congr 1
      ring

variable {K : Type} [Field K] [NumberField K]

def weight (v : Place K) (s : ℝ) : ℝ := (v.asIdeal.absNorm : ℝ) ^ (-s)

theorem two_le_absNorm (v : Place K) : (2 : ℝ) ≤ v.asIdeal.absNorm := by
  exact_mod_cast (Nat.two_le_iff _).2 ⟨mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot,
    mt Ideal.absNorm_eq_one_iff.1 v.isPrime.ne_top⟩

theorem weight_nonneg (v : Place K) (s : ℝ) : 0 ≤ weight v s := Real.rpow_nonneg (by positivity) _

theorem norm_weight_le (v : Place K) {s t : ℝ} (h : s ≤ t) : ‖(weight v t : ℂ)‖ ≤ weight v s := by
  rw [Complex.norm_of_nonneg (weight_nonneg v t)]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [two_le_absNorm v]) (neg_le_neg h)

theorem continuous_weight (v : Place K) : Continuous fun s => (weight v s : ℂ) :=
  continuous_ofReal.comp
    ((Real.continuous_const_rpow (by linarith [two_le_absNorm v])).comp continuous_neg)

theorem summable_weight {s : ℝ} (hs : 1 < s) : Summable fun v : Place K => weight v s := by
  obtain ⟨t, ht, -, hts⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))).and (Ioc_mem_nhdsGT hs)).exists
  have h := not_imp_comm.1 (LSeries.eq_zero_of_not_LSeriesSummable _ _) (right_ne_zero_of_mul ht)
  suffices Summable fun I : Ideal (𝓞 K) => (I.absNorm : ℝ) ^ (-s) from
    this.comp_injective (i := fun v : Place K => v.asIdeal)
      fun _ _ => IsDedekindDomain.HeightOneSpectrum.ext
  refine (summable_partition (fun I => by positivity)
    (s := fun n => {I : Ideal (𝓞 K) | I.absNorm = n}) (by simp)).2
    ⟨fun n => ?_, (h.of_re_le_re (s' := s) hts).norm.congr fun n => ?_⟩
  · have := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
    exact .of_finite
  · rw [tsum_congr (g := fun _ => (n : ℝ) ^ (-s)) fun I => by rw [I.2.out], tsum_const,
      LSeries.norm_term_eq]
    split_ifs with hn
    · rw [hn, Nat.cast_zero, Real.zero_rpow (by linarith), smul_zero]
    · rw [Real.rpow_neg n.cast_nonneg, nsmul_eq_mul, Complex.norm_natCast]
      rfl

variable {a b : Place K → ℂ} {m m' : ℂ}

def primeSum (a : Place K → ℂ) (s : ℝ) : ℂ := ∑' v, a v * weight v s

theorem hasSum_primeSum {C s : ℝ} (ha : ∀ v, ‖a v‖ ≤ C) (hs : 1 < s) :
    HasSum (fun v => a v * weight v s) (primeSum a s) :=
  (((summable_weight hs).mul_left C).of_norm_bounded fun v =>
    norm_mul_le_of_le (ha v) (norm_weight_le v le_rfl)).hasSum

theorem continuousOn_primeSum {C : ℝ} (ha : ∀ v, ‖a v‖ ≤ C) :
    ContinuousOn (primeSum a) (Ioi 1) := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := exists_between (mem_Ioi.1 hs)
  have : ContinuousOn (primeSum a) (Ici t) :=
    continuousOn_tsum (fun v => ((continuous_weight v).const_mul _).continuousOn)
      ((summable_weight ht).mul_left C) fun v _ h => norm_mul_le_of_le (ha v) (norm_weight_le v h)
  exact (this.continuousAt (Ici_mem_nhds hts)).continuousWithinAt

def logPole (s : ℝ) : ℝ := -Real.log (s - 1)

theorem tendsto_logPole : Tendsto logPole (𝓝[>] 1) atTop :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
    (((continuous_sub_right (1 : ℝ)).tendsto' 1 0 (sub_self _)).inf
      (tendsto_principal_principal.2 fun _ h => mem_Ioi.2 (sub_pos.2 h))))

structure HasMean (a : Place K → ℂ) (m : ℂ) : Prop where
  bounded : ∃ C, ∀ v, ‖a v‖ ≤ C
  tendsto : Tendsto (fun s => primeSum a s / logPole s) (𝓝[>] 1) (𝓝 m)

theorem HasMean.const_mul (h : HasMean a m) (c : ℂ) : HasMean (fun v => c * a v) (c * m) :=
  ⟨h.bounded.elim fun _ hC => ⟨_, fun v => norm_mul_le_of_le le_rfl (hC v)⟩,
    by simpa only [primeSum, mul_assoc, tsum_mul_left, mul_div_assoc] using h.tendsto.const_mul c⟩

theorem HasMean.sum {I : Type} [Fintype I] {a : I → Place K → ℂ} {m : I → ℂ}
    (h : ∀ i, HasMean (a i) (m i)) : HasMean (fun v => ∑ i, a i v) (∑ i, m i) := by
  choose C hC using fun i => (h i).bounded
  refine ⟨⟨_, fun v => norm_sum_le_of_le _ fun i _ => hC i v⟩,
    (tendsto_finsetSum _ fun i _ => (h i).tendsto).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← Finset.sum_div, ← (hasSum_sum fun i _ => hasSum_primeSum (hC i) hs).tsum_eq]
  simp only [primeSum, Finset.sum_mul]

theorem HasMean.eq_zero (h : HasMean a m) (h1 : HasMean (fun _ : Place K => 1) m')
    {S : Set (Place K)} (hS : S.HasDirichletDensity 1) (ha : ∀ᶠ v in cofinite, v ∈ S → a v = 0) :
    m = 0 := by
  obtain ⟨C, hC⟩ := h.bounded
  have hsum (T : Set (Place K)) {s} (hs : 1 < s) :
      HasSum (T.indicator (weight · s)) (T.primeIdealZetaSum s) := by
    rw [NumberField.Set.primeIdealZetaSum_def, ← hasSum_subtype_iff_indicator]
    exact ((summable_weight hs).subtype T).hasSum
  obtain ⟨D, hD⟩ : Summable (S.indicator fun v => ‖a v‖ * weight v 1) :=
    summable_zero.congr_cofinite (ha.mono fun v hv => by by_cases h : v ∈ S <;> simp [h, hv])
  have lim := ((((continuous_re.tendsto _).comp h1.tendsto).mul (hS.const_sub 1)).const_mul C).add
    (tendsto_logPole.const_div_atTop D)
  simp only [sub_self, mul_zero, add_zero] at lim
  refine tendsto_nhds_unique h.tendsto (squeeze_zero_norm' ?_ lim)
  filter_upwards [self_mem_nhdsWithin, tendsto_logPole.eventually_gt_atTop 0,
    hS.eventually_ne one_ne_zero] with s hs hl h0
  have hT : primeSum (fun _ : Place K => 1) s = (univ : Set (Place K)).primeIdealZetaSum s := by
    simp [← (hsum univ hs).tsum_eq, primeSum, ofReal_tsum]
  have := (hasSum_primeSum hC hs).norm_le_of_bounded
    ((((hsum univ hs).sub (hsum S hs)).mul_left C).add hD) fun v => by
      by_cases hv : v ∈ S
      · simpa [hv] using norm_mul_le_of_le (le_refl ‖a v‖) (norm_weight_le v (le_of_lt hs))
      · simpa [hv] using norm_mul_le_of_le (hC v) (norm_weight_le v (le_refl s))
  rw [norm_div, Complex.norm_of_nonneg hl.le, div_le_iff₀ hl]
  refine this.trans_eq ?_
  have := (div_ne_zero_iff.1 h0).2
  simp only [Function.comp_apply, hT, div_ofReal_re, ofReal_re]
  field_simp

theorem hasMean_of_hasProd {Z : Place K → Multiset ℂ} {d k : ℕ} {S : Set (Place K)} {F : ℝ → ℂ}
    (hd : ∀ v, (Z v).card ≤ d) (hZ : ∀ v, ∀ z ∈ Z v, ‖z‖ = 1) (hS : S.Finite)
    (hF : ContinuousAt F 1) (hF1 : F 1 ≠ 0)
    (h : ∀ s > 1, HasProd (fun v : ↥Sᶜ => ((Z v).map fun z : ℂ => 1 - z * weight v.1 s).prod⁻¹)
      (F s / (s - 1) ^ k)) : HasMean (fun v => (Z v).sum) k := by
  classical
  have hb (v) : ‖(Z v).sum‖ ≤ d := (norm_multiset_sum_le _).trans <| by
    rw [Multiset.map_congr rfl (hZ v)]
    simpa using hd v
  let u (v : Place K) : ℝ := d * weight v (if v ∈ S then 1 else 2)
  have hu : Summable u := ((summable_weight one_lt_two).mul_left (d : ℝ)).congr_cofinite
    (hS.eventually_cofinite_notMem.mono fun v hv => by simp [u, hv])
  have hlog (v) : ∃ e : ℝ → ℂ, ContinuousOn e (Ioi 1) ∧ ∀ s > 1, ‖e s‖ ≤ u v ∧
      exp ((Z v).sum * weight v s + e s) =
        Sᶜ.mulIndicator (fun v => ((Z v).map fun z : ℂ => 1 - z * weight v s).prod⁻¹) v := by
    by_cases hv : v ∈ S
    · refine ⟨fun s => -((Z v).sum * weight v s),
        ((continuous_weight v).const_mul _).neg.continuousOn, fun s hs => ?_⟩
      simpa [u, hv] using norm_mul_le_of_le (hb v) (norm_weight_le v hs.le)
    obtain ⟨e, he, h⟩ := exists_log_factor (r := weight v 1) (continuous_weight v)
      (by rw [weight, Real.rpow_neg_one]; exact inv_anti₀ two_pos (two_le_absNorm v))
      (fun s hs => norm_weight_le v hs.le) (Z v) (hZ v)
    refine ⟨e, he, fun s hs => ⟨(h s hs).1.trans ?_, by simpa [hv] using (h s hs).2⟩⟩
    grw [hd v]
    simp [u, hv, weight, Real.rpow_neg_one]
  choose e he hle hexp using hlog
  obtain ⟨y, hy⟩ := exists_tendsto_of_exp
    (f := fun s => primeSum (fun v => (Z v).sum) s + ∑' v, e v s + k * Real.log (s - 1))
    (((continuousOn_primeSum hb).add (continuousOn_tsum he hu hle)).add
      ((continuous_ofReal.comp_continuousOn
        (ContinuousOn.log (by fun_prop) fun s hs => (sub_pos.2 hs).ne')).const_mul _)) hF1
    (tendsto_nhdsWithin_congr (fun s hs => by
      have hp := ((hasSum_primeSum hb hs).add (hu.of_norm_bounded (hle · s hs)).hasSum).cexp
      simp only [Function.comp_def, hexp _ s hs] at hp
      rw [exp_add, (hasProd_subtype_iff_mulIndicator.2 hp).unique (h s hs), exp_nat_mul,
        ← ofReal_exp, Real.exp_log (sub_pos.2 hs), ofReal_sub, ofReal_one, div_mul_cancel₀]
      exact pow_ne_zero _ (mod_cast (sub_pos.2 (mem_Ioi.1 hs)).ne')) hF.continuousWithinAt)
  have hinv := tendsto_logPole.inv_tendsto_atTop.ofReal
  have hE := bdd_le_mul_tendsto_zero (f := fun s => ‖∑' v, e v s‖) (.of_forall fun _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun s hs => tsum_of_norm_bounded hu.hasSum (hle · s hs))
    (tendsto_zero_iff_norm_tendsto_zero.1 hinv)
  simp only [← norm_mul, ← tendsto_zero_iff_norm_tendsto_zero] at hE
  have lim := ((hy.mul hinv).sub hE).add_const (k : ℂ)
  simp only [ofReal_zero, mul_zero, sub_zero, zero_add] at lim
  refine ⟨⟨_, hb⟩, lim.congr' ?_⟩
  filter_upwards [tendsto_logPole.eventually_ne_atTop 0] with s hs
  have : (Real.log (s - 1) : ℂ) ≠ 0 := ofReal_ne_zero.2 (neg_ne_zero.1 hs)
  simp only [Pi.inv_apply, logPole, ofReal_inv, ofReal_neg]
  field_simp
  ring

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.PrimeSums
