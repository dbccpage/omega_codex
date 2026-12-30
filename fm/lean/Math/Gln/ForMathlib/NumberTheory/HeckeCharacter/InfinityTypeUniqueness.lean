import Gln.ForMathlib.NumberTheory.HeckeCharacter.InfinityType

noncomputable section
namespace HeckeCharacter
open NumberField Complex Filter Topology
open scoped Classical Real

variable {K : Type} [Field K] [NumberField K]

def InfinityType.evalPi (T : InfinityType K) (z : InfinitePlace K → ℂ) : ℂ :=
  ∏ w : InfinitePlace K, (z w / (‖z w‖ : ℝ)) ^ T.k w * cexp (I * w.mult * T.t w * Real.log ‖z w‖)

theorem InfinityType.eval_eq_evalPi (T : InfinityType K) (a : K) : T.eval a = InfinityType.evalPi T fun w => w.embedding a := by
  simp [InfinityType.eval, InfinityType.evalPi, InfinitePlace.norm_embedding_eq]

theorem InfinityType.continuousAt_evalPi (T : InfinityType K) (z : InfinitePlace K → ℂ) (hz : ∀ w, z w ≠ 0) :
    ContinuousAt (InfinityType.evalPi T) z := by
  unfold InfinityType.evalPi
  refine tendsto_finsetProd _ fun w _ => ?_
  have h1 : ContinuousAt (fun z : InfinitePlace K → ℂ => z w) z := (continuous_apply w).continuousAt
  have h2 : ((‖z w‖ : ℝ) : ℂ) ≠ 0 := by simpa using hz w
  refine ContinuousAt.mul (ContinuousAt.zpow₀ (h1.div (continuous_ofReal.continuousAt.comp h1.norm) h2) _
    (Or.inl (div_ne_zero (hz w) h2))) ?_
  exact continuous_exp.continuousAt.comp ((continuousAt_const).mul
    (continuous_ofReal.continuousAt.comp (h1.norm.log (norm_ne_zero_iff.2 (hz w)))))

theorem InfinityType.evalPi_eq_one_of_tendsto (T : InfinityType K) (z : InfinitePlace K → ℂ) (hz : ∀ w, z w ≠ 0)
    {ι : Type} {l : Filter ι} [l.NeBot] (u : ι → InfinitePlace K → ℂ) (hu : Tendsto u l (𝓝 z))
    (h : ∀ᶠ i in l, (∀ w, u i w ≠ 0) → InfinityType.evalPi T (u i) = 1) : InfinityType.evalPi T z = 1 := by
  refine tendsto_nhds_unique ((InfinityType.continuousAt_evalPi T z hz).tendsto.comp hu) (Tendsto.congr' ?_ tendsto_const_nhds)
  have h' : ∀ᶠ i in l, ∀ w, u i w ≠ 0 := eventually_all.2 fun w =>
    (tendsto_pi_nhds.1 hu w).eventually_ne (hz w)
  filter_upwards [h, h'] with i hi hi'
  exact (hi hi').symm

theorem InfinityType.eval_eq_one_of_eval_eq_one_mod (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : InfinityType K)
    (h : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m → T.eval (a : K) = 1) (x : K) (hx : x ≠ 0) : T.eval x = 1 := by
  obtain ⟨⟨p, q, hq⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  have hq0 : (q : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 (nonZeroDivisors.ne_zero hq)
  replace hpq : x * (q : K) = (p : K) := hpq
  set M := Ideal.absNorm m with hM
  have hM0 : M ≠ 0 := by simpa [hM, Ideal.absNorm_eq_zero_iff] using hm
  have hMm : (M : 𝓞 K) ∈ m := Ideal.absNorm_mem m
  set cN : ℕ → ℂ := fun N => ((N * M : ℕ) : ℂ)⁻¹ with hcN
  have hc : Tendsto cN atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => N * M) atTop atTop :=
      tendsto_id.atTop_mul_const' (Nat.pos_of_ne_zero hM0)
    have h2 : Tendsto (fun N : ℕ => ((N : ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    exact h2.comp h1
  set u : ℕ → InfinitePlace K → ℂ := fun N w =>
    w.embedding ((1 + (N * M : ℕ) * (p : K)) / (1 + (N * M : ℕ) * (q : K))) with hu
  have hu' : Tendsto u atTop (𝓝 fun w => w.embedding x) := by
    refine tendsto_pi_nhds.2 fun w => ?_
    have hq' : w.embedding (q : K) ≠ 0 := by simpa using hq0
    have e : w.embedding x = (0 + w.embedding (p : K)) / (0 + w.embedding (q : K)) := by
      rw [← hpq, map_mul, zero_add, zero_add, mul_div_cancel_right₀ _ hq']
    rw [e]
    refine Tendsto.congr' ?_ ((hc.add_const _).div (hc.add_const _) (by simpa using hq'))
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : ((N * M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero hN.ne' hM0)
    simp only [hu, hcN, map_div₀, map_add, map_one, map_mul, map_natCast, Pi.div_apply]
    field_simp
  rw [InfinityType.eval_eq_evalPi]
  refine InfinityType.evalPi_eq_one_of_tendsto T _ (fun w => by simpa using hx) u hu' (Eventually.of_forall fun N hne => ?_)
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hne' : (1 + (N * M : ℕ) * (p : K)) / (1 + (N * M : ℕ) * (q : K)) ≠ 0 := fun h0 => hne w ((congrArg w.embedding h0).trans (map_zero _))
  obtain ⟨ha, hb⟩ := div_ne_zero_iff.1 hne'
  have key : ∀ r : 𝓞 K, 1 + (N * M : ℕ) * (r : K) ≠ 0 → T.eval (1 + (N * M : ℕ) * (r : K)) = 1 := by
    intro r hr
    have e : ((1 + (N * M : ℕ) * r : 𝓞 K) : K) = 1 + (N * M : ℕ) * (r : K) := by
      simp [RingOfIntegers.coe_eq_algebraMap]
    rw [← e] at hr ⊢
    refine h _ (RingOfIntegers.coe_ne_zero_iff.1 hr) ?_
    rw [add_sub_cancel_left, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hMm)
  simp only [hu, ← InfinityType.eval_eq_evalPi]
  rw [InfinityType.eval_div T _ _ ha hb, key p ha, key q hb, div_one]

theorem denseRange_mixedEmbedding : DenseRange (mixedEmbedding K) := by
  set b := mixedEmbedding.latticeBasis K
  have h1 : DenseRange fun q : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℚ => fun i => (q i : ℝ) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have h2 := (LinearEquiv.surjective b.equivFun.symm).denseRange.comp h1
    (LinearMap.continuous_of_finiteDimensional b.equivFun.symm.toLinearMap)
  refine h2.mono ?_
  rintro _ ⟨q, rfl⟩
  refine ⟨∑ i, q i • integralBasis K i, ?_⟩
  simp [b, Module.Basis.equivFun_symm_apply, map_sum, map_rat_smul, Rat.cast_smul_eq_qsmul]

def mixedSpaceToPi (z : mixedEmbedding.mixedSpace K) (w : InfinitePlace K) : ℂ :=
  if h : w.IsReal then (z.1 ⟨w, h⟩ : ℂ) else z.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩

omit [NumberField K] in
theorem continuous_mixedSpaceToPi : Continuous (mixedSpaceToPi (K := K)) := by
  refine continuous_pi fun w => ?_
  unfold mixedSpaceToPi
  by_cases h : w.IsReal <;> simp only [h, dite_true, dite_false] <;> fun_prop

omit [NumberField K] in
theorem mixedSpaceToPi_mixedEmbedding (x : K) (w : InfinitePlace K) : mixedSpaceToPi (mixedEmbedding K x) w = w.embedding x := by
  unfold mixedSpaceToPi
  split_ifs with h
  · rw [mixedEmbedding.mixedEmbedding_apply_isReal, InfinitePlace.embedding_of_isReal_apply]
  · rw [mixedEmbedding.mixedEmbedding_apply_isComplex]

theorem InfinityType.evalPi_eq_one (T : InfinityType K) (h : ∀ x : K, x ≠ 0 → T.eval x = 1) (z : InfinitePlace K → ℂ)
    (hz : ∀ w, z w ≠ 0) (hzr : ∀ w : InfinitePlace K, w.IsReal → (z w).im = 0) : InfinityType.evalPi T z = 1 := by
  set z₀ : mixedEmbedding.mixedSpace K := (fun w => (z w.1).re, fun w => z w.1)
  have he : mixedSpaceToPi z₀ = z := by
    funext w
    unfold mixedSpaceToPi
    split_ifs with hw
    · exact Complex.ext (by simp [z₀]) (by simp [hzr w hw])
    · rfl
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_mixedEmbedding (K := K) z₀)
  choose x hx using fun n => Set.mem_range.1 (hs n)
  refine InfinityType.evalPi_eq_one_of_tendsto (l := atTop) T z hz (fun n => mixedSpaceToPi (s n)) ?_ (Eventually.of_forall fun n hne => ?_)
  · rw [← he]
    exact (continuous_mixedSpaceToPi.tendsto z₀).comp hlim
  · have e : mixedSpaceToPi (s n) = fun w => w.embedding (x n) := by
      funext w
      rw [← hx n, mixedSpaceToPi_mixedEmbedding]
    rw [e] at hne ⊢
    rw [← InfinityType.eval_eq_evalPi]
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact h _ fun h0 => hne w (by simp [h0])

theorem InfinityType.evalPi_update (T : InfinityType K) (w₀ : InfinitePlace K) (c : ℂ) :
    InfinityType.evalPi T (Function.update 1 w₀ c) = (c / (‖c‖ : ℝ)) ^ T.k w₀ * cexp (I * w₀.mult * T.t w₀ * Real.log ‖c‖) := by
  unfold InfinityType.evalPi
  rw [Finset.prod_eq_single w₀]
  · simp
  · intro w _ hw
    simp [Function.update_of_ne hw]
  · simp

theorem InfinityType.t_and_degree_eq_zero_of_eval_eq_one (T : InfinityType K) (h : ∀ x : K, x ≠ 0 → T.eval x = 1) (w₀ : InfinitePlace K) :
    T.t w₀ = 0 ∧ T.degree w₀ = 0 := by
  have H : ∀ c : ℂ, c ≠ 0 → (w₀.IsReal → c.im = 0) →
      (c / (‖c‖ : ℝ)) ^ T.k w₀ * cexp (I * w₀.mult * T.t w₀ * Real.log ‖c‖) = 1 := by
    intro c hc hr
    rw [← InfinityType.evalPi_update]
    refine InfinityType.evalPi_eq_one T h _ (fun w => ?_) (fun w hw => ?_) <;>
      rcases eq_or_ne w w₀ with rfl | hne <;> simp_all
  have hne1 : (-1 : ℂ) ≠ 1 := by norm_num
  constructor
  · by_contra ht
    have hm : (w₀.mult : ℝ) * T.t w₀ ≠ 0 := mul_ne_zero InfinitePlace.mult_coe_ne_zero ht
    set s : ℝ := π / ((w₀.mult : ℝ) * T.t w₀) with hs
    have e := H (Real.exp s : ℝ) (by exact_mod_cast (Real.exp_pos s).ne') (fun _ => Complex.ofReal_im _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s), Real.log_exp,
      div_self (by exact_mod_cast (Real.exp_pos s).ne'), one_zpow, one_mul] at e
    have h2 : I * w₀.mult * T.t w₀ * s = ((((w₀.mult : ℝ) * T.t w₀) * s : ℝ) : ℂ) * I := by push_cast; ring
    rw [h2, hs, mul_div_cancel₀ _ hm, exp_pi_mul_I] at e
    exact hne1 e
  · unfold InfinityType.degree
    split_ifs with hr
    · have e := H (-1) (by simp) (fun _ => by simp)
      simp only [norm_neg, norm_one, Real.log_one, ofReal_zero, mul_zero, exp_zero, mul_one, ofReal_one,
        div_one] at e
      refine Nat.even_iff.1 (Int.natAbs_even.2 (Int.not_odd_iff_even.1 fun ho => hne1 ?_))
      rwa [ho.neg_one_zpow] at e
    · by_contra hk
      have hk' : (T.k w₀ : ℂ) ≠ 0 := by
        have : T.k w₀ ≠ 0 := fun h0 => hk (by simp [h0])
        exact_mod_cast this
      set c : ℂ := cexp ((π / T.k w₀ : ℝ) * I) with hc
      have hn : ‖c‖ = 1 := norm_exp_ofReal_mul_I _
      have e := H c (exp_ne_zero _) (fun h' => absurd h' hr)
      rw [hn, Real.log_one, ofReal_zero, mul_zero, exp_zero, mul_one, ofReal_one, div_one, hc,
        ← exp_int_mul] at e
      push_cast at e
      rw [← mul_assoc, mul_div_cancel₀ _ hk', exp_pi_mul_I] at e
      exact hne1 e

theorem InfinityType.t_and_degree_eq_of_eval_eq (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T T' : InfinityType K)
    (h : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m → T.eval a = T'.eval a) :
    T.t = T'.t ∧ ∀ w, T.degree w = T'.degree w := by
  have hD : ∀ x : K, x ≠ 0 → (⟨T.k - T'.k, T.t - T'.t⟩ : InfinityType K).eval x = 1 := by
    refine InfinityType.eval_eq_one_of_eval_eq_one_mod m hm _ fun a ha hma => ?_
    have ha' : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ha
    rw [InfinityType.eval_sub T T' _ ha', h a ha hma, div_self]
    exact T'.eval_ne_zero ha'
  refine ⟨funext fun w => sub_eq_zero.1 (InfinityType.t_and_degree_eq_zero_of_eval_eq_one _ hD w).1, fun w => ?_⟩
  have := (InfinityType.t_and_degree_eq_zero_of_eval_eq_one _ hD w).2
  unfold InfinityType.degree at this ⊢
  split_ifs at this ⊢ <;> simp only [Pi.sub_apply] at this <;> omega

end HeckeCharacter
