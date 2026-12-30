import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps

noncomputable section
namespace GeneralLinearForms.Arcs.FinitePlaceFourierBounds
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

lemma neg_coeff (s : Finset ℤ) (a : ℤ → ℂ) (δ B : ℝ) (hδ : 0 < δ)
    (h : ∀ X : ℂ, X ≠ 0 → ‖X‖ ≤ δ → ‖∑ e ∈ s, X ^ e * a e‖ ≤ B) : ∀ e ∈ s, e < 0 → a e = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨e₁, h1, h2, h3⟩ := hc
  obtain ⟨e₀, h0, hmin⟩ := (s.filter fun e => a e ≠ 0).exists_min_image id ⟨e₁, by simp [h1, h3]⟩
  simp only [Finset.mem_filter, id, and_imp] at h0 hmin
  have he : e₀ < 0 := (hmin _ h1 h3).trans_lt h2
  let P : ℂ → ℂ := fun X => ∑ e ∈ s, X ^ (e - e₀).toNat * a e
  have hP : Continuous P := by fun_prop
  have hP0 : P 0 = a e₀ := by
    simp only [P]
    rw [Finset.sum_eq_single e₀ _ (fun h => absurd h0.1 h)]
    · simp
    · intro b hb hne
      by_cases hab : a b = 0
      · simp [hab]
      · have := hmin b hb hab
        rw [zero_pow (by omega), zero_mul]
  have t1 : Tendsto P (𝓝[≠] 0) (𝓝 (a e₀)) := hP0 ▸ hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto P (𝓝[≠] 0) (𝓝 0) := by
    have c : Tendsto (fun X : ℂ => ‖X‖ ^ (-e₀).toNat * B) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun X : ℂ => ‖X‖ ^ (-e₀).toNat * B := by fun_prop
      have := this.tendsto 0
      rw [norm_zero, zero_pow (by omega), zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ c
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) hδ)] with X hX hX'
    have hX : X ≠ 0 := hX
    have : P X = X ^ (-e₀).toNat * ∑ e ∈ s, X ^ e * a e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases hab : a b = 0
      · simp [hab]
      · have := hmin b hb hab
        rw [← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hX]
        congr 2; omega
    rw [this, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (h X hX (by simpa using hX')) (by positivity)
  exact h0.2 (tendsto_nhds_unique t1 t2)

lemma max_laurent (s : Finset ℤ) (a : ℤ → ℂ) (δ B ρ C : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ)
    (h : ∀ X : ℂ, X ≠ 0 → ‖X‖ ≤ δ → ‖∑ e ∈ s, X ^ e * a e‖ ≤ B)
    (h' : ∀ X : ℂ, ‖X‖ = ρ → ‖∑ e ∈ s, X ^ e * a e‖ ≤ C) (X : ℂ) (hX : ‖X‖ ≤ ρ) : ‖∑ e ∈ s, X ^ e * a e‖ ≤ C := by
  have e : ∀ X : ℂ, ∑ e ∈ s, X ^ e * a e = ∑ e ∈ s, X ^ e.toNat * a e := fun X => Finset.sum_congr rfl fun b hb => by
    rcases lt_or_ge b 0 with hb' | hb'
    · simp [neg_coeff s a δ B hδ h b hb hb']
    · rw [← zpow_natCast, Int.toNat_of_nonneg hb']
  simp only [e] at h' ⊢
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 ρ) (f := fun X => ∑ e ∈ s, X ^ e.toNat * a e)
    Metric.isBounded_ball (Differentiable.diffContOnCl (by fun_prop)) (fun z hz => h' z ?_) ?_
  · rw [frontier_ball _ hρ.ne'] at hz; simpa using hz
  · rw [closure_ball _ hρ.ne']; simpa using hX

lemma pol_le (β : Multiset ℂ) (X : ℂ) (t : ℝ) (h : ∀ z ∈ β, ‖z * X‖ ≤ t) : ‖pol β X‖ ≤ Real.exp (β.card * t) := by
  induction β using Multiset.induction_on with
  | empty => simp [pol]
  | cons z β ih =>
    have h1 := ih fun w hw => h w (by simp [hw])
    have h2 := h z (by simp)
    have h3 : ‖1 - z * X‖ ≤ Real.exp t := by
      have := norm_sub_le 1 (z * X); have := Real.add_one_le_exp t; simp only [norm_one] at *; linarith
    simp only [pol, Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, Nat.cast_add, Nat.cast_one] at *
    rw [add_mul, one_mul, Real.exp_add, mul_comm]
    gcongr

lemma le_pol (β : Multiset ℂ) (X : ℂ) (t : ℝ) (ht : t ≤ 1 / 2) (h : ∀ z ∈ β, ‖z * X‖ ≤ t) :
    1 ≤ Real.exp (β.card * (2 * t)) * ‖pol β X‖ := by
  induction β using Multiset.induction_on with
  | empty => simp [pol]
  | cons z β ih =>
    have h1 := ih fun w hw => h w (by simp [hw])
    have h2 := h z (by simp)
    have h0 : 0 ≤ t := (norm_nonneg _).trans h2
    have h3 : 1 ≤ Real.exp (2 * t) * ‖1 - z * X‖ := by
      have a := norm_sub_norm_le 1 (z * X); have b := Real.add_one_le_exp (2 * t); simp only [norm_one] at *
      calc (1 : ℝ) ≤ (2 * t + 1) * (1 - t) := by nlinarith
        _ ≤ _ := by gcongr <;> linarith
    simp only [pol, Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, Nat.cast_add, Nat.cast_one] at *
    rw [add_mul, one_mul, Real.exp_add]
    nlinarith [mul_le_mul h1 h3 zero_le_one (by positivity)]

variable {v : Place E}

lemma norm_ord {x : Loc v} (hx : x ≠ 0) : ‖x‖ = (pnorm v : ℝ) ^ (-ordAt x) := by
  apply norm_eq_zpow
  rw [ordAt, neg_neg, WithZero.exp_log (by simpa using hx)]

lemma two_le (v : Place E) : (2 : ℝ) ≤ pnorm v := by
  have : (1 : ℝ) < pnorm v := one_lt_pnorm' v
  have : 1 < pnorm v := by exact_mod_cast this
  exact_mod_cast this

lemma norm_zpow_ord {x : Loc v} (hx : x ≠ 0) {X : ℂ} {w : ℝ} (hX : ‖X‖ = (pnorm v : ℝ) ^ (-w)) : ‖X ^ ordAt x‖ = ‖x‖ ^ w := by
  have q := (pnorm_pos v).le
  rw [norm_zpow, hX, norm_ord hx, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul q, ← Real.rpow_mul q]
  congr 1; push_cast; ring

lemma psi_eq (x : Loc v) : (psi (adeleAt v x) : ℂ) = localAdditiveCharacter₂ 1 v x := by
  simp [waveAt_apply, adeleClassCharacter_apply]

lemma isStep_localMatrixCharacter (ξ : Mat r r E) : IsStep (truncatedLocalMatrixCharacter v ξ) := by
  have h1 : IsLocallyConstant (localAdditiveCharacter₂ (1 : E) v) := by
    obtain ⟨a, ha, hs⟩ := exists_selfDual v
    have : (localAdditiveCharacter₂ (1 : E) v : Loc v → ℂ) = localAdditiveCharacter₂ a v ∘ fun x => (algebraMap E (Loc v) a)⁻¹ * x := by
      ext x
      have e : algebraMap E (Adele E) a * adeleAt v ((algebraMap E (Loc v) a)⁻¹ * x) = adeleAt v x := by
        refine (Automorphic.mul_adeleAt _ _).trans ?_
        have : ev v (algebraMap E (Adele E) a) = algebraMap E (Loc v) a := rfl
        rw [this, mul_inv_cancel_left₀ (by simpa using ha)]; rfl
      simp only [Function.comp, waveAt_apply, adeleClassCharacter_apply, e, map_one, one_mul]
    rw [this]
    exact hs.constant.comp_continuous (by fun_prop)
  have h2 : IsLocallyConstant fun x : Mv r v => localAdditiveCharacter₂ (1 : E) v (ξ.map (ev v) * of x).trace :=
    h1.comp_continuous (by fun_prop)
  have h3 : IsClopen {x : Mv r v | ‖x‖ ≤ 1} := by
    have := IsUltrametricDist.isClopen_closedBall (0 : Mv r v) (one_ne_zero (α := ℝ))
    convert this; ext; simp
  refine ⟨?_, HasCompactSupport.intro (isCompact_closedBall (0 : Mv r v) 1) fun x hx => if_neg (by simpa using hx)⟩
  have := (IsLocallyConstant.iff_isOpen_fiber_apply ..).1 h2
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  by_cases hx : ‖x‖ ≤ 1
  · filter_upwards [h3.2.mem_nhds hx, (IsLocallyConstant.iff_eventually_eq _).1 h2 x] with y hy hy'
    have hy : ‖y‖ ≤ 1 := hy
    simp only [truncatedLocalMatrixCharacter, if_pos hx, if_pos hy, psi_eq, hy']
  · filter_upwards [h3.compl.2.mem_nhds hx] with y hy
    have hy : ¬‖y‖ ≤ 1 := hy
    simp only [truncatedLocalMatrixCharacter, if_neg hx, if_neg hy]

lemma vol_ball : volume (Metric.closedBall (0 : Mv r v) 1) = 1 := by
  simp only [closedBall_pi _ zero_le_one, volume_pi_pi, Pi.zero_apply, volume_ball, Finset.prod_const_one]

lemma norm_localMatrixCharacter_eq_indicator (ξ : Mat r r E) (x : Mv r v) : ‖truncatedLocalMatrixCharacter v ξ x‖ = (Metric.closedBall (0 : Mv r v) 1).indicator 1 x := by
  by_cases hx : ‖x‖ ≤ 1 <;> simp [truncatedLocalMatrixCharacter, hx, Set.indicator]

lemma norm_fourier_localMatrixCharacter_le_one (ξ : Mat r r E) (y : Mv r v) : ‖ft (truncatedLocalMatrixCharacter v ξ) y‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Circle.norm_coe, mul_one, norm_localMatrixCharacter_eq_indicator]
  rw [integral_indicator_one measurableSet_closedBall, Measure.real, vol_ball]; simp

lemma waveAt_eq_one_of_fourier_ne_zero (ξ : Mat r r E) (y : Mv r v) (h : ft (truncatedLocalMatrixCharacter v ξ) y ≠ 0) (i j : Fin r) (u : Loc v) (hu : ‖u‖ ≤ 1) :
    localAdditiveCharacter₂ (1 : E) v (u * (ev v (ξ i j) - y i j)) = 1 := by
  let d : Mv r v := Pi.single j (Pi.single i u)
  have hd : ‖d‖ ≤ 1 := by simpa [d, Pi.norm_single] using hu
  have e : ft (truncatedLocalMatrixCharacter v ξ) y = localAdditiveCharacter₂ (1 : E) v (u * (ev v (ξ i j) - y i j)) * ft (truncatedLocalMatrixCharacter v ξ) y := by
    rw [ft, ← integral_const_mul, ← integral_add_right_eq_self _ d]
    congr 1; ext x
    have : ‖x + d‖ ≤ 1 ↔ ‖x‖ ≤ 1 := ⟨fun h => by
      have := IsUltrametricDist.norm_add_le_max (x + d) (-d); simp only [add_neg_cancel_right, norm_neg] at this
      exact this.trans (max_le h hd), fun h => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h hd)⟩
    simp only [truncatedLocalMatrixCharacter, this]
    split_ifs
    · simp only [psi_eq, ← AddChar.map_add_eq_mul]
      congr 1
      have e1 : (ξ.map (ev v) * of d).trace = u * ev v (ξ i j) := by
        simp [trace, mul_apply, d, Pi.single_apply, ite_apply, mul_comm]
      have e2 : (of d * of y).trace = u * y i j := by
        simp [trace, mul_apply, d, Pi.single_apply, ite_apply]
      rw [← of_add_of, mul_add, add_mul, trace_add, trace_add, e1, e2]; ring
    · simp
  exact (mul_eq_right₀ h).1 e.symm

end GeneralLinearForms.Arcs.FinitePlaceFourierBounds
