import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecompositionStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecomposition.Components

open Filter Topology

namespace AbsoluteGrothendieck

section
variable {p m : ℕ} {u : ℤ} {S : Type} [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  {A : Subring S} {ζ : ℕ → Sˣ} {γ : S ≃+* S} {r ρ C₂ : ℝ}

theorem ringEquiv_iterate_eq_coe_pow (γ : S ≃+* S) (n : ℕ) : (⇑γ)^[n] = ⇑(γ.toRingHom ^ n) := by
  rw [RingHom.coe_pow]; rfl

theorem iter_norm (hiso : ∀ x, ‖γ x‖ = ‖x‖) (n : ℕ) (x : S) :
    ‖(⇑γ)^[n] x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hiso, ih]

theorem iterate_mem_of_forall_map_mem (hγA : ∀ a ∈ A, γ a ∈ A) (n : ℕ) {a : S} (ha : a ∈ A) :
    (⇑γ)^[n] a ∈ A := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact hγA _ ih

theorem pow_pow_eq_of_compatible_roots (hζ : ∀ n, ζ (n + 1) ^ p = ζ n) (n k : ℕ) :
    ζ (n + k) ^ (p ^ k) = ζ n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, hζ (n + k), ih]

theorem zeta_one_zpow_mem_and_norm_le_one (hm : 2 ≤ m) (hζ : ∀ n, ζ (n + 1) ^ p = ζ n)
    (hnorm : ∀ n, ‖(ζ n : S)‖ ≤ 1 ∧ ‖(((ζ n)⁻¹ : Sˣ) : S)‖ ≤ 1)
    (hζm : (ζ m : S) ∈ A) (hζmi : (((ζ m)⁻¹ : Sˣ) : S) ∈ A) {v : ℤ} (hv : v ≠ 0) :
    ((ζ 1 ^ v : Sˣ) : S) ∈ A ∧ ‖((ζ 1 ^ v : Sˣ) : S)‖ ≤ 1 := by
  have e1 : ζ 1 = ζ m ^ (p ^ (m - 1)) := by
    have := pow_pow_eq_of_compatible_roots hζ 1 (m - 1)
    rw [show 1 + (m - 1) = m by omega] at this
    exact this.symm
  have hA1 : (ζ 1 : S) ∈ A := by
    rw [e1, Units.val_pow_eq_pow_val]; exact Subring.pow_mem _ hζm _
  have hA1i : (((ζ 1)⁻¹ : Sˣ) : S) ∈ A := by
    rw [e1, ← inv_pow, Units.val_pow_eq_pow_val]; exact Subring.pow_mem _ hζmi _
  obtain ⟨n, rfl | rfl⟩ := v.eq_nat_or_neg
  · have hn : 0 < n := by omega
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact ⟨Subring.pow_mem _ hA1 _,
      (norm_pow_le' _ hn).trans (pow_le_one₀ (norm_nonneg _) (hnorm 1).1)⟩
  · have hn : 0 < n := by omega
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    exact ⟨Subring.pow_mem _ hA1i _,
      (norm_pow_le' _ hn).trans (pow_le_one₀ (norm_nonneg _) (hnorm 1).2)⟩

theorem norm_mul_iterate_gamma_sub_le (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) {v : ℤ}
    (hv : ¬ (p : ℤ) ∣ v) (j : ℕ) :
    ∃ y ∈ A, (((ζ 1 ^ v : Sˣ) : S) - 1) * y = 1 ∧ ‖y‖ ≤ r⁻¹ ∧ ((ζ 1 ^ v : Sˣ) : S) ∈ A ∧
      ∀ z ∈ A, y * ((ζ 1 ^ v : Sˣ) : S) * ((⇑γ)^[p ^ j] z - z) ∈ A ∧
        ‖y * ((ζ 1 ^ v : Sˣ) : S) * ((⇑γ)^[p ^ j] z - z)‖ ≤ (ρ / r) * ‖z‖ := by
  obtain ⟨hm, -, hζ, hnorm, hζm, hζmi, -, -, -, -, hγA, -, hr, hρ0, -, hinv, hsmall⟩ := h
  have hv0 : v ≠ 0 := by rintro rfl; exact hv (dvd_zero _)
  obtain ⟨hlA, hln⟩ := zeta_one_zpow_mem_and_norm_le_one hm hζ hnorm hζm hζmi hv0
  obtain ⟨y, hyA, hy1, hyn⟩ := hinv v hv
  refine ⟨y, hyA, hy1, hyn, hlA, fun z hz => ⟨?_, ?_⟩⟩
  · exact Subring.mul_mem _ (Subring.mul_mem _ hyA hlA)
      (Subring.sub_mem _ (iterate_mem_of_forall_map_mem hγA _ hz) hz)
  · calc ‖y * ((ζ 1 ^ v : Sˣ) : S) * ((⇑γ)^[p ^ j] z - z)‖
        ≤ ‖y‖ * ‖((ζ 1 ^ v : Sˣ) : S)‖ * ‖(⇑γ)^[p ^ j] z - z‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ r⁻¹ * 1 * (ρ * ‖z‖) := by
          refine mul_le_mul (mul_le_mul hyn hln (norm_nonneg _) (by positivity))
            (hsmall j z hz) (norm_nonneg _) (by positivity)
      _ = (ρ / r) * ‖z‖ := by rw [div_eq_mul_inv]; ring

theorem t3_local [Fact p.Prime] (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) {v : ℤ}
    (hv : ¬ (p : ℤ) ∣ v) (j : ℕ) {b : S} (hb : b ∈ A) :
    ∃ a ∈ A, ((ζ 1 ^ v : Sˣ) : S) * (⇑γ)^[p ^ j] a - a = b ∧ ‖a‖ ≤ r⁻¹ * ‖b‖ := by
  obtain ⟨y, hyA, hy1, hyn, hlA, hD⟩ := norm_mul_iterate_gamma_sub_le h hv j
  have hcl : IsClosed (A : Set S) := h.2.2.2.2.2.2.1
  have hiso : ∀ x, ‖γ x‖ = ‖x‖ := h.2.2.2.2.2.2.2.2.2.1
  have hr : 0 < r := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ0 : 0 ≤ ρ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρr : ρ < r := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set l := ((ζ 1 ^ v : Sˣ) : S)
  set K := ρ / r with hK
  have hK0 : 0 ≤ K := div_nonneg hρ0 hr.le
  have hK1 : K < 1 := (div_lt_one hr).mpr hρr
  have hγc : Continuous γ :=
    AddMonoidHomClass.continuous_of_bound γ 1 (fun x => by rw [hiso, one_mul])
  set g := (⇑γ)^[p ^ j]
  have hgc : Continuous g := hγc.iterate _
  set D : S → S := fun z => y * l * (g z - z) with hD_def
  have hDsub : ∀ z w, D z - D w = D (z - w) := by
    intro z w
    simp only [hD_def, g, ringEquiv_iterate_eq_coe_pow, map_sub]
    ring
  have hDc : Continuous D := continuous_const.mul (hgc.sub continuous_id)
  set T : S → S := fun z => y * b - D z with hT_def
  set a : ℕ → S := fun n => T^[n] 0 with ha_def
  have ha_succ : ∀ n, a (n + 1) = T (a n) := fun n => Function.iterate_succ_apply' T n 0
  have haA : ∀ n, a n ∈ A := by
    intro n
    induction n with
    | zero => exact Subring.zero_mem _
    | succ n ih =>
      rw [ha_succ]
      exact Subring.sub_mem _ (Subring.mul_mem _ hyA hb) (hD _ ih).1
  have hybn : ‖y * b‖ ≤ r⁻¹ * ‖b‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hyn (norm_nonneg _))
  have hdiff : ∀ n, ‖a (n + 1) - a n‖ ≤ ‖y * b‖ * K ^ n := by
    intro n
    induction n with
    | zero =>
      have ha0 : a 0 = 0 := rfl
      have hg0 : g 0 = 0 := iterate_map_zero γ _
      have hT0 : T 0 = y * b := by simp only [hT_def, hD_def, hg0, sub_zero, mul_zero]
      rw [ha_succ, ha0, hT0, sub_zero, pow_zero, mul_one]
    | succ n ih =>
      rw [ha_succ (n + 1), ha_succ n]
      have e : T (T (a n)) - T (a n) = -(D (T (a n)) - D (a n)) := by
        simp only [hT_def]; abel
      rw [e, norm_neg, hDsub, ← ha_succ]
      calc ‖D (a (n + 1) - a n)‖ ≤ K * ‖a (n + 1) - a n‖ :=
            (hD _ (Subring.sub_mem _ (haA _) (haA _))).2
        _ ≤ K * (‖y * b‖ * K ^ n) := mul_le_mul_of_nonneg_left ih hK0
        _ = ‖y * b‖ * K ^ (n + 1) := by ring
  have hcau : CauchySeq a := by
    refine cauchySeq_of_le_geometric K ‖y * b‖ hK1 fun n => ?_
    rw [dist_eq_norm, norm_sub_rev]; exact hdiff n
  obtain ⟨aL, haL⟩ := cauchySeq_tendsto_of_complete hcau
  have haLA : aL ∈ A := hcl.mem_of_tendsto haL (Eventually.of_forall haA)
  have hfix : aL = T aL := by
    have h1 : Tendsto (fun n => a (n + 1)) atTop (𝓝 aL) := haL.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => a (n + 1)) atTop (𝓝 (T aL)) := by
      have : (fun n => a (n + 1)) = fun n => T (a n) := funext ha_succ
      rw [this]
      exact ((continuous_const.sub hDc).tendsto aL).comp haL
    exact tendsto_nhds_unique h1 h2
  refine ⟨aL, haLA, ?_, ?_⟩
  · have hf : aL = y * b - y * l * (g aL - aL) := hfix
    have e1 : y * (l * g aL - aL) = y * b := by linear_combination hf + aL * hy1
    linear_combination (l - 1) * e1 - (l * g aL - aL - b) * hy1
  · by_contra hlt'
    have hlt : r⁻¹ * ‖b‖ < ‖aL‖ := not_le.mp hlt'
    have hpos : 0 < ‖aL‖ := lt_of_le_of_lt (by positivity) hlt
    have hle : ‖aL‖ ≤ max (‖y * b‖) (‖D aL‖) := by
      calc ‖aL‖ = ‖y * b - D aL‖ := congrArg norm hfix
        _ ≤ max (‖y * b‖) (‖D aL‖) := by
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])
    have hDa := (hD _ haLA).2
    rcases le_max_iff.mp hle with h1 | h1
    · linarith
    · have : ‖aL‖ ≤ K * ‖aL‖ := h1.trans hDa
      nlinarith

theorem t3_local_inj [Fact p.Prime] (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂)
    {v : ℤ} (hv : ¬ (p : ℤ) ∣ v) (j : ℕ) {a : S} (ha : a ∈ A)
    (he : ((ζ 1 ^ v : Sˣ) : S) * (⇑γ)^[p ^ j] a = a) : a = 0 := by
  obtain ⟨y, -, hy1, -, -, hD⟩ := norm_mul_iterate_gamma_sub_le h hv j
  have hr : 0 < r := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ0 : 0 ≤ ρ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρr : ρ < r := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK1 : ρ / r < 1 := (div_lt_one hr).mpr hρr
  set l := ((ζ 1 ^ v : Sˣ) : S)
  have e : y * l * ((⇑γ)^[p ^ j] a - a) = -a := by
    linear_combination y * he - a * hy1
  have hn := (hD a ha).2
  rw [e, norm_neg] at hn
  have h0 : ‖a‖ = 0 := by nlinarith [norm_nonneg a, div_nonneg hρ0 hr.le]
  exact norm_eq_zero.mp h0

end

theorem tate_gamma_sub_one_invertible : tateGammaSubOneInvertible := by
  intro p _ m u S _ _ _ A ζ γ r ρ C₂ h
  have h' := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hiso, -, -, hr, -, -, -, -⟩ := h'
  obtain ⟨σ, c, hσl, hc, hγE, hγc⟩ := gamma_comp h
  have hlev0 : ∀ t : tateIndex p, t.1 = 0 → t = tateIndexZero p := by
    rintro ⟨j, k, hk1, hk2⟩ ht
    simp only at ht
    subst ht
    have : k = 0 := by simpa using hk1
    subst this
    rfl
  have hσ0 : σ (tateIndexZero p) = tateIndexZero p := hlev0 _ (by rw [hσl]; rfl)
  have hγcont : Continuous γ :=
    AddMonoidHomClass.continuous_of_bound γ 1 (fun x => by rw [hiso, one_mul])
  have hcomp0 : ∀ s, tateComponents h 0 s = 0 := by
    intro s
    have hs : HasSum (fun t => tateIndexUnit p m ζ t * (fun _ => (0 : S)) t) 0 := by
      simp only [mul_zero]; exact hasSum_zero
    exact (congrFun (tateComponents_unique h (fun _ => Subring.zero_mem _) hs) s).symm
  have hkeep : ∀ x, tateComponents h x (tateIndexZero p) = 0 →
      tateComponents h (γ x) (tateIndexZero p) = 0 := by
    intro x hx
    have := hγc x (tateIndexZero p)
    rw [hσ0, hx, map_zero, mul_zero] at this
    exact this
  have hkeepI : ∀ n x, tateComponents h x (tateIndexZero p) = 0 →
      tateComponents h ((⇑γ)^[n] x) (tateIndexZero p) = 0 := by
    intro n
    induction n with
    | zero => intro x hx; exact hx
    | succ n ih => intro x hx; rw [Function.iterate_succ_apply']; exact hkeep _ (ih x hx)
  have hcompsum : ∀ (n : ℕ) (f : ℕ → S) (s : tateIndex p),
      tateComponents h (∑ i ∈ Finset.range n, f i) s =
        ∑ i ∈ Finset.range n, tateComponents h (f i) s := by
    intro n f s
    have h1 := tateComponents_hasSum_map h (Finset.hasSum (Finset.range n) f) s
    have h2 := Finset.hasSum (Finset.range n) (fun i => tateComponents h (f i) s)
    exact h1.unique h2
  have htele : ∀ (z : S) (n : ℕ), γ (∑ i ∈ Finset.range n, (⇑γ)^[i] z) -
      ∑ i ∈ Finset.range n, (⇑γ)^[i] z = (⇑γ)^[n] z - z := by
    intro z n
    rw [map_sum, ← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub (fun i => (⇑γ)^[i] z) n
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at this
    exact this
  refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx hfix => ?_⟩
  · rw [inX_iff h] at hx ⊢; exact hkeep x hx
  · rw [inX_iff h] at hy
    have key : ∀ t, ∃ a, a ∈ A ∧ (t.1 = 0 → a = 0) ∧
        (⇑γ)^[p ^ (t.1 - 1)] (tateIndexUnit p m ζ t * a) - tateIndexUnit p m ζ t * a =
          tateIndexUnit p m ζ t * tateComponents h y t ∧ ‖a‖ ≤ r⁻¹ * ‖tateComponents h y t‖ := by
      intro t
      by_cases ht : t.1 = 0
      · refine ⟨0, Subring.zero_mem _, fun _ => rfl, ?_, ?_⟩
        · have hbt : tateComponents h y t = 0 := by rw [hlev0 t ht]; exact hy
          rw [hbt, mul_zero, iterate_map_zero, sub_zero]
        · rw [norm_zero]; exact mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _)
      · obtain ⟨v, hv, hvE, -⟩ := gamma_iter_comp h t (Nat.pos_of_ne_zero ht)
        obtain ⟨a, haA, hae, han⟩ := t3_local h hv (t.1 - 1) (tateComponents_mem h y t)
        refine ⟨a, haA, fun h0 => absurd h0 ht, ?_, han⟩
        rw [ringEquiv_iterate_eq_coe_pow, map_mul, ← ringEquiv_iterate_eq_coe_pow, hvE, ← hae]
        ring
    choose a haA ha0 hae han using key
    have hterm_le : ∀ t, ‖∑ i ∈ Finset.range (p ^ (t.1 - 1)),
        (⇑γ)^[i] (tateIndexUnit p m ζ t * a t)‖ ≤ ‖a t‖ := by
      intro t
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
      rw [iter_norm hiso, E_mul_norm h]
    have hbsum := tateComponents_hasSum h y
    have hbt0 : Tendsto (fun t => tateIndexUnit p m ζ t * tateComponents h y t) cofinite (𝓝 0) :=
      hbsum.summable.tendsto_cofinite_zero
    have htend : Tendsto (fun t => ∑ i ∈ Finset.range (p ^ (t.1 - 1)),
        (⇑γ)^[i] (tateIndexUnit p m ζ t * a t)) cofinite (𝓝 0) := by
      refine squeeze_zero_norm
        (a := fun t => r⁻¹ * ‖tateIndexUnit p m ζ t * tateComponents h y t‖) (fun t => ?_) ?_
      · rw [E_mul_norm h]; exact (hterm_le t).trans (han t)
      · have := (tendsto_norm_zero.comp hbt0).const_mul r⁻¹
        simpa using this
    have hsum := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero htend
    have hxs := hsum.hasSum
    refine ⟨∑' t, ∑ i ∈ Finset.range (p ^ (t.1 - 1)),
        (⇑γ)^[i] (tateIndexUnit p m ζ t * a t), ?_, ?_, ?_⟩
    · rw [inX_iff h]
      have h1 := tateComponents_hasSum_map h hxs (tateIndexZero p)
      have h2 : ∀ t, tateComponents h (∑ i ∈ Finset.range (p ^ (t.1 - 1)),
          (⇑γ)^[i] (tateIndexUnit p m ζ t * a t)) (tateIndexZero p) = 0 := by
        intro t
        rw [hcompsum]
        by_cases ht : t.1 = 0
        · refine Finset.sum_eq_zero fun i _ => ?_
          rw [ha0 t ht, mul_zero, iterate_map_zero]
          exact hcomp0 _
        · refine Finset.sum_eq_zero fun i _ => hkeepI i _ ?_
          refine (tateComponents_E_mul h t (haA t)).2 (tateIndexZero p) ?_
          intro he
          apply ht
          rw [← he]
          rfl
      simp only [h2] at h1
      exact (h1.unique hasSum_zero)
    · have h1 := (hxs.map (γ : S →+ S) hγcont).sub hxs
      have e : (fun t => ((γ : S →+ S) ∘ fun t => ∑ i ∈ Finset.range (p ^ (t.1 - 1)),
          (⇑γ)^[i] (tateIndexUnit p m ζ t * a t)) t - ∑ i ∈ Finset.range (p ^ (t.1 - 1)),
          (⇑γ)^[i] (tateIndexUnit p m ζ t * a t)) =
          fun t => tateIndexUnit p m ζ t * tateComponents h y t := by
        funext t
        show γ (∑ i ∈ Finset.range (p ^ (t.1 - 1)), (⇑γ)^[i] (tateIndexUnit p m ζ t * a t)) -
          _ = _
        rw [htele, hae t]
      rw [e] at h1
      exact h1.unique hbsum
    · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun t => ?_
      refine (hterm_le t).trans ((han t).trans ?_)
      have hb2 : ‖tateComponents h y t‖ ≤ C₂ ^ 2 * ‖y‖ := by
        have hbC : ‖tateComponents h y t‖ ≤ C₂ * ‖y‖ := tateComponents_le h y t
        rcases (norm_nonneg (tateComponents h y t)).eq_or_lt with h0 | hpos
        · rw [← h0]; positivity
        · have hself := tateComponents_le h (tateIndexUnit p m ζ t * tateComponents h y t) t
          rw [(tateComponents_E_mul h t (tateComponents_mem h y t)).1, E_mul_norm h] at hself
          have hC1 : 1 ≤ C₂ := by
            by_contra hC'
            have hC'' : C₂ < 1 := not_le.mp hC'
            nlinarith
          nlinarith [norm_nonneg y]
      calc r⁻¹ * ‖tateComponents h y t‖ ≤ r⁻¹ * (C₂ ^ 2 * ‖y‖) :=
            mul_le_mul_of_nonneg_left hb2 (inv_nonneg.mpr hr.le)
        _ = C₂ ^ 2 * r⁻¹ * ‖y‖ := by ring
  · rw [inX_iff h] at hx
    have hall : ∀ t, tateComponents h x t = 0 := by
      intro t
      by_cases ht : t.1 = 0
      · rw [hlev0 t ht]; exact hx
      · obtain ⟨v, hv, -, hcv⟩ := gamma_iter_comp h t (Nat.pos_of_ne_zero ht)
        have hfixn : (⇑γ)^[p ^ (t.1 - 1)] x = x := Function.iterate_fixed hfix _
        have := hcv x
        rw [hfixn] at this
        exact t3_local_inj h hv (t.1 - 1) (tateComponents_mem h x t) this.symm
    have hs := tateComponents_hasSum h x
    simp only [hall, mul_zero] at hs
    exact hs.unique hasSum_zero

end AbsoluteGrothendieck
