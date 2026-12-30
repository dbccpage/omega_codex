import Mathlib
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : H →L[ℂ] H} (hR : IsSelfAdjoint R)
include hR
theorem F_mul {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    cfc (fun t => u t * v t) R = cfc u R * cfc v R := cfc_mul u v R hu.continuousOn hv.continuousOn
theorem F_sa (u : ℝ → ℝ) : IsSelfAdjoint (cfc u R) := cfc_predicate u R
theorem F_sq {u : ℝ → ℝ} (hu : Continuous u) (x : H) :
    ‖cfc u R x‖ ^ 2 = RCLike.re ⟪cfc (fun t => u t ^ 2) R x, x⟫_ℂ := by
  have h1 : cfc (fun t => u t ^ 2) R = cfc u R * cfc u R := by
    rw [← F_mul hR hu hu]; simp only [sq]
  have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (F_sa hR u))
  rw [h1]
  have : ⟪(cfc u R * cfc u R) x, x⟫_ℂ = ⟪cfc u R x, cfc u R x⟫_ℂ := hs (cfc u R x) x
  rw [this, inner_self_eq_norm_sq]
theorem sq_add {a b c : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (h : ∀ t ∈ spectrum ℝ R, a t ^ 2 + b t ^ 2 = c t ^ 2) (x : H) :
    ‖cfc a R x‖ ^ 2 + ‖cfc b R x‖ ^ 2 = ‖cfc c R x‖ ^ 2 := by
  rw [F_sq hR ha, F_sq hR hb, F_sq hR hc]
  have : cfc (fun t => c t ^ 2) R = cfc (fun t => a t ^ 2) R + cfc (fun t => b t ^ 2) R := by
    rw [← cfc_add R (fun t => a t ^ 2) (fun t => b t ^ 2) (by fun_prop) (by fun_prop)]
    exact cfc_congr fun t ht => (h t ht).symm
  rw [this]; simp only [ContinuousLinearMap.add_apply, inner_add_left, map_add]
theorem norm_cfc_const_mul_apply (k : ℝ) {v : ℝ → ℝ} (hv : Continuous v) (x : H) :
    ‖cfc (fun t => k * v t) R x‖ = |k| * ‖cfc v R x‖ := by
  have : cfc (fun t => k * v t) R = k • cfc v R := cfc_const_mul k v R hv.continuousOn
  rw [this]; simp only [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs]
theorem cmp {u v : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ t ∈ spectrum ℝ R, |u t| ≤ k * |v t|) (x : H) : ‖cfc u R x‖ ≤ k * ‖cfc v R x‖ := by
  have hw : Continuous fun t => Real.sqrt ((k * v t) ^ 2 - u t ^ 2) := by fun_prop
  have hkv : Continuous fun t => k * v t := by fun_prop
  have e := sq_add hR hu hw hkv (fun t ht => by
    have h0 : u t ^ 2 ≤ (k * v t) ^ 2 := by
      rw [← sq_abs (u t), ← sq_abs (k * v t), abs_mul, abs_of_nonneg hk]
      exact pow_le_pow_left₀ (abs_nonneg _) (h t ht) 2
    rw [Real.sq_sqrt (by linarith)]; ring) x
  rw [norm_cfc_const_mul_apply hR k hv, abs_of_nonneg hk] at e
  have h2 : ‖cfc u R x‖ ^ 2 ≤ (k * ‖cfc v R x‖) ^ 2 := by nlinarith [sq_nonneg ‖cfc (fun t => Real.sqrt ((k * v t) ^ 2 - u t ^ 2)) R x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
theorem F_one (x : H) : cfc (fun _ : ℝ => (1 : ℝ)) R x = x := by
  rw [cfc_const_one ℝ R]; rfl
theorem F_id : cfc (fun t : ℝ => t) R = R := cfc_id' ℝ R
theorem F_comm {P : H →L[ℂ] H} (c : Commute P R) (u : ℝ → ℝ) : Commute P (cfc u R) := (c.symm.cfc_real u).symm
theorem re_R (hσ : ∀ t ∈ spectrum ℝ R, 0 ≤ t) (y : H) :
    RCLike.re ⟪R y, y⟫_ℂ = ‖cfc Real.sqrt R y‖ ^ 2 := by
  rw [F_sq hR Real.continuous_sqrt]
  congr 2
  have : cfc (fun t => Real.sqrt t ^ 2) R = cfc (fun t : ℝ => t) R :=
    cfc_congr fun t ht => Real.sq_sqrt (hσ t ht)
  rw [this, F_id hR]
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
def cut (a t : ℝ) : ℝ := max 0 (min 1 ((t - a) / a))
theorem cut_cont (a : ℝ) : Continuous (cut a) := by unfold cut; fun_prop
theorem cut_nn (a t : ℝ) : 0 ≤ cut a t := le_max_left _ _
theorem cut_le (a t : ℝ) : cut a t ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem cut_lo {a t : ℝ} (ha : 0 < a) (h : t ≤ a) : cut a t = 0 := by
  have : (t - a) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  exact max_eq_left ((min_le_right _ _).trans this)
theorem cut_hi {a t : ℝ} (ha : 0 < a) (h : 2 * a ≤ t) : cut a t = 1 := by
  have : 1 ≤ (t - a) / a := by rw [le_div_iff₀ ha]; linarith
  unfold cut; rw [min_eq_left this]; simp
def r1 (a t : ℝ) : ℝ := Real.sqrt (cut a t)
def r2 (a t : ℝ) : ℝ := Real.sqrt (1 - cut a t)
def ps (a t : ℝ) : ℝ := r1 a t / max t a
def ff (a t : ℝ) : ℝ := r1 a t - a * ((1 - t) * ps a t)
theorem r1_cont (a : ℝ) : Continuous (r1 a) := (cut_cont a).sqrt
theorem r2_cont (a : ℝ) : Continuous (r2 a) := (continuous_const.sub (cut_cont a)).sqrt
theorem ps_cont {a : ℝ} (ha : 0 < a) : Continuous (ps a) :=
  (r1_cont a).div (by fun_prop) fun t => (lt_of_lt_of_le ha (le_max_right _ _)).ne'
theorem continuous_ff₂ {a : ℝ} (ha : 0 < a) : Continuous (ff a) := by
  have := ps_cont ha; unfold ff; have := r1_cont a; fun_prop
theorem r_sum (a t : ℝ) : r1 a t ^ 2 + r2 a t ^ 2 = 1 ^ 2 := by
  rw [r1, r2, Real.sq_sqrt (cut_nn a t), Real.sq_sqrt (by linarith [cut_le a t])]; ring
theorem r1_lo {a t : ℝ} (ha : 0 < a) (h : t ≤ a) : r1 a t = 0 := by simp [r1, cut_lo ha h]
theorem r2_hi {a t : ℝ} (ha : 0 < a) (h : 2 * a ≤ t) : r2 a t = 0 := by simp [r2, cut_hi ha h]
theorem r1_eq {a : ℝ} (ha : 0 < a) (t : ℝ) : r1 a t = t * ps a t := by
  rcases le_total t a with h | h
  · simp [ps, r1_lo ha h]
  · have : 0 < t := ha.trans_le h
    rw [ps, max_eq_left h]; field_simp
theorem abs_ff_le_or_r1_eq_zero {a t η : ℝ} (ha : 0 < a) (h0 : 0 ≤ t) (h1 : t ≤ 1) (hη : a < t → η ≤ a * (1 - t) / t) (hη0 : 0 ≤ η) :
    |ff a t| ≤ (1 - η) * |r1 a t| ∨ r1 a t = 0 := by
  rcases le_or_gt t a with h | h
  · exact Or.inr (r1_lo ha h)
  · left
    have ht : 0 < t := ha.trans h
    have e : ff a t = (1 - a * (1 - t) / t) * r1 a t := by
      rw [ff, ps, max_eq_left h.le]; field_simp
    have hu : a * (1 - t) / t ≤ 1 := by
      rw [div_le_one ht]; nlinarith
    have hr : 0 ≤ r1 a t := Real.sqrt_nonneg _
    rw [e, abs_mul, abs_of_nonneg hr, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith [hη h]) hr
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R P Q : H →L[ℂ] H}
theorem ident (hR : IsSelfAdjoint R) {a : ℝ} (ha : 0 < a) (hQ : Q * R = P * (1 - R)) :
    (P - a • Q) * cfc (r1 a) R = P * cfc (ff a) R := by
  have hps := ps_cont ha
  have e1 : cfc (r1 a) R = R * cfc (ps a) R := by
    have := F_mul hR (u := fun t => t) continuous_id hps
    rw [F_id hR] at this
    rw [← this]
    exact cfc_congr fun t _ => r1_eq ha t
  have e2 : cfc (fun t : ℝ => 1 - t) R = 1 - R := by
    rw [cfc_sub (R := ℝ) (a := R) (fun _ => 1) (fun t => t) (by fun_prop) (by fun_prop), cfc_const_one ℝ R, F_id hR]
  have e3 : cfc (ff a) R = cfc (r1 a) R - a • ((1 - R) * cfc (ps a) R) := by
    have hm : Continuous fun t : ℝ => (1 - t) * ps a t := by fun_prop
    rw [← e2, ← F_mul hR (by fun_prop) hps, ← cfc_const_mul a _ R hm.continuousOn]
    exact cfc_sub (R := ℝ) (a := R) _ _ (r1_cont a).continuousOn (by fun_prop)
  rw [e3, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  congr 2
  conv_lhs => rw [e1]
  rw [← mul_assoc, hQ, mul_assoc]
theorem pow_le (hP : ∀ y, ‖P y‖ ≤ ‖y‖) (n : ℕ) (y : H) : ‖(P ^ n) y‖ ≤ ‖y‖ := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact (ih (P y)).trans (hP y)
theorem pow_dec (hR : IsSelfAdjoint R) (hσ : ∀ t ∈ spectrum ℝ R, 0 ≤ t) (cP : Commute P R) {r : ℝ → ℝ} (hr : Continuous r)
    {q C t₁ : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t₁) (hz : ∀ t ∈ spectrum ℝ R, t₁ < t → r t = 0)
    (hb : ∀ y, ‖P y‖ ^ 2 ≤ q * ‖y‖ ^ 2 + C * RCLike.re ⟪R y, y⟫_ℂ) (n : ℕ) (u : H) :
    ‖(P ^ n) (cfc r R u)‖ ^ 2 ≤ (q + C * t₁) ^ n * ‖cfc r R u‖ ^ 2 := by
  have one : ∀ u, ‖P (cfc r R u)‖ ^ 2 ≤ (q + C * t₁) * ‖cfc r R u‖ ^ 2 := fun u => by
    refine (hb _).trans ?_
    rw [re_R hR hσ, add_mul]
    have h1 : ‖cfc Real.sqrt R (cfc r R u)‖ ≤ Real.sqrt t₁ * ‖cfc r R u‖ := by
      have e : cfc Real.sqrt R (cfc r R u) = cfc (fun t => Real.sqrt t * r t) R u := by
        rw [F_mul hR Real.continuous_sqrt hr]; rfl
      rw [e]
      refine cmp hR (Real.sqrt_nonneg _) (by fun_prop) hr (fun t h => ?_) u
      rcases le_or_gt t t₁ with h' | h'
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h') (abs_nonneg _)
      · simp [hz t h h']
    have h2 : ‖cfc Real.sqrt R (cfc r R u)‖ ^ 2 ≤ t₁ * ‖cfc r R u‖ ^ 2 := by
      calc _ ≤ (Real.sqrt t₁ * ‖cfc r R u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt ht]
    nlinarith
  have hq : 0 ≤ q + C * t₁ ∨ ∀ u, cfc r R u = 0 := by
    by_cases h : 0 ≤ q + C * t₁
    · exact Or.inl h
    · refine Or.inr fun u => ?_
      have := one u
      by_contra hne
      have : 0 < ‖cfc r R u‖ ^ 2 := by positivity
      nlinarith [sq_nonneg ‖P (cfc r R u)‖]
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have e : (P ^ (n + 1)) (cfc r R u) = (P ^ n) (cfc r R (P u)) := by
      rw [pow_succ]
      have := congrArg (fun T : H →L[ℂ] H => T u) (F_comm hR cP r).eq
      simp only [ContinuousLinearMap.mul_apply] at this ⊢
      rw [this]
    have e' : cfc r R (P u) = P (cfc r R u) := by
      have := congrArg (fun T : H →L[ℂ] H => T u) (F_comm hR cP r).eq
      simpa using this.symm
    rcases hq with hq | hq
    · rw [e]; refine (ih _).trans ?_
      rw [e']
      calc _ ≤ (q + C * t₁) ^ n * ((q + C * t₁) * ‖cfc r R u‖ ^ 2) := mul_le_mul_of_nonneg_left (one u) (pow_nonneg hq n)
        _ = _ := by rw [pow_succ]; ring
    · simp [hq u]
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
theorem peak_abs {q C c : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (hC : 0 ≤ C) (hc : 0 < c) : ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℝ, ∃ (a : ℕ) (η : ℝ),
    0 < η ∧ η ≤ 1 / 2 ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (R P Q : H →L[ℂ] H),
      IsSelfAdjoint R → (∀ t ∈ spectrum ℝ R, 0 ≤ t ∧ t ≤ 1) → Commute P R → Commute Q R → (∀ y, ‖P y‖ ≤ ‖y‖) →
      (∀ y, ‖P y‖ ^ 2 ≤ q * ‖y‖ ^ 2 + C * RCLike.re ⟪R y, y⟫_ℂ) → Q * R = P * (1 - R) → (∀ y, ‖(P - ε • Q) y‖ ≤ M * ‖y‖) →
      ∀ x, ‖(P ^ a * (P - ε • Q)) x‖ ≤ ‖x‖ ∧ ∀ g : ℝ → ℝ, Continuous g → (∀ t, g t ≠ 0 → t ≤ 1 / (1 + c)) →
        ‖(P ^ a * (P - ε • Q)) (cfc g R x)‖ ≤ (1 - η) * ‖cfc g R x‖ := by
  set t₁ : ℝ := (1 - q) / (2 * (C + 1)) with ht₁
  have ht : 0 < t₁ := div_pos (by linarith) (by linarith)
  set e : ℝ := t₁ / 2 with he
  have hee : 0 < e := by positivity
  have h2e : 2 * e = t₁ := by rw [he]; ring
  have hCt : C * t₁ ≤ (1 - q) / 2 := by
    rw [ht₁, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  set q₁ : ℝ := q + C * t₁ with hq₁
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hq₁1 : q₁ < 1 := by linarith
  refine ⟨e, hee, fun M => ?_⟩
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (4 * (M ^ 2 + 1)) by positivity) hq₁1
  have ha' : q₁ ^ a * M ^ 2 ≤ 1 / 4 := by
    have h1 : q₁ ^ a * (4 * (M ^ 2 + 1)) ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at ha; exact ha.le
    nlinarith [pow_nonneg hq₁0 a, sq_nonneg M]
  refine ⟨a, min (e * c) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  intro H _ _ _ R P Q hR hσ cP cQ hP hb hQ hM x
  set η : ℝ := min (e * c) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  set E : H →L[ℂ] H := P - e • Q with hE
  set B : H →L[ℂ] H := P ^ a * E with hB
  have cE : Commute E R := cP.sub_left (cQ.smul_left e)
  have cB : Commute B R := (cP.pow_left a).mul_left cE
  have c1 := r1_cont e
  have c2 := r2_cont e
  have hcm : ∀ (T : H →L[ℂ] H), Commute T R → ∀ (r : ℝ → ℝ) y, T (cfc r R y) = cfc r R (T y) := fun T hT r y => by
    have := congrArg (fun T' : H →L[ℂ] H => T' y) (F_comm hR hT r).eq
    simpa using this
  have A1 : ∀ y, ‖B (cfc (r1 e) R y)‖ ≤ ‖cfc (ff e) R y‖ := fun y => by
    have := congrArg (fun T' : H →L[ℂ] H => T' y) (ident hR hee hQ)
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [hB, ContinuousLinearMap.mul_apply, hE, this]
    exact (pow_le hP a _).trans (hP _)
  have A2 : ∀ y, ‖B (cfc (r2 e) R y)‖ ^ 2 ≤ 1 / 4 * ‖cfc (r2 e) R y‖ ^ 2 := fun y => by
    have e1 : B (cfc (r2 e) R y) = (P ^ a) (cfc (r2 e) R (E y)) := by
      rw [hB, ContinuousLinearMap.mul_apply, hcm E cE]
    have h1 := pow_dec hR (fun t h => (hσ t h).1) cP c2 hC ht.le (fun t _ h => r2_hi hee (by linarith)) hb a (E y)
    have h2 : ‖cfc (r2 e) R (E y)‖ ≤ M * ‖cfc (r2 e) R y‖ := by
      rw [← hcm E cE]; exact hM _
    have h3 : ‖cfc (r2 e) R (E y)‖ ^ 2 ≤ M ^ 2 * ‖cfc (r2 e) R y‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [e1]
    calc _ ≤ q₁ ^ a * ‖cfc (r2 e) R (E y)‖ ^ 2 := h1
      _ ≤ q₁ ^ a * (M ^ 2 * ‖cfc (r2 e) R y‖ ^ 2) := mul_le_mul_of_nonneg_left h3 (pow_nonneg hq₁0 a)
      _ = q₁ ^ a * M ^ 2 * ‖cfc (r2 e) R y‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha' (by positivity)
  have split : ∀ (T : H →L[ℂ] H), Commute T R → ∀ y, ‖T y‖ ^ 2 = ‖T (cfc (r1 e) R y)‖ ^ 2 + ‖T (cfc (r2 e) R y)‖ ^ 2 := fun T hT y => by
    rw [hcm T hT, hcm T hT, sq_add hR c1 c2 continuous_const (fun t _ => r_sum e t) (T y), F_one hR]
  have nsplit : ∀ y, ‖y‖ ^ 2 = ‖cfc (r1 e) R y‖ ^ 2 + ‖cfc (r2 e) R y‖ ^ 2 := fun y => by
    rw [sq_add hR c1 c2 continuous_const (fun t _ => r_sum e t) y, F_one hR]
  have cf := continuous_ff₂ hee
  have key : ∀ t ∈ spectrum ℝ R, ∀ η' : ℝ, 0 ≤ η' → (e < t → η' ≤ e * (1 - t) / t) → |ff e t| ≤ (1 - η') * |r1 e t| := fun t ht' η' h0 h1 => by
    rcases abs_ff_le_or_r1_eq_zero hee (hσ t ht').1 (hσ t ht').2 h1 h0 with h' | h'
    · exact h'
    · simp [ff, h', ps]
  have fin : ∀ y, ∀ κ : ℝ, 1 / 2 ≤ κ → κ ≤ 1 → ‖cfc (ff e) R y‖ ≤ κ * ‖cfc (r1 e) R y‖ → ‖B y‖ ≤ κ * ‖y‖ := fun y κ k1 k2 h => by
    have h1 := split B cB y
    have h2 := nsplit y
    have h3 := A1 y
    have h4 := A2 y
    have h5 : ‖B (cfc (r1 e) R y)‖ ^ 2 ≤ (κ * ‖cfc (r1 e) R y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h3.trans h) 2
    have h6 : ‖B y‖ ^ 2 ≤ (κ * ‖y‖) ^ 2 := by
      rw [h1, mul_pow, h2]; rw [mul_pow] at h5
      have : (1 / 4 : ℝ) ≤ κ ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖cfc (r2 e) R y‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h6
  refine ⟨?_, fun g hg hsupp => ?_⟩
  · have h1 : ‖cfc (ff e) R x‖ ≤ 1 * ‖cfc (r1 e) R x‖ := by
      refine cmp hR zero_le_one cf c1 (fun t ht' => ?_) x
      have := key t ht' 0 le_rfl (fun h => div_nonneg (mul_nonneg hee.le (by linarith [(hσ t ht').2])) (by linarith))
      simpa using this
    simpa using fin x 1 (by norm_num) le_rfl h1
  · refine fin _ (1 - η) (by linarith) (by linarith) ?_
    rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← F_mul hR cf hg, ← F_mul hR c1 hg]
    have h := cmp hR (k := 1 - η) (by linarith) (u := fun t => ff e t * g t) (v := fun t => r1 e t * g t) (by fun_prop) (by fun_prop) (fun t ht' => ?_) x
    · exact h
    · rw [abs_mul, abs_mul, ← mul_assoc]
      by_cases hg0 : g t = 0
      · simp [hg0]
      · refine mul_le_mul_of_nonneg_right (key t ht' η hη0.le fun h => ?_) (abs_nonneg _)
        have hpos : 0 < t := hee.trans h
        have h3 := hsupp t hg0
        rw [le_div_iff₀ (by linarith)] at h3
        rw [le_div_iff₀ hpos]
        have h4 : η ≤ e * c := min_le_left _ _
        nlinarith
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R R₀ : H →L[ℂ] H}
theorem spec01 (hs : IsSelfAdjoint R) (h0 : ∀ c, 0 ≤ RCLike.re ⟪R c, c⟫_ℂ) (h1 : ‖R‖ ≤ 1) :
    ∀ t ∈ spectrum ℝ R, 0 ≤ t ∧ t ≤ 1 := fun t ht => by
  have hp : 0 ≤ R := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ContinuousLinearMap.isPositive_def'.2 ⟨hs, fun x => ?_⟩
    exact h0 x
  refine ⟨spectrum_nonneg_of_nonneg hp ht, ?_⟩
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact absurd (isUnit_of_subsingleton _) (spectrum.mem_iff.1 ht)
  · have := spectrum.norm_le_norm_of_mem ht
    exact (le_abs_self t).trans (this.trans h1)
theorem cs (hs : IsSelfAdjoint R) (hσ : ∀ t ∈ spectrum ℝ R, 0 ≤ t) (u v : H) :
    ‖⟪R u, v⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪R u, u⟫_ℂ * RCLike.re ⟪R v, v⟫_ℂ := by
  have e : R = cfc Real.sqrt R * cfc Real.sqrt R := by
    rw [← F_mul hs Real.continuous_sqrt Real.continuous_sqrt]
    conv_lhs => rw [← F_id hs (R := R)]
    exact cfc_congr fun t ht => (Real.mul_self_sqrt (hσ t ht)).symm
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (F_sa hs Real.sqrt)
  have e1 : ⟪R u, v⟫_ℂ = ⟪cfc Real.sqrt R u, cfc Real.sqrt R v⟫_ℂ := by
    conv_lhs => rw [e]
    exact hsym _ _
  rw [re_R hs hσ, re_R hs hσ, e1, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
theorem in_closure {C E : Submodule ℂ H} (hC : IsClosed (C : Set H)) (hE : E ≤ C)
    (hd : ∀ v ∈ C, (∀ e ∈ E, ⟪v, e⟫_ℂ = 0) → v = 0) {u : H} (hu : u ∈ C) : u ∈ E.topologicalClosure := by
  have hKC : E.topologicalClosure ≤ C := E.topologicalClosure_minimal hE hC
  have : CompleteSpace E.topologicalClosure := (E.isClosed_topologicalClosure).completeSpace_coe
  obtain ⟨y, hy, z, hz, e⟩ := E.topologicalClosure.exists_add_mem_mem_orthogonal u
  have hzC : z ∈ C := by
    have : z = u - y := by rw [e]; abel
    rw [this]; exact C.sub_mem hu (hKC hy)
  have : z = 0 := hd z hzC fun e' he' => by
    have := (Submodule.mem_orthogonal' _ _).1 hz e' (E.le_topologicalClosure he')
    exact this
  rw [e, this, add_zero]; exact hy
structure Dom (C : Submodule ℂ H) (V : Submodule ℂ H) (Y : V →ₗ[ℂ] H) (D : V →ₗ[ℂ] V) (R R₀ : H →L[ℂ] H) : Prop where
  cl : IsClosed (C : Set H)
  le : V ≤ C
  sa : IsSelfAdjoint R
  sa₀ : IsSelfAdjoint R₀
  sp : ∀ t ∈ spectrum ℝ R, 0 ≤ t ∧ t ≤ 1
  sp₀ : ∀ t ∈ spectrum ℝ R₀, 0 ≤ t ∧ t ≤ 1
  inv : ∀ c ∈ C, R c ∈ C
  inv₀ : ∀ c ∈ C, R₀ c ∈ C
  MapsIntoDomain : ∀ c : V, Y c ∈ C
  res : ∀ c : V, R (c + Y c) = c
  res₀ : ∀ c : V, R₀ ((c : H) + (D c : H)) = c
  dn : ∀ v ∈ C, (∀ c : V, ⟪v, (c : H) + Y c⟫_ℂ = 0) → v = 0
  dn₀ : ∀ m : ℕ, ∀ v ∈ C, (∀ c : V, ⟪v, ((((1 : Module.End ℂ V) + D) ^ m) c : H)⟫_ℂ = 0) → v = 0
  form : ∀ c : V, RCLike.re ⟪(c : H), (D c : H)⟫_ℂ ≤ RCLike.re ⟪(c : H), Y c⟫_ℂ
variable {C V : Submodule ℂ H} {Y : V →ₗ[ℂ] H} {D : V →ₗ[ℂ] V}
def rY (Y : V →ₗ[ℂ] H) : Submodule ℂ H := LinearMap.range (V.subtype + Y)
theorem Dom.cs₁ (h : Dom C V Y D R R₀) (c : V) (u : H) :
    ‖⟪(c : H), u⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪(c : H), (c : H) + Y c⟫_ℂ * RCLike.re ⟪R u, u⟫_ℂ := by
  have := cs h.sa (fun t ht => (h.sp t ht).1) ((c : H) + Y c) u
  rwa [h.res] at this
theorem Dom.le₀ (h : Dom C V Y D R R₀) {u : H} (hu : u ∈ C) :
    RCLike.re ⟪R u, u⟫_ℂ ≤ RCLike.re ⟪R₀ u, u⟫_ℂ := by
  have hcl : u ∈ (rY Y).topologicalClosure := by
    refine in_closure h.cl ?_ ?_ hu
    · rintro _ ⟨c, rfl⟩; exact C.add_mem (h.le c.2) (h.MapsIntoDomain c)
    · intro v hv hz
      exact h.dn v hv fun c => hz _ ⟨c, rfl⟩
  have hclosed : IsClosed {u : H | RCLike.re ⟪R u, u⟫_ℂ ≤ RCLike.re ⟪R₀ u, u⟫_ℂ} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (rY Y : Set H)) ?_ hclosed hcl
  rintro _ ⟨c, rfl⟩
  show RCLike.re ⟪R ((c : H) + Y c), (c : H) + Y c⟫_ℂ ≤ RCLike.re ⟪R₀ ((c : H) + Y c), (c : H) + Y c⟫_ℂ
  set u : H := (c : H) + Y c with hu'
  set b : H := (c : H) + (D c : H) with hb
  rw [h.res]
  set a : ℝ := RCLike.re ⟪(c : H), u⟫_ℂ with ha
  have ha0 : 0 ≤ RCLike.re ⟪R u, u⟫_ℂ :=
    (by have := re_R h.sa (fun t ht => (h.sp t ht).1) u; rw [this]; positivity)
  have ha1 : a = RCLike.re ⟪R u, u⟫_ℂ := by rw [ha, hu', h.res]
  have h1 := cs h.sa₀ (fun t ht => (h.sp₀ t ht).1) b u
  rw [hb, h.res₀, ← hb] at h1
  have h2 : RCLike.re ⟪(c : H), b⟫_ℂ ≤ a := by
    rw [ha, hb, hu', inner_add_right, inner_add_right, map_add, map_add]
    linarith [h.form c]
  have h3 : a ^ 2 ≤ ‖⟪(c : H), u⟫_ℂ‖ ^ 2 := by
    rw [ha]; exact pow_le_pow_left₀ (by rw [← ha, ha1]; exact ha0) (RCLike.re_le_norm _) 2
  have h0 : 0 ≤ RCLike.re ⟪R₀ u, u⟫_ℂ := by
    have := re_R h.sa₀ (fun t ht => (h.sp₀ t ht).1) u; rw [this]; positivity
  have h4 : a ^ 2 ≤ a * RCLike.re ⟪R₀ u, u⟫_ℂ :=
    h3.trans (h1.trans (mul_le_mul_of_nonneg_right h2 h0))
  rcases eq_or_lt_of_le (show 0 ≤ a by rw [ha1]; exact ha0) with h5 | h5
  · rw [← h5]; exact h0
  · show a ≤ _
    by_contra h6
    rw [not_le] at h6
    nlinarith
theorem Dom.pow₀ (h : Dom C V Y D R R₀) (m : ℕ) (c : V) : (R₀ ^ m) ((((1 : Module.End ℂ V) + D) ^ m) c : H) = c := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [pow_succ R₀, pow_succ', ContinuousLinearMap.mul_apply, Module.End.mul_apply]
    have : R₀ ((((1 : Module.End ℂ V) + D) ((((1 : Module.End ℂ V) + D) ^ m) c) : V) : H) = (((((1 : Module.End ℂ V) + D) ^ m) c : V) : H) :=
      h.res₀ _
    rw [this]; exact ih c
theorem Dom.norm_pow_sq_le_inner_resolvent (h : Dom C V Y D R R₀) {m : ℕ} {Cn : ℝ} (hCn : 0 ≤ Cn)
    (hb : ∀ c : V, RCLike.re ⟪(c : H), (c : H) + Y c⟫_ℂ ≤ Cn * ‖((((1 : Module.End ℂ V) + D) ^ m) c : H)‖ ^ 2)
    {u : H} (hu : u ∈ C) : ‖(R₀ ^ m) u‖ ^ 2 ≤ Cn * RCLike.re ⟪R u, u⟫_ℂ := by
  set G : ℝ := RCLike.re ⟪R u, u⟫_ℂ with hG
  have hG0 : 0 ≤ G := by
    have := re_R h.sa (fun t ht => (h.sp t ht).1) u; rw [hG, this]; positivity
  have hpw : ∀ n : ℕ, (R₀ ^ n) u ∈ C := fun n => by
    induction n with
    | zero => simpa using hu
    | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_apply]; exact h.inv₀ _ ih
  set w : H := (R₀ ^ m) u with hw
  set E : Submodule ℂ H := Submodule.map V.subtype (LinearMap.range (((1 : Module.End ℂ V) + D) ^ m)) with hE
  have hcl : w ∈ E.topologicalClosure := by
    refine in_closure h.cl ?_ ?_ (hpw m)
    · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact h.le (Subtype.property _)
    · intro v hv hz
      exact h.dn₀ m v hv fun c => hz _ ⟨_, ⟨c, rfl⟩, rfl⟩
  have hclosed : IsClosed {v : H | ‖⟪v, w⟫_ℂ‖ ^ 2 ≤ Cn * G * ‖v‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have key : ‖⟪w, w⟫_ℂ‖ ^ 2 ≤ Cn * G * ‖w‖ ^ 2 := by
    refine closure_minimal (s := (E : Set H)) ?_ hclosed hcl
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    show ‖⟪((((1 : Module.End ℂ V) + D) ^ m) c : H), w⟫_ℂ‖ ^ 2 ≤ Cn * G * ‖((((1 : Module.End ℂ V) + D) ^ m) c : H)‖ ^ 2
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (h.sa₀.pow m)
    have e : ⟪((((1 : Module.End ℂ V) + D) ^ m) c : H), w⟫_ℂ = ⟪(c : H), u⟫_ℂ := by
      rw [hw]
      have := hsym ((((1 : Module.End ℂ V) + D) ^ m) c : H) u
      rw [← h.pow₀ m c]
      exact this.symm
    rw [e]
    refine (h.cs₁ c u).trans ?_
    calc _ ≤ Cn * ‖((((1 : Module.End ℂ V) + D) ^ m) c : H)‖ ^ 2 * G := mul_le_mul_of_nonneg_right (hb c) hG0
      _ = _ := by ring
  have e2 : ‖⟪w, w⟫_ℂ‖ = ‖w‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [e2] at key
  rcases eq_or_ne w 0 with h0 | h0
  · rw [h0]; simpa using mul_nonneg hCn hG0
  · have : 0 < ‖w‖ ^ 2 := by positivity
    nlinarith
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R R₀ P Q : H →L[ℂ] H} {C V : Submodule ℂ H}
section proj
variable [C.HasOrthogonalProjection]
theorem proj_comm (hs : IsSelfAdjoint R) (hi : ∀ c ∈ C, R c ∈ C) : Commute C.starProjection R := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hs
  ext y
  obtain ⟨c, hc, z, hz, rfl⟩ := C.exists_add_mem_mem_orthogonal y
  have hRz : R z ∈ Cᗮ := (Submodule.mem_orthogonal' _ _).2 fun u hu => by
    have : ⟪R z, u⟫_ℂ = ⟪z, R u⟫_ℂ := hsym z u
    rw [this]; exact (Submodule.mem_orthogonal' _ _).1 hz _ (hi u hu)
  have p1 : C.starProjection c = c := Submodule.starProjection_eq_self_iff.2 hc
  have p2 : ∀ {z}, z ∈ Cᗮ → C.starProjection z = 0 := fun h => (Submodule.starProjection_apply_eq_zero_iff _).2 h
  simp only [ContinuousLinearMap.mul_apply, map_add, p1, p2 hz, p2 hRz, add_zero, map_zero,
    Submodule.starProjection_eq_self_iff.2 (hi c hc)]
theorem proj_mem (y : H) : C.starProjection y ∈ C := Submodule.starProjection_apply_mem _ _
theorem proj_self {c : H} (hc : c ∈ C) : C.starProjection c = c := Submodule.starProjection_eq_self_iff.2 hc
theorem proj_le (y : H) : ‖C.starProjection y‖ ≤ ‖y‖ := Submodule.norm_starProjection_apply_le _ _
theorem commute_mul_starProjection (hs : IsSelfAdjoint R) (hi : ∀ c ∈ C, R c ∈ C) (hc : ∀ c ∈ C, P (R c) = R (P c)) :
    Commute (P * C.starProjection) R := by
  ext y
  have := congrArg (fun T : H →L[ℂ] H => T y) (proj_comm hs hi).eq
  simp only [ContinuousLinearMap.mul_apply] at this ⊢
  rw [this, hc _ (proj_mem y)]
theorem cfc_mem (hs : IsSelfAdjoint R) (hi : ∀ c ∈ C, R c ∈ C) (r : ℝ → ℝ) {y : H} (hy : y ∈ C) : cfc r R y ∈ C := by
  have := congrArg (fun T : H →L[ℂ] H => T y) (F_comm hs (proj_comm hs hi) r).eq
  simp only [ContinuousLinearMap.mul_apply, proj_self hy] at this
  rw [← this]; exact proj_mem _
theorem re_proj (hs : IsSelfAdjoint R) (hσ : ∀ t ∈ spectrum ℝ R, 0 ≤ t) (hi : ∀ c ∈ C, R c ∈ C) (y : H) :
    RCLike.re ⟪R (C.starProjection y), C.starProjection y⟫_ℂ ≤ RCLike.re ⟪R y, y⟫_ℂ := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hs
  obtain ⟨c, hc, z, hz, rfl⟩ := C.exists_add_mem_mem_orthogonal y
  have p2 : C.starProjection z = 0 := (Submodule.starProjection_apply_eq_zero_iff _).2 hz
  simp only [map_add, proj_self hc, p2, add_zero, inner_add_left, inner_add_right]
  have h1 : ⟪R c, z⟫_ℂ = 0 := by
    rw [← inner_conj_symm]; simp [(Submodule.mem_orthogonal' _ _).1 hz _ (hi c hc)]
  have h2 : ⟪R z, c⟫_ℂ = 0 := by
    have : ⟪R z, c⟫_ℂ = ⟪z, R c⟫_ℂ := hsym z c
    rw [this]; exact (Submodule.mem_orthogonal' _ _).1 hz _ (hi c hc)
  rw [h1, h2]
  have := re_R hs hσ z
  have h3 : 0 ≤ RCLike.re ⟪R z, z⟫_ℂ := by rw [this]; positivity
  simpa using h3
end proj
variable {Y : V →ₗ[ℂ] H} {D : V →ₗ[ℂ] V}
theorem bP (h : Dom C V Y D R R₀) [C.HasOrthogonalProjection] {η₀ Cn : ℝ} {m : ℕ} (hη : 0 ≤ η₀) (hη1 : η₀ ≤ 1) (hCn : 0 ≤ Cn)
    (hb : ∀ c : V, RCLike.re ⟪(c : H), (c : H) + Y c⟫_ℂ ≤ Cn * ‖((((1 : Module.End ℂ V) + D) ^ m) c : H)‖ ^ 2)
    (pC : ∀ c ∈ C, P c ∈ C) (pc₀ : ∀ c ∈ C, P (R₀ c) = R₀ (P c)) (hP : ∀ c ∈ C, ‖P c‖ ≤ ‖c‖)
    (hg : ∀ x ∈ C, ∀ g : ℝ → ℝ, Continuous g → (∀ t, g t ≠ 0 → t ≤ 1 / (1 + 1)) → ‖P (cfc g R₀ x)‖ ≤ (1 - η₀) * ‖cfc g R₀ x‖)
    {y : H} (hy : y ∈ C) : ‖P y‖ ^ 2 ≤ (1 - η₀) ^ 2 * ‖y‖ ^ 2 + ((4 : ℝ) ^ m) ^ 2 * Cn * RCLike.re ⟪R y, y⟫_ℂ := by
  have hs := h.sa₀
  have cT := commute_mul_starProjection hs h.inv₀ pc₀
  set T : H →L[ℂ] H := P * C.starProjection with hT
  have Te : ∀ c ∈ C, T c = P c := fun c hc => by rw [hT, ContinuousLinearMap.mul_apply, proj_self hc]
  have ha : (0 : ℝ) < 1 / 4 := by norm_num
  have c1 := r1_cont (1 / 4)
  have c2 := r2_cont (1 / 4)
  have hcm : ∀ (r : ℝ → ℝ) y, T (cfc r R₀ y) = cfc r R₀ (T y) := fun r y => by
    have := congrArg (fun T' : H →L[ℂ] H => T' y) (F_comm hs cT r).eq
    simpa using this
  have e1 := sq_add hs c1 c2 continuous_const (fun t _ => r_sum (1 / 4) t) (T y)
  have e2 := sq_add hs c1 c2 continuous_const (fun t _ => r_sum (1 / 4) t) y
  rw [F_one hs] at e1 e2
  rw [← hcm, ← hcm, Te _ (cfc_mem hs h.inv₀ _ hy), Te _ (cfc_mem hs h.inv₀ _ hy), Te _ hy] at e1
  have m1 := cfc_mem hs h.inv₀ (r1 (1 / 4)) hy
  have b1 := hP _ m1
  have b2 := hg y hy (r2 (1 / 4)) c2 (fun t ht => by
    by_contra h'
    exact ht (r2_hi ha (by linarith [not_le.1 h'])))
  have b3 : ‖cfc (r1 (1 / 4)) R₀ y‖ ≤ (4 : ℝ) ^ m * ‖(R₀ ^ m) y‖ := by
    have e : cfc (fun t : ℝ => t ^ m) R₀ = R₀ ^ m := cfc_pow_id R₀ m
    rw [← e]
    refine cmp hs (by positivity) c1 (by fun_prop) (fun t ht => ?_) y
    have h0 := (h.sp₀ t ht).1
    rcases le_or_gt t (1 / 4) with h' | h'
    · rw [r1_lo ha h']; simp
    · have h1 : r1 (1 / 4) t ≤ 1 := Real.sqrt_le_one.2 (cut_le _ _)
      rw [abs_of_nonneg (show 0 ≤ r1 (1 / 4) t from Real.sqrt_nonneg _), abs_of_nonneg (pow_nonneg h0 m), ← mul_pow]
      exact h1.trans (one_le_pow₀ (by linarith))
  have b4 := h.norm_pow_sq_le_inner_resolvent hCn hb hy
  have b5 : ‖cfc (r1 (1 / 4)) R₀ y‖ ^ 2 ≤ ((4 : ℝ) ^ m) ^ 2 * Cn * RCLike.re ⟪R y, y⟫_ℂ := by
    calc _ ≤ ((4 : ℝ) ^ m * ‖(R₀ ^ m) y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b3 2
      _ = ((4 : ℝ) ^ m) ^ 2 * ‖(R₀ ^ m) y‖ ^ 2 := by ring
      _ ≤ ((4 : ℝ) ^ m) ^ 2 * (Cn * RCLike.re ⟪R y, y⟫_ℂ) := mul_le_mul_of_nonneg_left b4 (by positivity)
      _ = _ := by ring
  have b6 : ‖P (cfc (r1 (1 / 4)) R₀ y)‖ ^ 2 ≤ ‖cfc (r1 (1 / 4)) R₀ y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b1 2
  have b7 : ‖P (cfc (r2 (1 / 4)) R₀ y)‖ ^ 2 ≤ (1 - η₀) ^ 2 * ‖cfc (r2 (1 / 4)) R₀ y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) b2 2
  have b8 : (1 - η₀) ^ 2 ≤ 1 := by nlinarith
  have b9 : 0 ≤ (1 - η₀) ^ 2 := by positivity
  rw [← e1, ← e2]
  nlinarith [sq_nonneg ‖cfc (r1 (1 / 4)) R₀ y‖]
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R R₀ P Q : H →L[ℂ] H} {C V : Submodule ℂ H} {Y : V →ₗ[ℂ] H} {D : V →ₗ[ℂ] V}
theorem Dom.apply_resolvent_eq_sub (h : Dom C V Y D R R₀) (hYQ : ∀ c : V, Q c = P (Y c)) {u : H} (hu : u ∈ C) : Q (R u) = P (u - R u) := by
  have hcl : u ∈ (rY Y).topologicalClosure := by
    refine in_closure h.cl ?_ ?_ hu
    · rintro _ ⟨c, rfl⟩; exact C.add_mem (h.le c.2) (h.MapsIntoDomain c)
    · intro v hv hz
      exact h.dn v hv fun c => hz _ ⟨c, rfl⟩
  have hclosed : IsClosed {u : H | Q (R u) = P (u - R u)} := isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (rY Y : Set H)) ?_ hclosed hcl
  rintro _ ⟨c, rfl⟩
  show Q (R ((c : H) + Y c)) = P (((c : H) + Y c) - R ((c : H) + Y c))
  rw [h.res, hYQ, add_sub_cancel_left]
theorem Dom.fix₀ (h : Dom C V Y D R R₀) {x : H} (hx : x ∈ C) (e : R x = x) : R₀ x = x := by
  have h1 := h.le₀ hx
  rw [e, inner_self_eq_norm_sq] at h1
  have h2 : ‖R₀ x‖ ≤ ‖x‖ := by
    have := cmp h.sa₀ zero_le_one (u := fun t => t) (v := fun _ => 1) (by fun_prop) continuous_const (fun t ht => by
      have := h.sp₀ t ht; rw [abs_of_nonneg this.1]; simpa using this.2) x
    rw [F_id h.sa₀, F_one h.sa₀] at this; simpa using this
  have h3 : ‖R₀ x - x‖ ^ 2 = ‖R₀ x‖ ^ 2 - 2 * RCLike.re ⟪R₀ x, x⟫_ℂ + ‖x‖ ^ 2 := by
    exact @norm_sub_sq ℂ _ _ _ _ _ _
  have h4 : ‖R₀ x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h5 : ‖R₀ x - x‖ ^ 2 ≤ 0 := by rw [h3]; linarith
  have h6 : ‖R₀ x - x‖ = 0 := by nlinarith [norm_nonneg (R₀ x - x)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h6)
theorem mul_starProjection_pow_apply_of_mem [C.HasOrthogonalProjection] (pC : ∀ c ∈ C, P c ∈ C) (n : ℕ) {z : H} (hz : z ∈ C) :
    ((P * C.starProjection) ^ n) z = (P ^ n) z ∧ (P ^ n) z ∈ C := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih.1,
      ContinuousLinearMap.mul_apply, proj_self ih.2]
    exact ⟨rfl, pC _ ih.2⟩
theorem peak_C {η₀ Cn c : ℝ} (m : ℕ) (h0 : 0 < η₀) (h1 : η₀ ≤ 1) (hCn : 0 ≤ Cn) (hc : 0 < c) : ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℝ, 0 ≤ M →
    ∃ (a : ℕ) (η : ℝ), 0 < η ∧ η ≤ 1 / 2 ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (C V : Submodule ℂ H) (Y : V →ₗ[ℂ] H) (D : V →ₗ[ℂ] V) (R R₀ P Q : H →L[ℂ] H), Dom C V Y D R R₀ →
      (∀ c : V, RCLike.re ⟪(c : H), (c : H) + Y c⟫_ℂ ≤ Cn * ‖((((1 : Module.End ℂ V) + D) ^ m) c : H)‖ ^ 2) →
      (∀ c ∈ C, P c ∈ C) → (∀ c ∈ C, Q c ∈ C) → (∀ c ∈ C, P (R c) = R (P c)) → (∀ c ∈ C, Q (R c) = R (Q c)) →
      (∀ c ∈ C, P (R₀ c) = R₀ (P c)) → (∀ c ∈ C, ‖P c‖ ≤ ‖c‖) →
      (∀ x ∈ C, ∀ g : ℝ → ℝ, Continuous g → (∀ t, g t ≠ 0 → t ≤ 1 / (1 + 1)) → ‖P (cfc g R₀ x)‖ ≤ (1 - η₀) * ‖cfc g R₀ x‖) →
      (∀ x ∈ C, R₀ x = x → P x = x) → (∀ c : V, Q c = P (Y c)) → (∀ y ∈ C, ‖(P - ε • Q) y‖ ≤ M * ‖y‖) →
      ∀ x ∈ C, ‖(P ^ a) ((P - ε • Q) x)‖ ≤ ‖x‖ ∧ (∀ g : ℝ → ℝ, Continuous g → (∀ t, g t ≠ 0 → t ≤ 1 / (1 + c)) →
        ‖(P ^ a) ((P - ε • Q) (cfc g R x))‖ ≤ (1 - η) * ‖cfc g R x‖) ∧ (R x = x → (P ^ a) ((P - ε • Q) x) = x) := by
  have hq0 : 0 ≤ (1 - η₀) ^ 2 := by positivity
  have hq1 : (1 - η₀) ^ 2 < 1 := by nlinarith
  have hC' : 0 ≤ ((4 : ℝ) ^ m) ^ 2 * Cn := by positivity
  obtain ⟨ε, hε, hall⟩ := peak_abs hq0 hq1 hC' hc
  refine ⟨ε, hε, fun M hM0 => ?_⟩
  obtain ⟨a, η, ha, hb', hmain⟩ := hall M
  refine ⟨a, η, ha, hb', ?_⟩
  intro H _ _ _ C V Y D R R₀ P Q h hb pC qC pc qc pc₀ hP hg hfix hYQ hM x hx
  have : CompleteSpace C := h.cl.completeSpace_coe
  set T : H →L[ℂ] H := P * C.starProjection with hT
  set U : H →L[ℂ] H := Q * C.starProjection with hU
  have Te : ∀ c ∈ C, T c = P c := fun c hc => by rw [hT, ContinuousLinearMap.mul_apply, proj_self hc]
  have Ue : ∀ c ∈ C, U c = Q c := fun c hc => by rw [hU, ContinuousLinearMap.mul_apply, proj_self hc]
  have hTa : ∀ z ∈ C, (T ^ a * (T - ε • U)) z = (P ^ a) ((P - ε • Q) z) := fun z hz => by
    have e1 : (T - ε • U) z = (P - ε • Q) z := by
      show T z - ε • U z = P z - ε • Q z
      rw [Te z hz, Ue z hz]
    have e2 : (P - ε • Q) z ∈ C := by
      have : (P - ε • Q) z = P z - (ε : ℂ) • Q z := by
        show P z - ε • Q z = _
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
      rw [this]; exact C.sub_mem (pC _ hz) (C.smul_mem _ (qC _ hz))
    rw [ContinuousLinearMap.mul_apply, e1]
    exact (mul_starProjection_pow_apply_of_mem pC a e2).1
  have hcom := proj_comm h.sa h.inv
  have main := hmain H R T U h.sa h.sp (commute_mul_starProjection h.sa h.inv pc) (commute_mul_starProjection h.sa h.inv qc)
    (fun y => by
      rw [hT, ContinuousLinearMap.mul_apply]
      exact (hP _ (proj_mem y)).trans (proj_le y))
    (fun y => by
      rw [hT, ContinuousLinearMap.mul_apply]
      refine (bP h h0.le h1 hCn hb pC pc₀ hP hg (proj_mem y)).trans ?_
      have e1 : ‖C.starProjection y‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (proj_le y) 2
      have e2 := re_proj h.sa (fun t ht => (h.sp t ht).1) h.inv (C := C) y
      exact add_le_add (mul_le_mul_of_nonneg_left e1 hq0) (mul_le_mul_of_nonneg_left e2 hC'))
    (by
      ext y
      have e0 := congrArg (fun T' : H →L[ℂ] H => T' y) hcom.eq
      simp only [ContinuousLinearMap.mul_apply] at e0
      have e1 := h.apply_resolvent_eq_sub hYQ (proj_mem (C := C) y)
      simp only [hT, hU, ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub]
      rw [e0, e1, map_sub])
    (fun y => by
      have e1 : (T - ε • U) y = (P - ε • Q) (C.starProjection y) := rfl
      rw [e1]
      exact (hM _ (proj_mem y)).trans (mul_le_mul_of_nonneg_left (proj_le y) hM0)) x
  refine ⟨?_, fun g hg' hs => ?_, fun e => ?_⟩
  · rw [← hTa x hx]; exact main.1
  · rw [← hTa _ (cfc_mem h.sa h.inv g hx)]; exact main.2 g hg' hs
  · have hPx : P x = x := hfix x hx (h.fix₀ hx e)
    have hQx : Q x = 0 := by
      have := h.apply_resolvent_eq_sub hYQ hx
      rw [e, sub_self, map_zero] at this; exact this
    have e3 : (P - ε • Q) x = x := by
      show P x - ε • Q x = x
      rw [hPx, hQx, smul_zero, sub_zero]
    have pw : ∀ n : ℕ, (P ^ n) x = x := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ContinuousLinearMap.mul_apply, hPx, ih]
    rw [e3, pw]
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.CompactAveragingDensity
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem dense_in (C D : Submodule ℂ H) (hC : IsClosed (C : Set H)) (hD : D ≤ C)
    (hdn : ∀ v ∈ C, (∀ d ∈ D, ⟪v, d⟫_ℂ = 0) → v = 0) {b : H} (hb : b ∈ C) : b ∈ closure (D : Set H) := by
  set M := D.topologicalClosure with hM
  have hcl : IsClosed (M : Set H) := D.isClosed_topologicalClosure
  have : CompleteSpace M := hcl.completeSpace_coe
  have hMC : M ≤ C := Submodule.topologicalClosure_minimal D hD hC
  set u := b - M.starProjection b with hu
  have h1 : u ∈ Mᗮ := M.sub_starProjection_mem_orthogonal b
  have h2 : u ∈ C := C.sub_mem hb (hMC (M.starProjection_apply_mem b))
  have h3 : u = 0 := hdn u h2 fun d hd => by
    have := (M.mem_orthogonal u).1 h1 d (D.le_topologicalClosure hd)
    rw [← inner_conj_symm, this, map_zero]
  have h4 : b = M.starProjection b := sub_eq_zero.1 h3
  rw [h4]
  exact M.starProjection_apply_mem b
theorem near_abs (C D : Submodule ℂ H) (hC : IsClosed (C : Set H)) (hD : D ≤ C)
    (hdn : ∀ v ∈ C, (∀ d ∈ D, ⟪v, d⟫_ℂ = 0) → v = 0) {R A : H →L[ℂ] H} (hR : IsSelfAdjoint R)
    (hp : ∀ c, (∀ c' ∈ C, ⟪c', c⟫_ℂ = 0) → R c = 0) {ε r₀ : ℝ} (he : 0 ≤ ε) (hr : 0 < r₀)
    (hb : ∀ d ∈ D, ‖R d - A (R d)‖ ≤ ε * ‖d‖) {g : ℝ → ℝ} (hg : Continuous g) (hs : ∀ t, g t ≠ 0 → r₀ ≤ t) {x : H}
    (hx : x = cfc g R x) : ‖x - A x‖ ≤ ε / r₀ * ‖x‖ := by
  have s1 : ∀ b ∈ C, ‖R b - A (R b)‖ ≤ ε * ‖b‖ := fun b hbC => by
    have hcl : IsClosed {b : H | ‖R b - A (R b)‖ ≤ ε * ‖b‖} := isClosed_le (by fun_prop) (by fun_prop)
    exact closure_minimal (fun d hd => hb d hd) hcl (dense_in C D hC hD hdn hbC)
  have : CompleteSpace C := hC.completeSpace_coe
  have s2 : ∀ b, ‖R b - A (R b)‖ ≤ ε * ‖b‖ := fun b => by
    set b₁ := C.starProjection b with hb₁
    have h1 : b - b₁ ∈ Cᗮ := C.sub_starProjection_mem_orthogonal b
    have h2 : R (b - b₁) = 0 := hp _ fun c' hc' => (C.mem_orthogonal _).1 h1 c' hc'
    have h3 : R b = R b₁ := by rw [map_sub] at h2; exact sub_eq_zero.1 h2
    have h4 : ‖b₁‖ ≤ ‖b‖ := C.norm_starProjection_apply_le b
    rw [h3]
    exact (s1 b₁ (C.starProjection_apply_mem b)).trans (mul_le_mul_of_nonneg_left h4 he)
  set h : ℝ → ℝ := fun t => (max t r₀)⁻¹ with hh
  have hhc : Continuous h := Continuous.inv₀ (by fun_prop) fun t => (lt_of_lt_of_le hr (le_max_right _ _)).ne'
  set b := cfc h R x with hbd
  have e1 : R b = x := by
    have i1 : Continuous fun t : ℝ => t := continuous_id
    have e2 : cfc (fun t => t * (h t * g t)) R = cfc g R := cfc_congr fun t _ => by
      by_cases e : g t = 0
      · simp [e]
      · have := hs t e
        have t0 : t ≠ 0 := (lt_of_lt_of_le hr this).ne'
        simp only [hh, max_eq_left this]
        field_simp
    have e3 : cfc (fun t => t * (h t * g t)) R = R * (cfc h R * cfc g R) := by
      rw [TwistedTraceFormula.SelfAdjointFunctionalCalculus.F_mul hR i1 (v := fun t => h t * g t) (hhc.mul hg), TwistedTraceFormula.SelfAdjointFunctionalCalculus.F_mul hR hhc hg, cfc_id' ℝ R]
    have e4 : R b = (R * (cfc h R * cfc g R)) x := by
      show R (cfc h R x) = R (cfc h R (cfc g R x))
      rw [← hx]
    rw [e4, ← e3, e2, ← hx]
  have nb : ‖b‖ ≤ r₀⁻¹ * ‖x‖ := by
    have := TwistedTraceFormula.SelfAdjointFunctionalCalculus.cmp hR (k := r₀⁻¹) (inv_nonneg.2 hr.le) hhc (continuous_const (y := (1 : ℝ))) (fun t _ => by
      rw [abs_one, mul_one, abs_of_pos (inv_pos.2 (lt_of_lt_of_le hr (le_max_right t r₀)))]
      exact inv_anti₀ hr (le_max_right _ _)) x
    rwa [cfc_const_one ℝ R, ContinuousLinearMap.one_apply] at this
  have := s2 b
  rw [e1] at this
  refine this.trans ((mul_le_mul_of_nonneg_left nb he).trans_eq ?_)
  rw [div_eq_mul_inv, mul_assoc]
end TwistedTraceFormula.CompactAveragingDensity
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SelfAdjointFormLimit
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem lim_le {x y K : ℝ} (hK : 0 ≤ K) (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → x ≤ y + K * ε) : x ≤ y := by
  refine le_of_forall_pos_le_add fun e he => ?_
  have hp : 0 < e / (K + 1) := by positivity
  have h1 := h (min 1 (e / (K + 1))) (lt_min one_pos hp) (min_le_left _ _)
  have h2 : K * min 1 (e / (K + 1)) ≤ K * (e / (K + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK
  have h3 : K * (e / (K + 1)) ≤ e := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith
theorem dense_le [CompleteSpace H] (C D : Submodule ℂ H) (hC : IsClosed (C : Set H)) (hD : D ≤ C)
    (hdn : ∀ v ∈ C, (∀ d ∈ D, ⟪v, d⟫_ℂ = 0) → v = 0) {F G : H → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ d ∈ D, F d ≤ G d) {b : H} (hb : b ∈ C) : F b ≤ G b :=
  closure_minimal (fun d hd => h d hd) (isClosed_le hF hG) (TwistedTraceFormula.CompactAveragingDensity.dense_in C D hC hD hdn hb)
variable {C : Submodule ℂ H} {R A Z : H →L[ℂ] H} {a b z κ : ℂ}
theorem a_le (hR : ‖R‖ ≤ 1) (hp : ∀ ε : ℝ, 0 < ε → ∃ c ∈ C, ‖c‖ = 1 ∧ ‖R c - a • c‖ < ε) : ‖a‖ ≤ 1 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨c, -, h1, h2⟩ := hp e he
  have e1 : ‖a • c‖ = ‖a‖ := by rw [norm_smul, h1, mul_one]
  have e2 : ‖R c‖ ≤ 1 := (R.le_opNorm c).trans (by rw [h1, mul_one]; exact hR)
  have e3 : ‖a • c‖ ≤ ‖R c‖ + ‖R c - a • c‖ := by
    have := norm_sub_le (R c) (R c - a • c)
    simpa using this
  linarith
theorem b_half (hN : ∀ x ∈ C, ‖R x - A (R x)‖ ≤ 1 / 4 * ‖x‖) (h1 : ‖a‖ ≤ 1) (h3 : 3 / 4 ≤ ‖a‖)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ c ∈ C, ‖c‖ = 1 ∧ ‖R c - a • c‖ < ε ∧ ‖A c - b • c‖ < ε) : 1 / 2 ≤ ‖b‖ := by
  have key : ‖a * (1 - b)‖ ≤ 1 / 4 := by
    refine lim_le (K := 2 + ‖A‖) (by positivity) fun e he _ => ?_
    obtain ⟨c, hc, n1, e1, e2⟩ := hp e he
    set u := R c - a • c with hu
    set v := A c - b • c with hv
    have i : (a * (1 - b)) • c = (R c - A (R c)) - u + A u + a • v := by
      have r : R c = a • c + u := by rw [hu]; abel
      have s : A c = b • c + v := by rw [hv]; abel
      have t : A (R c) = a • (b • c + v) + A u := by rw [r, map_add, map_smul, s]
      rw [t, r]
      module
    have n : ‖(a * (1 - b)) • c‖ = ‖a * (1 - b)‖ := by rw [norm_smul, n1, mul_one]
    rw [← n, i]
    have b1 := hN c hc
    rw [n1, mul_one] at b1
    have b2 : ‖A u‖ ≤ ‖A‖ * e := (A.le_opNorm u).trans (mul_le_mul_of_nonneg_left e1.le (norm_nonneg _))
    have b3 : ‖a • v‖ ≤ e := by
      rw [norm_smul]
      have := norm_nonneg v
      nlinarith
    have b4 := norm_add₃_le (a := R c - A (R c) - u) (b := A u) (c := a • v)
    have b5 := norm_sub_le (R c - A (R c)) u
    nlinarith
  have k2 : ‖1 - b‖ ≤ 1 / 3 := by
    rw [norm_mul] at key
    have := norm_nonneg (1 - b)
    nlinarith
  have k3 : ‖(1 : ℂ)‖ ≤ ‖1 - b‖ + ‖b‖ := by
    have := norm_add_le (1 - b) b
    simpa using this
  rw [norm_one] at k3
  linarith
theorem real_ineq {α s t X K e : ℝ} (α0 : 0 ≤ α) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (X0 : 0 ≤ X) (K0 : 0 ≤ K) (he : 0 < e) (he1 : e ≤ 1)
    (h1 : α ≤ 1) (s2 : s ≤ 2) (b1 : α * t ≤ X + K * e) (d3 : X ^ 2 ≤ (s + e) * (α + e)) :
    (α * t) ^ 2 ≤ s * α + (4 + 6 * K + K ^ 2) * e := by
  have d4 : (s + e) * (α + e) ≤ s * α + 4 * e := by nlinarith
  have d5 : X ≤ 3 := by
    have : X ^ 2 ≤ 3 ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ X0 (by norm_num) two_ne_zero).1 this
  have d6 : (α * t) ^ 2 ≤ (X + K * e) ^ 2 := pow_le_pow_left₀ (by positivity) b1 2
  have d7 : X * (K * e) ≤ 3 * (K * e) := mul_le_mul_of_nonneg_right d5 (by positivity)
  have d8 : (K * e) ^ 2 ≤ K ^ 2 * e := by
    have : e ^ 2 ≤ e := by nlinarith
    have := mul_le_mul_of_nonneg_left this (sq_nonneg K)
    nlinarith
  nlinarith
theorem z_id {W : H →L[ℂ] H} (hW : W = Z - κ • A) {c u v y : H} (hu : u = R c - a • c) (hv : v = A c - b • c) (hy : y = Z c - z • c) :
    (a * (z - κ * b)) • c = W (R c) - W u - a • y + (a * κ) • v := by
  have r : R c = a • c + u := by rw [hu]; abel
  have s' : A c = b • c + v := by rw [hv]; abel
  have t' : Z c = z • c + y := by rw [hy]; abel
  have w' : W c = (z - κ * b) • c + y - κ • v := by
    rw [hW]
    show Z c - κ • A c = _
    rw [s', t']
    module
  have w2 : W (R c) = a • ((z - κ * b) • c + y - κ • v) + W u := by rw [r, map_add, map_smul, w']
  rw [w2]
  module
theorem z_b1 {W : H →L[ℂ] H} {c u v y : H} {e : ℝ} (he : 0 < e) (n1 : ‖c‖ = 1) (h1 : ‖a‖ ≤ 1)
    (i : (a * (z - κ * b)) • c = W (R c) - W u - a • y + (a * κ) • v)
    (e1 : ‖u‖ < e) (e2 : ‖v‖ < e) (e3 : ‖y‖ < e) :
    ‖a‖ * ‖z - κ * b‖ ≤ ‖W (R c)‖ + (‖W‖ + 1 + ‖κ‖) * e := by
  have n : ‖(a * (z - κ * b)) • c‖ = ‖a‖ * ‖z - κ * b‖ := by rw [norm_smul, n1, mul_one, norm_mul]
  rw [← n, i]
  have c1 : ‖W u‖ ≤ ‖W‖ * e := (W.le_opNorm u).trans (mul_le_mul_of_nonneg_left e1.le (norm_nonneg _))
  have c2 : ‖a • y‖ ≤ 1 * e := by
    rw [norm_smul]
    exact mul_le_mul h1 e3.le (norm_nonneg _) zero_le_one
  have c3 : ‖(a * κ) • v‖ ≤ ‖κ‖ * e := by
    rw [norm_smul, norm_mul]
    have : ‖a‖ * ‖κ‖ ≤ 1 * ‖κ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [one_mul] at this
    exact mul_le_mul this e2.le (norm_nonneg _) (norm_nonneg _)
  have c4 := norm_add_le (W (R c) - W u - a • y) ((a * κ) • v)
  have c5 := norm_sub_le (W (R c) - W u) (a • y)
  have c6 := norm_sub_le (W (R c)) (W u)
  have : (‖W‖ + 1 + ‖κ‖) * e = ‖W‖ * e + 1 * e + ‖κ‖ * e := by ring
  linarith
theorem z_d3 {c u : H} {e : ℝ} (hC : ∀ x ∈ C, R x ∈ C) (hA : ∀ x ∈ C, ‖A x‖ ≤ ‖x‖) (hc : c ∈ C) (n1 : ‖c‖ = 1)
    (hu : u = R c - a • c) (e1 : ‖u‖ < e) {X : ℝ} (hX : X ≤ RCLike.re ⟪A (c - R c), A (R c)⟫_ℂ) :
    X ≤ (‖1 - a‖ + e) * (‖a‖ + e) := by
  have r : R c = a • c + u := by rw [hu]; abel
  have d1 : ‖R c‖ ≤ ‖a‖ + e := by
    rw [r]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, n1, mul_one]
    linarith
  have d2 : ‖c - R c‖ ≤ ‖1 - a‖ + e := by
    have : c - R c = (1 - a) • c - u := by rw [r]; module
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, n1, mul_one]
    linarith
  refine hX.trans ((RCLike.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_))
  have he : 0 ≤ ‖a‖ + e := (norm_nonneg (R c)).trans d1
  exact mul_le_mul ((hA _ (C.sub_mem hc (hC c hc))).trans d2) ((hA _ (hC c hc)).trans d1) (norm_nonneg _) ((norm_nonneg _).trans d2)
theorem z_bd (hC : ∀ x ∈ C, R x ∈ C) (hA : ∀ x ∈ C, ‖A x‖ ≤ ‖x‖) (h1 : ‖a‖ ≤ 1)
    (hB : ∀ x ∈ C, ‖(Z - κ • A) (R x)‖ ^ 2 ≤ RCLike.re ⟪A (x - R x), A (R x)⟫_ℂ)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ c ∈ C, ‖c‖ = 1 ∧ ‖R c - a • c‖ < ε ∧ ‖A c - b • c‖ < ε ∧ ‖Z c - z • c‖ < ε) :
    (‖a‖ * ‖z - κ * b‖) ^ 2 ≤ ‖1 - a‖ * ‖a‖ := by
  have s2 : ‖1 - a‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) a
    rw [norm_one] at this
    linarith
  have K0 : 0 ≤ ‖Z - κ • A‖ + 1 + ‖κ‖ := by positivity
  refine lim_le (K := 4 + 6 * (‖Z - κ • A‖ + 1 + ‖κ‖) + (‖Z - κ • A‖ + 1 + ‖κ‖) ^ 2) (by positivity) fun e he he1 => ?_
  obtain ⟨c, hc, n1, e1, e2, e3⟩ := hp e he
  have i := z_id (W := Z - κ • A) rfl (c := c) (a := a) (b := b) (z := z) (R := R) rfl rfl rfl
  exact real_ineq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) K0 he he1 h1 s2
    (z_b1 he n1 h1 i e1 e2 e3) (z_d3 hC hA hc n1 rfl e1 (hB c hc))
theorem t_le {η ρ : ℝ} (hη : 0 < η) (hρ : ρ ≤ η ^ 4 / 8) (h1 : ‖a‖ ≤ 1) (h3 : 3 / 4 ≤ ‖a‖) (hre : 1 - ρ ≤ a.re) {t : ℝ} (t0 : 0 ≤ t)
    (h : (‖a‖ * t) ^ 2 ≤ ‖1 - a‖ * ‖a‖) : t ≤ η := by
  have s2 : ‖1 - a‖ ^ 2 ≤ 2 * ρ := by
    have e1 : ‖a‖ ^ 2 = a.re * a.re + a.im * a.im := by rw [Complex.sq_norm, Complex.normSq_apply]
    have e2 : ‖1 - a‖ ^ 2 = (1 - a.re) * (1 - a.re) + a.im * a.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp
    have : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
    nlinarith
  have s0 := norm_nonneg (1 - a)
  have k : 3 / 4 * t ^ 2 ≤ ‖1 - a‖ := by
    have p : 0 < ‖a‖ := by linarith
    have : ‖a‖ * (‖a‖ * t ^ 2) ≤ ‖a‖ * ‖1 - a‖ := by nlinarith
    have := le_of_mul_le_mul_left this p
    have : 3 / 4 * t ^ 2 ≤ ‖a‖ * t ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  have k2 : (3 / 4 * t ^ 2) ^ 2 ≤ ‖1 - a‖ ^ 2 := pow_le_pow_left₀ (by positivity) k 2
  have k3 : t ^ 4 ≤ η ^ 4 := by nlinarith [pow_pos hη 4]
  exact (pow_le_pow_iff_left₀ t0 hη.le (by norm_num)).1 k3
end UnitaryTraceFormula.SelfAdjointFormLimit
end
end
