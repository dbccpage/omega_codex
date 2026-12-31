import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetInduction.Induction


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables Topology
namespace G
theorem ev₁ (c : ℝ) (k : ℕ) : ∀ᶠ t : ℝ in atTop, c * Real.log t ^ k ≤ t := by
  filter_upwards [((Real.isLittleO_pow_log_id_atTop (n := k)).const_mul_left c).eventuallyLE, eventually_ge_atTop 0] with t h t0
  exact (le_abs_self _).trans (h.trans_eq (abs_of_nonneg t0))
theorem ev₂ (c : ℝ) (k : ℕ) {δ : ℝ} (h : 0 < δ) : ∀ᶠ t : ℝ in atTop, c * t ^ k ≤ Real.exp (δ * t) :=
  ((isLittleO_pow_exp_pos_mul_atTop k h).const_mul_left c).eventuallyLE.mono fun _ h => (le_abs_self _).trans (h.trans_eq (abs_of_pos (Real.exp_pos _)))
theorem ceil_le {x : ℝ} (h : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans h)]
theorem two (n : ℕ) (y : ℝ) (h : y ≤ n / 2) : Real.exp y ≤ 2 ^ n := by
  rw [← Real.exp_log two_pos, ← Real.exp_nat_mul, Real.exp_le_exp]; nlinarith [n.cast_nonneg (α := ℝ), Real.log_two_gt_d9]
theorem nine {K : ℕ} (K0 : (0 : ℝ) < K) : (1 + 2 / (K : ℝ)) ^ K ≤ 9 := (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans (by
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ K0.ne', ← one_add_one_eq_two, Real.exp_add]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1])
theorem sqrt_inv_pow_error_bounds {Q x : ℝ} (x0 : 0 ≤ x) (h : 12288 + 100 * x ≤ Q) :
    16 * (2 * √(3 * Q⁻¹ ^ 8) + 3 * Q⁻¹ ^ 8 * x) ≤ Q⁻¹ ^ 2 ∧ 16 * (2 * √(3 * Q⁻¹) + 3 * Q⁻¹ * x) ≤ 1 ^ 2 := by
  have a : (12288 + 100 * x) * Q⁻¹ ≤ 1 := mul_inv_le_one_of_le₀ h (by linarith)
  have i0 : 0 ≤ Q⁻¹ := inv_nonneg.2 (by linarith)
  generalize Q⁻¹ = i at *
  have p := mul_nonneg x0 i0
  have i1 : i ≤ 1 := by linarith
  have b : √(3 * i ^ 8) ≤ 2 * i ^ 3 := Real.sqrt_le_iff.2 ⟨by positivity, by
    have := pow_le_pow_of_le_one i0 i1 (show 6 ≤ 8 by norm_num); have := pow_nonneg i0 6; linarith⟩
  have c : √(3 * i) ≤ 1 / 64 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  have d := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one i0 i1 (show 3 ≤ 8 by norm_num)) x0
  have e := mul_le_mul_of_nonneg_right a (sq_nonneg i)
  have := pow_nonneg i0 3
  have := mul_nonneg this x0
  exact ⟨by linarith, by linarith⟩
end G
set_option maxHeartbeats 1000000 in
open G in
theorem jetInduction_of_shortJetLift (Tl : BasicLawsStatement) (hK : OneLevelLawsStatement) (Z : JetSumStatement) (hC : JetWindowStatement) (hS : ShortJetLiftStatement) : HZeroStatement := fun {A} dg w 𝒮 => by
  obtain ⟨C, k⟩ := hK dg
  obtain ⟨Cv, cv⟩ := hC w 0
  obtain ⟨Cs, sh⟩ := hS dg w 𝒮
  refine ⟨(Cs + 2) * 3 + 2 * Cv, fun c ε ε0 => ?_⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = c + 4 * w + 5 + 4 * (2 * w + 22 + 2) ^ 2 + Cs := ⟨_, rfl⟩
  have tl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ε2 := half_pos ε0
  filter_upwards [sh c' (ε / 2) ε2, eventually_ge_atTop 7, tl.eventually (ev₁ 400 (c' + 1)), tl.eventually (ev₂ (8 * 2 ^ Cv) (Cv + 4) ε2),
    tl.eventually (ev₂ (12288 + 200 * w) 1 one_pos), tl.eventually (ev₁ (16 * ((Cs + 2) * 3 * (C + 1)) * (2 * C + 3 + w) / ε) (c' + 3)),
    tl.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (81 + 8 * w + 2 * w ^ 2 + C + Cv * 2 ^ (w + 1)))]
    with Q sh Q7 e₁ e₂ e₃ e₄ e₅ t a T β j 𝒬 ht a₁ a₂ aT hj hβ hQ hT
  specialize sh t a T
  simp only [Function.comp, ← ht] at e₁ e₂ e₃ e₄ e₅
  have Q0 : (7 : ℝ) ≤ Q := by exact_mod_cast Q7
  have rp : ∀ δ, (Q : ℝ) ^ δ = Real.exp (δ * t) := fun δ => by rw [Real.rpow_def_of_pos (by linarith), ht, mul_comm]
  rw [← rp] at e₂ e₃
  rw [Real.rpow_one, pow_one] at e₃
  have t0 : 0 < t := ht ▸ Real.log_pos (by linarith)
  have eL := Real.exp_log t0
  generalize Real.log t = L at *
  have w0 : (0 : ℝ) ≤ w := w.cast_nonneg
  have C0 : (0 : ℝ) ≤ C := C.cast_nonneg
  have V0 : (Cv : ℝ) ≤ Cv * 2 ^ (w + 1) := le_mul_of_one_le_right Cv.cast_nonneg (one_le_pow₀ one_le_two)
  have V1 : (0 : ℝ) ≤ Cv := Cv.cast_nonneg
  have w2 := sq_nonneg (w : ℝ)
  have L1 : 1 ≤ L := by linarith
  have Lp : ∀ {i i' : ℕ}, i ≤ i' → L ^ i ≤ L ^ i' := pow_le_pow_right₀ L1
  have Lt : 400 * L ≤ t := by linarith [le_self_pow₀ (n := c' + 1) L1 (by omega)]
  have t1 : 1 ≤ t := by linarith
  have tp : ∀ {i i' : ℕ}, i ≤ i' → t ^ i ≤ t ^ i' := pow_le_pow_right₀ t1
  have tt : ∀ {i : ℕ}, i ≠ 0 → t ≤ t ^ i := le_self_pow₀ t1
  have T1 : 1 ≤ T := (one_le_pow₀ t1).trans (a₁.trans aT)
  have Qβ : Q ≤ β := (Nat.le_self_pow (by omega) Q).trans hβ
  have tΛ : t ≤ Real.log β := ht ▸ Real.log_le_log (by linarith) (Nat.cast_le.2 Qβ)
  have eβ := Real.exp_log (show (0 : ℝ) < β from Nat.cast_pos.2 (by omega))
  generalize hΛ : Real.log β = Λ at *
  have Λ1 := t1.trans tΛ
  have x1 : 1 ≤ (Q : ℝ) ^ (ε / 2) := Real.one_le_rpow (by linarith) ε2.le
  have r₁ : (Q : ℝ) ^ ε = Q ^ (ε / 2) * Q ^ (ε / 2) := by rw [← Real.rpow_add (by linarith), add_halves]
  have r₂ : (Q : ℝ) ^ ε ≤ Q ^ (2 * ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [show 2 * (ε / 2) = ε by ring] at sh
  replace hT := (mul_le_mul_of_nonneg_left r₂ (by positivity)).trans hT
  have eS : (t ^ ((Cs + 2) * 3 * (C + 1))) ^ ((C * ⌈L ^ (c' + 1)⌉₊ + (C + 3 + w)) * ⌈3 * L⌉₊) ≤ (Q : ℝ) ^ (ε / 2) := by
    have := ceil_le (one_le_pow₀ (n := c' + 1) L1)
    have := one_le_pow₀ (n := c' + 1) L1
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * L by linarith)
    rw [rp, ← pow_mul, ← eL, ← Real.exp_nat_mul, eL, Real.exp_le_exp]
    rw [div_mul_eq_mul_div, div_le_iff₀ ε0] at e₄
    push_cast
    calc _ ≤ (Cs + 2) * 3 * (C + 1) * ((C * (2 * L ^ (c' + 1)) + (C + 3 + w) * (2 * L ^ (c' + 1))) * (4 * L)) * L := by
          gcongr; exacts [le_mul_of_one_le_right (by linarith) (by linarith), by linarith]
      _ = 16 * ((Cs + 2) * 3 * (C + 1)) * (2 * C + 3 + w) * L ^ (c' + 3) / 2 := by ring
      _ ≤ _ := by linarith
  rw [r₁] at hT sh ⊢
  generalize (Q : ℝ) ^ (ε / 2) = x at *
  have H₁ : T * x ≤ T * Λ * x := by gcongr; exact le_mul_of_one_le_right (by linarith) Λ1
  have H₂ : T * Λ ≤ T * Λ * x := le_mul_of_one_le_right (by positivity) x1
  have H₃ : T * Λ * x ≤ T * Λ * (x * x) := by gcongr; exact le_mul_of_one_le_right (by linarith) x1
  have H₄ : 2 * T ≤ T * Λ := by rw [mul_comm]; gcongr; linarith
  have sq' : ∀ {y}, y ≤ t → y * t ≤ t ^ 2 := fun h => sq t ▸ mul_le_mul_of_nonneg_right h t0.le
  have hT₁ := hT.trans (Nat.cast_le.2 (min_le_left _ _))
  have hT₂ := hT.trans (Nat.cast_le.2 (min_le_right _ _))
  have : Nonempty 𝒬 := Finset.card_pos.1 (Nat.cast_pos.1 (show (0 : ℝ) < _ by linarith)) |>.to_subtype
  have h7 : ∀ q : 𝒬, 7 ≤ q.1.1 := fun q => Q7.trans (hQ q q.2).1
  have lq : ∀ q : 𝒬, Real.log q.1.1 ≤ 2 * t := fun q => (Real.log_le_log (Nat.cast_pos.2 q.1.2.pos) (Nat.cast_le.2 (hQ q q.2).2)).trans_eq (by simp [ht])
  have σ2 : √(t / L ^ c') ^ 2 = t / L ^ c' := Real.sq_sqrt (by positivity)
  have σ1 : 18 ≤ √(t / L ^ c') := Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith [Lp (Nat.le_add_right c' 1), pow_nonneg (zero_le_one.trans L1) c'])
  have N₁ := ceil_le (one_le_pow₀ (n := c' + 1) L1)
  have N₂ := one_le_pow₀ (n := c' + 1) L1
  have K₁ := Nat.ceil_lt_add_one (show 0 ≤ 3 * L by linarith)
  have K₂ := Nat.le_ceil (3 * L)
  have tS := tt (i := (Cs + 2) * 3 * (C + 1)) (by positivity)
  have wt := mul_nonneg w0 t0.le
  have hh := sqrt_inv_pow_error_bounds (Q := Q) (x := w * (2 * t)) (by positivity) (by linarith)
  simp only [← mul_assoc _ (w : ℝ)] at hh
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ) = t ^ (Cs + 2) := ⟨.mk _ (by positivity), rfl⟩
  have nu : StageInvariantBounds C w Q ⌈L ^ (c' + 1)⌉₊ r (2 * t) (t ^ ((Cs + 2) * 3 * (C + 1))) ⌈3 * L⌉₊ √(t / L ^ c') :=
    ⟨by omega, Nat.ceil_pos.2 (by positivity), by exact_mod_cast (show (⌈L ^ (c' + 1)⌉₊ : ℝ) + 1 ≤ Q by linarith),
      show (3 : ℝ) ≤ r by linarith [tt (i := Cs + 2) (by omega)], by
        rw [hr, ← pow_mul t, ← pow_mul t]
        exact ⟨tp (Nat.mul_le_mul_left _ C.le_succ), tp (Nat.le_mul_of_pos_right _ C.succ_pos), by linarith, by linarith, by linarith,
          by linarith [tt (i := (Cs + 2) * 3) (by omega)]⟩, by linarith, le_trans (by linarith only [sq' (show 8 * (w : ℝ) ≤ t by linarith)]) (hr ▸ tp (Nat.le_add_left 2 Cs)), ⟨by positivity, by
        calc _ ≤ L / 2 * (2 * t) / L ^ (c' + 1) := by gcongr; exacts [by linarith, Nat.le_ceil _]
          _ = _ := by rw [σ2]; field_simp; ring⟩, hh.1, hh.2⟩
  have ν1 : 1 ≤ T * (2 * t) ^ Cv := one_le_mul_of_one_le_of_one_le T1 (one_le_pow₀ (by linarith))
  have vH : 2 * (Λ * (⌈T * (2 * t) ^ Cv⌉₊ * ⌈(t ^ 2) ^ 2⌉₊)) ≤ T * Λ * x :=
    calc _ ≤ 2 * (Λ * (2 * (T * (2 * t) ^ Cv) * (2 * (t ^ 2) ^ 2))) := by gcongr; exacts [ceil_le ν1, ceil_le (one_le_pow₀ (one_le_pow₀ t1))]
      _ = T * Λ * (8 * 2 ^ Cv * t ^ (Cv + 4)) := by ring
      _ ≤ _ := by gcongr
  have eH : ∀ {s}, s ≤ x → s * (T * Λ * x) ≤ T * Λ * (x * x) := fun h => (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)
  obtain ⟨p, pp, p₁, p₂⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈T * t ^ Cs⌉₊ (Nat.ceil_pos.2 (by positivity)).ne'
  refine to_has (h7 := h7) Z k (by omega) ((ind Tl Z k nu (fun q => ⟨(hQ q q.2).1, (hQ q q.2).2, lq q⟩) (by linarith) σ1 (by linarith) ?_ (Nat.ceil_pos.2 (by linarith))
    (Nat.ceil_pos.2 (by positivity)) vH (by linarith) ((eH eS).trans hT₂) (sq_nonneg t) (Nat.le_ceil _) (fun q d j G hj l u m m' θ η b tw => ?_) (fun j hj β b b' => ?_)
    _ le_rfl j hj β hβ ?_ hΛ.le).mono k (eH eS) (by rw [hr, ← pow_mul]; exact tp (by omega)) le_rfl) ?_
  · rw [← ht, sq]; exact (mul_le_mul ((tt (by omega)).trans (a₁.trans aT)) tΛ t0.le (by linarith)).trans H₂
  · have ca : (2 * t) ^ Cv ≤ a := le_trans (by rw [pow_mul]; gcongr; exact sq' (by linarith)) ((tp (Nat.le_add_left (2 * Cv) _)).trans a₁)
    refine (cv _ _ (𝒮 q (h7 q)).1 (2 * t) a T (𝒮 q (h7 q)).2 (by linarith) (lq q) ca Unit (MM d) d j _ 1 G (by simp; linarith) (isLowerSet_univariateExponents d)
      (fun m h _ => Nat.le_of_lt_succ (mem_monomialsUpTo_iff.1 h)) hj ?_ (l.trans_le (hQ q q.2).1) (by simpa) (ui u) (t ^ 2) (by positivity) m m' θ η b tw).trans (add_le_add_left ?_ _)
    · rw [mul_assoc, Nat.cast_mul]; gcongr; exacts [d.le_succ, Nat.le_ceil _]
    · rw [pow_zero, card_unit, Nat.cast_one, one_add_one_eq_two, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      calc _ ≤ Cv * 2 ^ w * (2 * t) := by gcongr; exacts [one_le_two, by omega]
        _ = Cv * 2 ^ (w + 1) * t := by ring
        _ ≤ _ := by linarith only [sq' (show (Cv : ℝ) * 2 ^ (w + 1) ≤ t by linarith)]
  · refine (of_has Z k (le_trans (by omega) ((Nat.le_self_pow (by omega) Q).trans b)) (by positivity) (sh β j 𝒬 ⟨p, pp⟩ ht ((tp (by omega)).trans a₁) (a₂.trans (tp (by omega)))
      aT hj b (b'.trans (Nat.pow_le_pow_right (by omega) (by omega))) hQ (le_trans (by gcongr; linarith) hT) ((Nat.le_ceil _).trans (Nat.cast_le.2 p₁.le)) ?_)).mono k H₁
      (by rw [hr, ← pow_mul]; exact tp (by omega)) le_rfl
    have := ceil_le (one_le_mul_of_one_le_of_one_le T1 (one_le_pow₀ (n := Cs) t1))
    have p₃ : (p : ℝ) ≤ 2 * ⌈T * t ^ Cs⌉₊ := by exact_mod_cast p₂
    calc (p : ℝ) ≤ T * (4 * t ^ Cs) := by linarith
      _ ≤ T * (t * t ^ Cs) := by gcongr; linarith
      _ ≤ _ := by rw [← pow_succ']; exact mul_le_mul_of_nonneg_left (tp (by omega)) (by linarith)
  · have k₁ := two ⌈3 * L⌉₊ (L + 1) (by linarith)
    rw [Real.exp_add, eL] at k₁
    have k₂ := two (2 ^ ⌈3 * L⌉₊) (1 * t) (by push_cast; linarith only [k₁, t0, mul_le_mul_of_nonneg_left Real.exp_one_gt_d9.le t0.le])
    rw [← rp, Real.rpow_one] at k₂
    have k₃ : (β : ℝ) ≤ Q ^ Q := by rw [← eβ, ← Real.rpow_natCast, rp, Real.exp_le_exp]; linarith [le_mul_of_one_le_left (by linarith : 0 ≤ Λ) T1, le_mul_of_one_le_right (Q.cast_nonneg (α := ℝ)) t1]
    refine le_trans (by exact_mod_cast k₃) (Nat.pow_le_pow_right (by omega) (le_trans (by exact_mod_cast k₂) ?_))
    rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
  · have g := nine nu.K0
    rw [mul_pow, σ2, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (9 * (L ^ 2) ^ (j + 1)) ^ 2 * t * L ^ c := by
          gcongr; exact (mul_le_mul (show _ ≤ L / 4 by linarith) (show _ ≤ 4 * L by linarith) (by positivity) (by positivity)).trans_eq (by ring)
      _ = t * (81 * L ^ (c + 4 * j + 4)) := by ring
      _ ≤ t * (L * L ^ (c + 4 * j + 4)) := by gcongr; linarith
      _ ≤ _ := by rw [← pow_succ']; exact mul_le_mul_of_nonneg_left (Lp (by omega)) t0.le

end JetModuleSystems.U
