import Gln.AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.Defs

open Polynomial
noncomputable section
namespace MumfordTateTateForms.KE

def squareRootApproximant {O : Type} [CommRing O] (q : PowerSeries O) (u : O) : ℕ → O[X]
  | 0 => 1
  | n + 1 => squareRootApproximant q u n +
      C (u * (PowerSeries.coeff (n + 1) q - (squareRootApproximant q u n ^ 2).coeff (n + 1))) * X ^ (n + 1)

theorem squareRootApproximant_succ_coeff {O : Type} [CommRing O] (q : PowerSeries O) (u : O) (n i : ℕ)
    (hi : i ≤ n) : (squareRootApproximant q u (n + 1)).coeff i = (squareRootApproximant q u n).coeff i := by
  simp only [squareRootApproximant, coeff_add, coeff_C_mul_X_pow, if_neg (show i ≠ n + 1 by omega), add_zero]

theorem squareRootApproximant_coeff_stable {O : Type} [CommRing O] (q : PowerSeries O) (u : O) :
    ∀ n i, i ≤ n → (squareRootApproximant q u n).coeff i = (squareRootApproximant q u i).coeff i := by
  intro n
  induction n with
  | zero => intro i hi; rw [Nat.le_zero.mp hi]
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · rw [squareRootApproximant_succ_coeff q u n i (by omega), ih i (by omega)]
    · rw [show i = n + 1 by omega]

theorem squareRootApproximant_sq_coeff {O : Type} [CommRing O] (q : PowerSeries O) (u : O) (hu : u * 2 = 1)
    (h : PowerSeries.constantCoeff q = 1) :
    ∀ n i, i ≤ n → ((squareRootApproximant q u n) ^ 2).coeff i = PowerSeries.coeff i q := by
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [Nat.le_zero.mp hi, PowerSeries.coeff_zero_eq_constantCoeff_apply, h]
    simp [squareRootApproximant]
  | succ n ih =>
    intro i hi
    have h0 : (squareRootApproximant q u n).coeff 0 = 1 := by
      rw [squareRootApproximant_coeff_stable q u n 0 (Nat.zero_le _)]; simp [squareRootApproximant]
    set P := squareRootApproximant q u n with hPdef
    set a := u * (PowerSeries.coeff (n + 1) q - (P ^ 2).coeff (n + 1)) with ha
    have hP : squareRootApproximant q u (n + 1) = P + C a * X ^ (n + 1) := rfl
    have hsq : (P + C a * X ^ (n + 1)) ^ 2 =
        P ^ 2 + X ^ (n + 1) * (C (2 * a) * P) + X ^ (n + 1) * (X ^ (n + 1) * C (a ^ 2)) := by
      simp only [map_mul, map_pow, map_ofNat]; ring
    rw [hP, hsq, coeff_add, coeff_add]
    rcases Nat.lt_or_ge i (n + 1) with hl | hl
    · rw [coeff_X_pow_mul', coeff_X_pow_mul', if_neg (by omega), if_neg (by omega), ih i (by omega)]
      simp
    · obtain rfl : i = n + 1 := by omega
      have h2 : (X ^ (n + 1) * (X ^ (n + 1) * C (a ^ 2)) : O[X]).coeff (n + 1) = 0 := by
        rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_X_pow_mul', if_neg (by omega)]
      have h1 : (X ^ (n + 1) * (C (2 * a) * P)).coeff (n + 1) = 2 * a * P.coeff 0 := by
        rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_C_mul]
      rw [h1, h2, h0, ha]
      linear_combination (PowerSeries.coeff (n + 1) q - (P ^ 2).coeff (n + 1)) * hu

theorem sqrt_series {O : Type} [CommRing O] (h2 : IsUnit (2 : O)) (q : PowerSeries O) (h : PowerSeries.constantCoeff q = 1) :
    ∃ W : PowerSeries O, PowerSeries.constantCoeff W = 1 ∧ W ^ 2 = q := by
  obtain ⟨v, hv⟩ := h2
  have hu : (↑v⁻¹ : O) * 2 = 1 := by rw [← hv]; exact v.inv_mul
  refine ⟨PowerSeries.mk fun n => (squareRootApproximant q (↑v⁻¹) n).coeff n, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp [squareRootApproximant]
  · ext n
    rw [pow_two, PowerSeries.coeff_mul, ← squareRootApproximant_sq_coeff q _ hu h n n le_rfl, pow_two,
      Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, squareRootApproximant_coeff_stable q _ n p.1 (by omega),
      squareRootApproximant_coeff_stable q _ n p.2 (by omega)]

theorem coeff_X_mul_derivative₇ {O : Type} [CommRing O] (f : O[X]) (i : ℕ) :
    (X * derivative f).coeff i = (i : O) * f.coeff i := by
  cases i with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem natDegree_X_mul_derivative_le₂ {O : Type} [CommRing O] (f : O[X]) :
    (X * derivative f).natDegree ≤ f.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [coeff_X_mul_derivative₇, coeff_eq_zero_of_natDegree_lt hi, mul_zero]

theorem reflect_X_mul_derivative {O : Type} [CommRing O] (f : O[X]) (N : ℕ) (hf : f.natDegree ≤ N) :
    reflect N (X * derivative f) = C (N : O) * reflect N f - X * derivative (reflect N f) := by
  ext i
  rw [coeff_sub, coeff_C_mul, coeff_X_mul_derivative₇, coeff_reflect, coeff_reflect, coeff_X_mul_derivative₇]
  rcases Nat.lt_or_ge N i with h | h
  · rw [revAt_eq_self_of_lt h, coeff_eq_zero_of_natDegree_lt (by omega)]; ring
  · rw [revAt_le h, Nat.cast_sub h]; ring

def powerSeriesEulerOperator₃ {O : Type} [CommRing O] (f : PowerSeries O) : PowerSeries O :=
  PowerSeries.X * PowerSeries.derivative (R := O) f

theorem powerSeriesEulerOperator_mul₃ {O : Type} [CommRing O] (f g : PowerSeries O) :
    powerSeriesEulerOperator₃ (f * g) = powerSeriesEulerOperator₃ f * g + f * powerSeriesEulerOperator₃ g := by
  unfold powerSeriesEulerOperator₃
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem coeff_powerSeriesEulerOperator {O : Type} [CommRing O] (f : PowerSeries O) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesEulerOperator₃ f) = (n : O) * PowerSeries.coeff n f := by
  unfold powerSeriesEulerOperator₃
  cases n with
  | zero => simp
  | succ k => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

theorem powerSeriesEulerOperator_coe {O : Type} [CommRing O] (f : O[X]) :
    powerSeriesEulerOperator₃ (Polynomial.coeToPowerSeries.ringHom f) =
      Polynomial.coeToPowerSeries.ringHom (X * derivative f) := by
  ext n
  rw [coeff_powerSeriesEulerOperator, coeToPowerSeries.ringHom_apply, coeToPowerSeries.ringHom_apply,
    Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_X_mul_derivative₇]

theorem red_inf {O : Type} [CommRing O] (h2 : IsUnit (2 : O)) {Q : O[X]} (hm : Q.Monic) (hd : Q.natDegree = 3)
    (m : ℕ) (c : O) (h : ∀ j ≤ m, (2 * j + 1 : O) ∣ c) (R : O[X]) (hR : R.natDegree ≤ m + 1) :
    ∃ (S : O[X]) (t₀ t₁ : O), S.natDegree ≤ m ∧ C c * R = C t₀ + C t₁ * X + 2 * derivative S * Q + S * derivative Q := by
  cases m with
  | zero =>
    refine ⟨0, c * R.coeff 0, c * R.coeff 1, by simp, ?_⟩
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (show R.natDegree ≤ 1 by simpa using hR)]
    simp only [derivative_zero, mul_zero, zero_mul, add_zero, map_mul]; ring
  | succ d =>
    let ι : O[X] →+* PowerSeries O := Polynomial.coeToPowerSeries.ringHom
    have hι : ∀ (p : O[X]) (n : ℕ), PowerSeries.coeff n (ι p) = p.coeff n := fun p n => by
      simp only [ι, coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
    have hq0 : PowerSeries.constantCoeff (ι (reflect 3 Q)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hι, coeff_reflect, revAt_le (by norm_num)]
      have := hm.coeff_natDegree
      rwa [hd] at this
    obtain ⟨W, hW0, hW⟩ := sqrt_series h2 _ hq0
    obtain ⟨V, hWV⟩ : ∃ V : PowerSeries O, W * V = 1 :=
      ⟨PowerSeries.invOfUnit W 1, PowerSeries.mul_invOfUnit W 1 (by rw [hW0]; simp)⟩
    have hdiv : ∀ k, ∃ e : O, k ≤ d → c = (2 * (k : O) + 3) * e := by
      intro k
      by_cases hk : k ≤ d
      · obtain ⟨e, he⟩ := h (k + 1) (by omega)
        exact ⟨e, fun _ => by rw [he]; push_cast; ring⟩
      · exact ⟨0, fun h' => absurd h' hk⟩
    choose e he using hdiv
    obtain ⟨r, hr⟩ : ∃ r, r = ι (reflect (d + 2) R) := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : PowerSeries O, F = PowerSeries.mk fun i => e (d - i) * PowerSeries.coeff i (r * V) :=
      ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : O[X], s = PowerSeries.trunc (d + 1) (F * V) := ⟨_, rfl⟩
    have hsd : s.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [hs, PowerSeries.coeff_trunc, if_neg (by omega)]
    obtain ⟨S, hSs, hSd⟩ : ∃ S : O[X], reflect d S = s ∧ S.natDegree ≤ d :=
      ⟨reflect d s, reflect_reflect, natDegree_reflect_le.trans (max_le le_rfl hsd)⟩
    have hσW : ∀ i ≤ d, PowerSeries.coeff i (ι s * W) = PowerSeries.coeff i F := by
      intro i hi
      have h1 := congrArg (fun p : O[X] => p.coeff i) (PowerSeries.trunc_trunc_mul (n := d + 1) (F * V) W)
      simp only [PowerSeries.coeff_trunc, if_pos (show i < d + 1 by omega)] at h1
      rw [hs, show ι (PowerSeries.trunc (d + 1) (F * V)) = ((PowerSeries.trunc (d + 1) (F * V) : O[X]) : PowerSeries O) from rfl,
        h1, mul_assoc, mul_comm V W, hWV, mul_one]
    obtain ⟨G, hG⟩ : ∃ G : PowerSeries O, G = PowerSeries.C (R := O) (2 * (d : O) + 3) * (ι s * W) -
        PowerSeries.C (R := O) 2 * powerSeriesEulerOperator₃ (ι s * W) := ⟨_, rfl⟩
    have hGc : ∀ i ≤ d, PowerSeries.coeff i G = PowerSeries.coeff i (PowerSeries.C (R := O) c * (r * V)) := by
      intro i hi
      rw [hG, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_powerSeriesEulerOperator, hσW i hi,
        PowerSeries.coeff_C_mul, hF, PowerSeries.coeff_mk, he (d - i) (by omega), Nat.cast_sub hi]
      ring
    have htr : PowerSeries.trunc (d + 1) G = PowerSeries.trunc (d + 1) (PowerSeries.C (R := O) c * (r * V)) := by
      ext i
      rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
      split_ifs with hi
      · exact hGc i (by omega)
      · rfl
    have hWG : ∀ i ≤ d, PowerSeries.coeff i (W * G) = c * PowerSeries.coeff i r := by
      intro i hi
      have h1 := congrArg (fun p : O[X] => p.coeff i) (congrArg (fun p : O[X] => PowerSeries.trunc (d + 1) (W * (p : PowerSeries O))) htr)
      simp only [PowerSeries.trunc_mul_trunc, PowerSeries.coeff_trunc, if_pos (show i < d + 1 by omega)] at h1
      rw [h1, show W * (PowerSeries.C (R := O) c * (r * V)) = PowerSeries.C (R := O) c * r * (W * V) by ring,
        hWV, mul_one, PowerSeries.coeff_C_mul]
    obtain ⟨L, hL⟩ : ∃ L : O[X], L = 2 * derivative S * Q + S * derivative Q := ⟨_, rfl⟩
    have hQd : Q.natDegree ≤ 3 := hd.le
    have hXS := (natDegree_X_mul_derivative_le₂ S).trans hSd
    have hXQ := (natDegree_X_mul_derivative_le₂ Q).trans hQd
    have hXL : X * L = C 2 * ((X * derivative S) * Q) + S * (X * derivative Q) := by
      rw [hL, map_ofNat]; ring
    have hLx : (C 2 * ((X * derivative S) * Q) + S * (X * derivative Q)).natDegree ≤ d + 3 :=
      natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le hXS hQd))
        (natDegree_mul_le_of_le hSd hXQ)
    have hrefl : reflect (d + 3) (C 2 * ((X * derivative S) * Q) + S * (X * derivative Q)) =
        C 2 * ((C (d : O) * s - X * derivative s) * reflect 3 Q) +
          s * (C (3 : O) * reflect 3 Q - X * derivative (reflect 3 Q)) := by
      rw [reflect_add, reflect_C_mul, reflect_mul _ _ hXS hQd, reflect_mul _ _ hSd hXQ,
        reflect_X_mul_derivative S d hSd, reflect_X_mul_derivative Q 3 hQd, hSs]
      norm_num
    have hE : ι (reflect (d + 3) (C 2 * ((X * derivative S) * Q) + S * (X * derivative Q))) = W * G := by
      have k1 : powerSeriesEulerOperator₃ (ι s) = ι X * ι (derivative s) := by rw [← map_mul]; exact powerSeriesEulerOperator_coe s
      have k2 : powerSeriesEulerOperator₃ (ι (reflect 3 Q)) = ι X * ι (derivative (reflect 3 Q)) := by
        rw [← map_mul]; exact powerSeriesEulerOperator_coe (reflect 3 Q)
      rw [hrefl, hG]
      simp only [map_add, map_mul, map_sub, map_natCast, map_ofNat]
      rw [← k1, ← k2]
      rw [← hW, powerSeriesEulerOperator_mul₃ (ι s) W, pow_two, powerSeriesEulerOperator_mul₃ W W]
      ring
    have hkey : ∀ k, 2 ≤ k → (C c * R).coeff k = L.coeff k := by
      intro k hk
      have hLk : L.coeff k = (C 2 * ((X * derivative S) * Q) + S * (X * derivative Q)).coeff (k + 1) := by
        rw [← hXL, coeff_X_mul]
      rw [coeff_C_mul, hLk]
      rcases Nat.lt_or_ge (d + 2) k with hk' | hk'
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · have h1 := hWG (d + 2 - k) (by omega)
        rw [← hE, hι, hr, hι, coeff_reflect, coeff_reflect, revAt_le (by omega), revAt_le (by omega),
          show d + 3 - (d + 2 - k) = k + 1 by omega, show d + 2 - (d + 2 - k) = k by omega] at h1
        exact h1.symm
    refine ⟨S, (C c * R - L).coeff 0, (C c * R - L).coeff 1, hSd.trans (Nat.le_succ d), ?_⟩
    have hP : C c * R - L = C ((C c * R - L).coeff 0) + C ((C c * R - L).coeff 1) * X := by
      ext n
      rw [coeff_add, coeff_C, coeff_C_mul_X]
      rcases n with _ | _ | n
      · simp
      · simp
      · rw [coeff_sub, hkey (n + 2) (by omega), sub_self]; simp
    linear_combination hP + hL

end MumfordTateTateForms.KE
