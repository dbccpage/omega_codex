import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.PadicHodgeTheory.LegendreFrobenius.PullbackShift

open Polynomial Filter Finset Topology
noncomputable section
namespace MumfordTateTateForms.LG.Sd.K
variable {p : ℕ} [hp : Fact p.Prime] {G Q E : (O p)[X]} {ρ : FunctionalSequence p} {x x' y y' : ℂ_[p]}

theorem sh_lin {r : Fin 2 → FunctionalSequence p} (f : ∀ j, IsFn G (r j)) (b : ∀ j, Bd (r j)) (hE : HasSmallCoefficients E) {c : Fin 2 → ℂ_[p]}
    (e : ∀ n R, ρ n R = ∑ j, r j n R * c j) (n R) : sh E ρ n R = ∑ j, sh E (r j) n R * c j := by
  simp only [sh, e, mul_sum, ← mul_assoc, ← tsum_mul_right]
  exact Summable.tsum_finsetSum fun j _ => ((f j).summable_padic_series_terms (b j) hE _ _ _).mul_right _
theorem near_one {a b : ℂ_[p]} (h : ‖b‖ = 1) (l : ‖a - b‖ < 1) : ‖a‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - b) (y := b) (l.trans_eq h.symm).ne
  rwa [sub_add_cancel, h, max_eq_right l.le] at this
theorem good_parameter_of_norm_sub_lt_one₂ (g : Gd y) (l : ‖x - y‖ < 1) : Gd x := ⟨near_one g.1 l, near_one g.2 (by simpa using l)⟩
theorem p_lt : ‖((p : O p) : ℂ_[p])‖ < 1 := by
  rw [Subring.coe_natCast, norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
theorem frob {S : Type} [CommRing S] (h2 : p ≠ 2) (a b : S) : (p : S) ∣ (a - b) ^ p - (a ^ p - b ^ p) := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp.out a (-b)
  rw [(hp.out.odd_of_ne_two h2).neg_pow, ← sub_eq_add_neg] at e
  exact ⟨-(a * b * r), by rw [e]; ring⟩
theorem good_parameter_pow (h2 : p ≠ 2) (g : Gd y) : Gd (y ^ p) := by
  obtain ⟨r, e⟩ := frob h2 (toO y) 1
  have e := congrArg ((↑) : O p → ℂ_[p]) e
  rw [Subring.coe_mul] at e
  simp only [Subring.coe_pow, Subring.coe_one, toO_eq g.1.le, one_pow, AddSubgroupClass.coe_sub] at e
  refine ⟨by rw [norm_pow, g.1, one_pow], near_one (b := (y - 1) ^ p) (by rw [norm_pow, g.2, one_pow]) ?_⟩
  rw [norm_sub_rev, e, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (O.le _)).trans_lt p_lt
theorem small_legendreCubic_sub (g : ‖y‖ ≤ 1) (g' : ‖x‖ ≤ 1) (l : ‖x - y‖ < 1) : HasSmallCoefficients (LegendreCubic₂ x - LegendreCubic₂ y) :=
  ⟨toO x - toO y, by push_cast; rwa [toO_eq g, toO_eq g'], -(X * (X - 1)), by simp only [LegendreCubic₂, C_sub]; ring⟩
theorem dvd_fr (h2 : p ≠ 2) (g : ‖y‖ ≤ 1) : C (p : O p) ∣ (LegendreCubic₂ (y ^ p)).comp (X ^ p) - LegendreCubic₂ y ^ p := by
  have e : toO (y ^ p) = toO y ^ p := Subtype.ext (by
    push_cast; rw [toO_eq g, toO_eq ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) g))])
  obtain ⟨r, a⟩ := frob h2 (X : (O p)[X]) 1
  obtain ⟨s, b⟩ := frob h2 (X : (O p)[X]) (C (toO y))
  rw [sub_eq_iff_eq_add] at a b
  simp only [LegendreCubic₂, e, mul_comp, sub_comp, X_comp, one_comp, C_comp, mul_pow, a, b, map_natCast, one_pow]
  rw [C_pow]
  exact ⟨-(X ^ p * (r * (X ^ p - C (toO y) ^ p) + (X ^ p - 1) * s + (p : (O p)[X]) * r * s)), by ring⟩
theorem small_cubic_comp_X_pow_sub_pow (h2 : p ≠ 2) (g : Gd y) (l : ‖y' - y ^ p‖ < 1) : HasSmallCoefficients ((LegendreCubic₂ y').comp (X ^ p) - LegendreCubic₂ y ^ (2 * (p / 2) + 1)) := by
  have q := good_parameter_pow h2 g
  have := ((small_legendreCubic_sub q.1.le (good_parameter_of_norm_sub_lt_one₂ q l).1.le l).comp (X ^ p)).add ⟨_, p_lt, dvd_fr h2 g.1.le⟩
  rwa [sub_comp, sub_add_sub_cancel, show LegendreCubic₂ y ^ p = LegendreCubic₂ y ^ (2 * (p / 2) + 1) by rw [← odd_p h2]] at this
theorem sign_mul_fin_two (a j b : Fin 2) : sg (p := p) a j * sg j b = sg a b := by fin_cases a <;> fin_cases j <;> fin_cases b <;> simp [sg]
theorem pullbackMatrix_mul_transport (h2 : p ≠ 2) {m : ℕ} {u} (g : Gd y) (g' : Gd y') (l : ‖x - y‖ < 1) (l' : ‖x' - y'‖ < 1) (s : HasSmallCoefficients ((LegendreCubic₂ y').comp u - LegendreCubic₂ y ^ (2 * m + 1))) :
    PullbackMatrix₂ m u x x' * ShiftMatrix₂ y x = ShiftMatrix₂ y' x' * PullbackMatrix₂ m u y y' := by
  have gx := good_parameter_of_norm_sub_lt_one₂ g l
  have c := cubic_condition_legendre_cubic h2 g
  have c' := cubic_condition_legendre_cubic h2 g'
  have cx := cubic_condition_legendre_cubic h2 gx
  have e := small_legendreCubic_sub g.1.le gx.1.le l
  have e' := small_legendreCubic_sub g'.1.le (good_parameter_of_norm_sub_lt_one₂ g' l').1.le l'
  have s' : HasSmallCoefficients ((LegendreCubic₂ x').comp u - LegendreCubic₂ x ^ (2 * m + 1)) := by
    have := ((e'.comp u).add s).add (e.of_dvd (sub_dvd_pow_sub_pow _ _ (2 * m + 1)).neg_right)
    rwa [sub_comp, sub_add_sub_cancel, neg_sub, sub_add_sub_cancel] at this
  have k : ∀ a b : Fin 2, ∑ j : Fin 2, PullbackMatrix₂ m u x x' a j * ShiftMatrix₂ y x j b = ∑ j : Fin 2, ShiftMatrix₂ y' x' a j * PullbackMatrix₂ m u y y' j b := fun a b => by
    have f := c.fn b
    have q := f.sh (f.bd c) e h2
    have := pull_sh f (f.bd c) c.mon h2 e e' s (by simpa only [add_sub_cancel] using s') (X ^ a.1)
    rw [add_sub_cancel] at q
    rw [add_sub_cancel, add_sub_cancel, sh_lin c'.fn (fun j => (c'.fn j).bd c') e' ((f.pull (f.bd c) h2 s).eq c'), pull,
      sh_lin (ρ := pw m (sh (LegendreCubic₂ x - LegendreCubic₂ y) (red (LegendreCubic₂ y) b))) (fun j => (cx.fn j).pw m) (fun j => ((cx.fn j).bd cx).pw m) s'
        (fun n R => q.eq cx _ R)] at this
    simp only [PullbackMatrix₂, ShiftMatrix₂, mul_mul_mul_comm (sg a _), sign_mul_fin_two, ← mul_sum]
    rw [← this, mul_sum]
    exact sum_congr rfl fun j _ => (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ _ (sign_mul_fin_two a j b) rfl)
  ext a b
  exact k a b
theorem pullback_matrix_zero_X : PullbackMatrix₂ 0 X y x = ShiftMatrix₂ y x := by
  ext a b
  have : pw 0 (red (LegendreCubic₂ y) b) = red (LegendreCubic₂ y) b := funext fun n => by simp [pw]
  simp [PullbackMatrix₂, ShiftMatrix₂, pull, this]
theorem transportSeries_self (h2 : p ≠ 2) (g : Gd y) : ShiftMatrix₂ y y = 1 := by
  have k : ∀ a b : Fin 2, ShiftMatrix₂ y y a b = if a = b then 1 else 0 := fun a b => by
    have c := cubic_condition_legendre_cubic h2 g
    have z : ∀ n, red (LegendreCubic₂ y) b n 0 = 0 := fun n => by simpa using (c.fn b).smul n 0 0
    rw [ShiftMatrix₂, sh, sub_self, tsum_eq_single 0 fun k hk => by rw [zero_pow hk, mul_zero, z, mul_zero], binomial_coeff_zero, pow_zero, mul_one, c.base]
    by_cases e : a = b <;> simp [sg, e]
  ext a b
  rw [k, Matrix.one_apply]
theorem transportSeries_mul (h2 : p ≠ 2) (g : Gd y) (l : ‖x - y‖ < 1) (l' : ‖x' - y‖ < 1) : ShiftMatrix₂ x x' * ShiftMatrix₂ y x = ShiftMatrix₂ y x' := by
  have := pullbackMatrix_mul_transport h2 (m := 0) (u := X) g g l l' ⟨0, by simp, by simp⟩
  rwa [pullback_matrix_zero_X, pullback_matrix_zero_X, transportSeries_self h2 g, mul_one] at this
theorem frobenius_flat₂ (H : ∀ (p : ℕ) [Fact p.Prime] (y x : ℂ_[p]), p ≠ 2 → Gd y → ‖x - y‖ < 1 → ShiftMatrix₂ y x = TransportMatrix₃ y x) : Flat CubicTransportElement := fun p _ y y' x x' h2 g l a a' => by
  have g' := good_parameter_of_norm_sub_lt_one₂ (good_parameter_pow h2 g) l
  rw [← H p y x h2 g a, ← H p y' x' h2 g' a']
  exact pullbackMatrix_mul_transport h2 g g' a a' (small_cubic_comp_X_pow_sub_pow h2 g l)

end MumfordTateTateForms.LG.Sd.K
