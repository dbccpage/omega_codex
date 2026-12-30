import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part55
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open PowerSeries Finset
open AbsoluteGrothendieck.L0 (Qb)
theorem coeff_eq_coeff_sum_C_mul_pow {F S : Type} [Field F] [CharZero F] (d : S → S) (Φ Ψ : S → F⟦X⟧) {t : F⟦X⟧} (t0 : constantCoeff t = 0) (hΨ : ∀ a, Ψ (d a) = CompatibilityTheory.PowerSeries.derivative F (Ψ a))
    (hΦ : ∀ a, CompatibilityTheory.PowerSeries.derivative F (Φ a) = CompatibilityTheory.PowerSeries.derivative F t * Φ (d a)) (h0 : ∀ a, constantCoeff (Φ a) = constantCoeff (Ψ a)) (N : ℕ) :
    ∀ a, ∀ n < N, coeff n (Φ a) = coeff n (∑ j ∈ range N, C (coeff j (Ψ a)) * t ^ j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rintro a (_ | n) hn
    · simp [sum_range_succ', t0, h0]
    have e : CompatibilityTheory.PowerSeries.derivative F (∑ j ∈ range (N + 1), C (coeff j (Ψ a)) * t ^ j) = CompatibilityTheory.PowerSeries.derivative F t * ∑ j ∈ range N, C (coeff j (Ψ (d a))) * t ^ j := by
      rw [map_sum, sum_range_succ', mul_sum]
      simp only [Derivation.leibniz, derivative_C, derivative_pow, hΨ, coeff_derivative, smul_eq_mul, map_mul, map_add, map_natCast, map_one]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      exact sum_congr rfl fun j _ => by push_cast; ring
    apply mul_right_cancel₀ (Nat.cast_add_one_ne_zero n)
    rw [← coeff_derivative, ← coeff_derivative, e, hΦ, coeff_mul, coeff_mul]
    exact sum_congr rfl fun x hx => by rw [ih _ _ (by have := mem_antidiagonal.1 hx; omega)]
section
variable {F : Type} [NormedField F] [IsUltrametricDist F] {θ M M' : ℝ} {f g : F⟦X⟧}
def isBoundedOnDisc (θ M : ℝ) (f : F⟦X⟧) : Prop := ∀ n, ‖coeff n f‖ * θ ^ n ≤ M
omit [IsUltrametricDist F] in
theorem isBoundedOnDisc.nn (h : isBoundedOnDisc θ M f) : 0 ≤ M := (by positivity : 0 ≤ ‖coeff 0 f‖ * θ ^ 0).trans (h 0)
omit [IsUltrametricDist F] in
theorem isBoundedOnDisc.mono (h : isBoundedOnDisc θ M f) (l : M ≤ M') : isBoundedOnDisc θ M' f := fun n => (h n).trans l
theorem isBoundedOnDisc.mul (t : 0 < θ) (h : isBoundedOnDisc θ M f) (h' : isBoundedOnDisc θ M' g) : isBoundedOnDisc θ (M * M') (f * g) := fun n => by
  rw [coeff_mul, ← le_div_iff₀ (pow_pos t n)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg (mul_nonneg h.nn h'.nn) (pow_pos t n).le) fun x hx => ?_
  rw [le_div_iff₀ (pow_pos t n), ← mem_antidiagonal.1 hx, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h _) (h' _) (by positivity) h.nn
theorem isBoundedOnDisc.add (t : 0 < θ) (h : isBoundedOnDisc θ M f) (h' : isBoundedOnDisc θ M g) : isBoundedOnDisc θ M (f + g) := fun n => by
  rw [map_add, ← le_div_iff₀ (pow_pos t n)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((le_div_iff₀ (pow_pos t n)).2 (h n)) ((le_div_iff₀ (pow_pos t n)).2 (h' n)))
omit [IsUltrametricDist F] in
theorem isBoundedOnDisc_C (c : F) : isBoundedOnDisc θ ‖c‖ (C c) := fun n => by
  rw [coeff_C]; split_ifs with h <;> simp [h]
theorem isBoundedOnDisc.pow (t : 0 < θ) (h : isBoundedOnDisc θ M f) (k : ℕ) : isBoundedOnDisc θ (M ^ k) (f ^ k) := by
  induction k with
  | zero => simpa using isBoundedOnDisc_C (θ := θ) (1 : F)
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul t h
theorem isBoundedOnDisc_finset_sum {ι : Type} (t : 0 < θ) (m : 0 ≤ M) (s : Finset ι) {f : ι → F⟦X⟧} (h : ∀ i ∈ s, isBoundedOnDisc θ M (f i)) : isBoundedOnDisc θ M (∑ i ∈ s, f i) :=
  sum_induction _ _ (fun _ _ => isBoundedOnDisc.add t) (fun n => by simpa using m) h
omit [IsUltrametricDist F] in
theorem isBoundedOnDisc.ev (h : isBoundedOnDisc (3 / 2) M f) {ε : ℝ} (e : 0 < ε) : ∃ N, ∀ n ≥ N, ‖coeff n f‖ < ε := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / ε) (by norm_num : (1 : ℝ) < 3 / 2)
  refine ⟨N, fun n l => lt_of_mul_lt_mul_right ((h n).trans_lt ?_) (by positivity)⟩
  rw [← div_lt_iff₀' e]
  exact hN.trans_le (pow_le_pow_right₀ (by norm_num) l)
omit [IsUltrametricDist F] in
theorem isBoundedOnDisc.mx (h : isBoundedOnDisc (3 / 2) M f) : ∃ n, ∀ m, ‖coeff m f‖ ≤ ‖coeff n f‖ := by
  by_cases o : ∀ n, coeff n f = 0
  · exact ⟨0, fun m => by simp [o]⟩
  obtain ⟨j, hj⟩ := not_forall.1 o
  obtain ⟨N, hN⟩ := h.ev (norm_pos_iff.2 hj)
  obtain ⟨n, -, hn⟩ := exists_max_image (insert j (range N)) (fun n => ‖coeff n f‖) (insert_nonempty _ _)
  refine ⟨n, fun m => ?_⟩
  rcases lt_or_ge m N with l | l
  · exact hn m (by simp [l])
  · exact (hN m l).le.trans (hn j (by simp))
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_natCast_eq_inv_pow_padicValNat {n : ℕ} (h : n ≠ 0) : ‖(n : ℂ_[p])‖ = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast h), Padic.valuation_natCast]
  simp
theorem norm_p_padicComplex_eq_inv : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [norm_natCast_eq_inv_pow_padicValNat hp.1.ne_zero]; simp
theorem norm_inv_natCast_le_two_pow (n : ℕ) : ‖(n : ℂ_[p])⁻¹‖ ≤ 2 ^ n := by
  rcases eq_or_ne n 0 with rfl | h
  · simp
  rw [norm_inv, norm_natCast_eq_inv_pow_padicValNat h, inv_inv]
  exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero h) pow_padicValNat_dvd).trans Nat.lt_two_pow_self.le
theorem norm_inv_factorial_mul_pow_le_one {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (hl : l ^ (p - 1) ≤ (p : ℝ)⁻¹) (n : ℕ) : ‖(((n + 1).factorial : ℕ) : ℂ_[p])⁻¹‖ * l ^ n ≤ 1 := by
  have := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p n.succ_ne_zero
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  rw [norm_inv, norm_natCast_eq_inv_pow_padicValNat (Nat.factorial_ne_zero _), inv_inv, mul_comm, ← le_div_iff₀ (by positivity), one_div, ← inv_pow]
  refine (pow_le_pow_of_le_one l0 l1 (Nat.lt_succ_iff.1 this)).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hl _
theorem tl_exp {l θ ε : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (hl : l ^ (p - 1) ≤ (p : ℝ)⁻¹) (t : 0 < θ) (e0 : 0 ≤ ε) (e1 : ε ≤ 1) {f H : ℂ_[p]⟦X⟧} (H0 : constantCoeff H = 0)
    (hf : CompatibilityTheory.PowerSeries.derivative (R := _) f = CompatibilityTheory.PowerSeries.derivative (R := _) H * f) (f0 : ‖constantCoeff f‖ ≤ 1) (hH : isBoundedOnDisc θ (ε * l) H) : isBoundedOnDisc θ (ε ^ 2 * l) (f - C (constantCoeff f) * (1 + H)) := fun n => by
  have := coeff_eq_coeff_sum_C_mul_pow (S := Unit) id (fun _ => f) (fun _ => C (constantCoeff f) * exp _) H0 (fun _ => by simp [derivative_exp]) (fun _ => hf) (fun _ => by simp) (n + 2) () n (by omega)
  rw [map_sub, this, ← map_sub, sum_range_succ', sum_range_succ']
  simp only [coeff_C_mul, coeff_exp]
  refine le_of_eq_of_le ?_ (isBoundedOnDisc_finset_sum t (by positivity) (range n) (f := fun j => C (constantCoeff f * (((j + 1 + 1).factorial : ℕ) : ℂ_[p])⁻¹) * H ^ (j + 1 + 1)) (fun j _ => ?_) n)
  · congr 3
    simp
    ring
  refine ((isBoundedOnDisc_C _).mul t (hH.pow t _)).mono ?_
  have h1 := norm_inv_factorial_mul_pow_le_one l0 l1 hl (j + 1)
  have h2 : ε ^ j ≤ 1 := pow_le_one₀ e0 e1
  rw [norm_mul]
  calc _ = ‖constantCoeff f‖ * ε ^ j * (‖(((j + 1 + 1).factorial : ℕ) : ℂ_[p])⁻¹‖ * l ^ (j + 1)) * (ε ^ 2 * l) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (mul_le_one₀ (mul_le_one₀ f0 (by positivity) h2) (by positivity) h1)
theorem exists_valuationSubring_padicComplex : ∃ V : ValuationSubring ℂ_[p], (∀ x, x ∈ V ↔ ‖x‖ ≤ 1) ∧ ∀ x, V.valuation x < 1 ↔ ‖x‖ < 1 :=
  F.exists_valuationSubring_of_isNonarchimedean (NormedField.toAbsoluteValue ℂ_[p]) IsUltrametricDist.norm_add_le_max
theorem norm_pow_pred_eq_inv_of_one_add_pow_eq_one {l : ℂ_[p]} (l0 : l ≠ 0) (l1 : ‖l‖ < 1) (h : (1 + l) ^ p = 1) : ‖l‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
  obtain ⟨V, hV, -⟩ := exists_valuationSubring_padicComplex (p := p)
  obtain ⟨q, hq⟩ := AbsoluteGenusZero.N.exists_one_add_pow_prime_eq hp.1 (⟨l, (hV _).2 l1.le⟩ : V)
  have := congrArg Subtype.val hq
  push_cast at this
  have e : l ^ (p - 1) = -(p * (1 + l * q)) := by
    apply mul_left_cancel₀ l0
    rw [← pow_succ', Nat.sub_add_cancel hp.1.pos]
    linear_combination h - this
  have : ‖l * q‖ < ‖(1 : ℂ_[p])‖ := by rw [norm_mul, norm_one]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) l1 ((hV _).1 q.2)
  rw [← norm_pow, e, norm_neg, norm_mul, norm_p_padicComplex_eq_inv, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le, norm_one, mul_one]
theorem series_estimate_of_derivative_eq (p2 : p ≠ 2) {l : ℂ_[p]} (l1 : ‖l‖ < 1) (hl : ‖l‖ ^ (p - 1) = (p : ℝ)⁻¹) {f η : ℂ_[p]⟦X⟧} (hf : derivative (R := _) f = η * f) (f0 : ‖constantCoeff f - 1‖ < ‖p * l‖)
    (h1 : ‖coeff 1 η + 2 * l‖ < ‖l‖) (hn : ∀ n ≠ 1, ‖coeff n η‖ * 3 ^ (n + 1) < ‖l‖) :
    isBoundedOnDisc 1 ‖l‖ (f - 1) ∧ isBoundedOnDisc (3 / 2) 1 (f ^ p) ∧ ∀ n, ‖coeff n (f ^ p - 1 + C (p * l) * X ^ 2)‖ < ‖p * l‖ := by
  have p3 : (3 : ℝ) ≤ p := by have := hp.1.two_le; exact_mod_cast (by omega : 3 ≤ p)
  have np : ‖(p : ℂ_[p])‖ ≤ 1 / 3 := by rw [norm_p_padicComplex_eq_inv, one_div]; exact inv_anti₀ (by norm_num) p3
  have l0 : 0 < ‖l‖ := (norm_nonneg _).trans_lt h1
  have q0 : 0 < ‖(p : ℂ_[p])‖ := by rw [norm_p_padicComplex_eq_inv]; positivity
  let H : ℂ_[p]⟦X⟧ := mk fun n => coeff (n - 1) η * (n : ℂ_[p])⁻¹
  have H0 : constantCoeff H = 0 := by simp [H]
  have dH : derivative (R := _) H = η := by
    ext n
    have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) n
    simp [coeff_derivative, H, this]
  have Hn : ∀ n ≠ 2, ‖coeff n H‖ * (3 / 2) ^ n < ‖l‖ := by
    rintro (_ | n) o
    · simpa [H] using l0
    refine lt_of_le_of_lt ?_ (hn n (by omega))
    simp only [H, coeff_mk, Nat.add_sub_cancel, norm_mul, mul_assoc]
    gcongr
    calc _ ≤ 2 ^ (n + 1) * (3 / 2 : ℝ) ^ (n + 1) := by gcongr; exact norm_inv_natCast_le_two_pow _
      _ = _ := by rw [← mul_pow]; norm_num
  have H2 : ‖coeff 2 H + l‖ < ‖l‖ := by
    have : ‖((2 : ℕ) : ℂ_[p])‖ = 1 := by
      rw [norm_natCast_eq_inv_pow_padicValNat two_ne_zero, padicValNat.eq_zero_of_not_dvd fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 o)]; simp
    rwa [show coeff 2 H + l = (coeff 1 η + 2 * l) * ((2 : ℕ) : ℂ_[p])⁻¹ by simp [H]; field_simp, norm_mul, norm_inv, this, inv_one, mul_one]
  have H3 : ∀ n, ‖coeff n (H + C l * X ^ 2)‖ < ‖l‖ := fun n => by
    rw [map_add, coeff_C_mul, coeff_X_pow]
    split_ifs with o
    · rwa [o, mul_one]
    · rw [mul_zero, add_zero]
      exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans_lt (Hn n o)
  have H2' : ‖coeff 2 H‖ ≤ ‖l‖ := by
    have := IsUltrametricDist.norm_add_le_max (coeff 2 H + l) (-l)
    rwa [add_neg_cancel_right, norm_neg, max_eq_right H2.le] at this
  have B1 : isBoundedOnDisc 1 (1 * ‖l‖) H := fun n => by
    rw [one_pow, mul_one, one_mul]
    rcases eq_or_ne n 2 with rfl | o
    · exact H2'
    · exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans (Hn n o).le
  have B2 : isBoundedOnDisc (3 / 2) (1 * ‖l‖) (C (p : ℂ_[p]) * H) := fun n => by
    rw [coeff_C_mul, norm_mul, one_mul, mul_assoc]
    rcases eq_or_ne n 2 with rfl | o
    · nlinarith [norm_nonneg (coeff 2 H)]
    · exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans (Hn n o).le
  have B3 : isBoundedOnDisc 1 (‖(p : ℂ_[p])‖ * ‖l‖) (C (p : ℂ_[p]) * H) := by simpa using (isBoundedOnDisc_C (p : ℂ_[p])).mul one_pos B1
  have pl : ‖p * l‖ ≤ ‖l‖ := by rw [norm_mul]; nlinarith
  have f1 : ‖constantCoeff f‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (constantCoeff f - 1) 1
    rwa [sub_add_cancel, norm_one, max_eq_right (by linarith)] at this
  have g1 : ‖constantCoeff (f ^ p)‖ ≤ 1 := by rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) f1
  have g0 : ‖constantCoeff (f ^ p) - 1‖ < ‖p * l‖ := by
    rw [map_pow, ← mul_geom_sum, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_)).trans_lt f0
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) f1
  have dG : derivative (R := _) (f ^ p) = derivative (R := _) (C (p : ℂ_[p]) * H) * f ^ p := by
    rw [derivative_pow, hf, Derivation.leibniz, dH, derivative_C, map_natCast, ← pow_sub_one_mul hp.1.ne_zero f]
    simp only [smul_eq_mul]; ring
  have G0 : constantCoeff (C (p : ℂ_[p]) * H) = 0 := by simp [H0]
  have o1 : ∀ {θ : ℝ}, isBoundedOnDisc θ 1 (1 : ℂ_[p]⟦X⟧) := fun {θ} => by simpa using isBoundedOnDisc_C (θ := θ) (1 : ℂ_[p])
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [show f - 1 = f - C (constantCoeff f) * (1 + H) + C (constantCoeff f) * H + C (constantCoeff f - 1) by rw [map_sub, map_one]; ring]
    exact (((tl_exp l0.le l1.le hl.le one_pos zero_le_one le_rfl H0 (dH ▸ hf) f1 B1).mono (by simp)).add one_pos
      (((isBoundedOnDisc_C _).mul one_pos B1).mono (by nlinarith))).add one_pos ((isBoundedOnDisc_C _).mono (by linarith))
  · rw [← sub_add_cancel (f ^ p) (C (constantCoeff (f ^ p)) * (1 + C (p : ℂ_[p]) * H))]
    exact ((tl_exp l0.le l1.le hl.le (by norm_num) zero_le_one le_rfl G0 dG g1 B2).mono (by linarith)).add (by norm_num)
      (((isBoundedOnDisc_C _).mul (by norm_num) (o1.add (by norm_num) (B2.mono (by linarith)))).mono (by linarith))
  rw [show f ^ p - 1 + C (p * l) * X ^ 2 = f ^ p - C (constantCoeff (f ^ p)) * (1 + C (p : ℂ_[p]) * H) + C (constantCoeff (f ^ p) - 1) * (1 + C (p : ℂ_[p]) * H) + C (p : ℂ_[p]) * (H + C l * X ^ 2) by
    rw [map_sub, map_one, map_mul]; ring, map_add, map_add]
  have e1 := tl_exp l0.le l1.le hl.le one_pos q0.le (by linarith) G0 dG g1 B3 n
  have e2 := (isBoundedOnDisc_C (constantCoeff (f ^ p) - 1)).mul one_pos (o1.add one_pos (B3.mono (by nlinarith))) n
  rw [one_pow, mul_one] at e1 e2
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (e1.trans_lt ?_) (e2.trans_lt (by linarith)))) ?_)
  · rw [norm_mul]; nlinarith [mul_pos q0 l0]
  · rw [coeff_C_mul, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left (H3 n) q0
variable (p) in
theorem exists_reduction_subring_powerSeries : ∃ (k : Type) (_ : Field k) (_ : CharP k p) (Γ : Subring (ℂ_[p]⟦X⟧ × k⟦X⟧)), (∀ f G, (f, G) ∈ Γ → ∀ n, ‖coeff n f‖ ≤ 1 ∧ (‖coeff n f‖ < 1 ↔ coeff n G = 0) ∧ (C (coeff n f), C (coeff n G)) ∈ Γ) ∧
    (∀ f, (∀ n, ‖coeff n f‖ ≤ 1) → ∃ G, (f, G) ∈ Γ) ∧ (X, X) ∈ Γ ∧ ∀ γ, ∃ c, (C c, C γ) ∈ Γ := by
  obtain ⟨V, hV, hV'⟩ := exists_valuationSubring_padicComplex (p := p)
  have z : ∀ x : V, ‖x.1‖ < 1 ↔ IsLocalRing.residue V x = 0 := fun x => by rw [← hV', IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]
  refine ⟨IsLocalRing.ResidueField V, inferInstance, ?_, ((PowerSeries.map V.subtype).prod (PowerSeries.map (IsLocalRing.residue V))).range, ?_, fun f h => ?_, ⟨X, by simp⟩, fun γ => ?_⟩
  · refine (CharP.charP_iff_prime_eq_zero hp.1).2 ?_
    rw [← map_natCast (IsLocalRing.residue V), ← z]
    push_cast
    rw [norm_p_padicComplex_eq_inv]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt)
  · rintro f G ⟨g, e⟩ n
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨(hV _).1 (coeff n g).2, z _, C (coeff n g), by simp⟩
  · exact ⟨_, mk fun n => ⟨_, (hV _).2 (h n)⟩, Prod.ext (by ext; simp) rfl⟩
  · obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective γ
    exact ⟨c, C c, by simp⟩
end ProPGrothendieck.CurveTowers.O
