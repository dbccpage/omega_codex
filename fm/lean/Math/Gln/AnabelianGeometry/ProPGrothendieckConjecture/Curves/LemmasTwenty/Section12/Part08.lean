import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.R Polynomial
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition lt_sq_of_sub_one_le_mul exists_artinSchreier_root₅ not_dvd_of_characterValueIs co_sub characterValueIs exists_teichmuller_norm_sub_pow_lt_one)
open ProPGrothendieck.CurveTowers.T.R (NegativePowerCoeff HasInverseSquareLead ModelParameterBounds DerivativeHasNegativePowerLead)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem bq_of_inequalities {E c d i k M m : ℕ} (h1 : i ≤ c) (h2 : p ^ i < d) (h3 : (M + 1) * 4 < 1 * E) (h4 : M * (p ^ c - 1) * p ^ i < d * m) (h5 : k * m * 2 < 1 * p ^ c) (M0 : M ≠ 0) : ModelParameterBounds p E c d i k M (m / E) (1 / E) := by
  have E0 : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have b4 : (M : ℝ) * (p ^ c - 1) * p ^ i < d * m := by
    rw [← Nat.cast_pow p c, ← Nat.cast_pred (by omega)]; exact_mod_cast h4
  have b5 : (k * m : ℝ) / p ^ c < 1 / 2 := by rw [div_lt_div_iff₀ (by have := hp.out.pos; positivity) two_pos]; exact_mod_cast h5
  have b6 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero M0
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [← add_div, div_lt_div_iff₀ E0 four_pos]; exact_mod_cast h3
  · rwa [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right E0]
  · rw [← mul_div_assoc, div_right_comm, div_right_comm (M : ℝ), lt_min_iff, div_lt_div_iff_of_pos_right E0, div_lt_div_iff_of_pos_right E0]
    constructor <;> linarith
theorem exists_parameters_forall_bq {e m₀ A : ℕ} (j L A₀ C₀ X i : ℕ) (m0 : m₀ ≠ 0) (e0 : e ≠ 0) {δ : ℝ} (δ0 : 0 < δ) : ∃ h J N₀ : ℕ, j < h ∧ J ≡ 1 [MOD p - 1] ∧ N₀ ≠ 0 ∧ N₀ + L * p ^ (h - j) = m₀ * J ∧ (N₀ / (e * p ^ (h - j)) : ℝ) ≤ δ ∧
    ∀ᶠ b in atTop, h + i + C₀ < b ∧ ∀ m E d c : ℕ, c + C₀ = b + A₀ → m = N₀ * p ^ (b - h) + A → E = e * p ^ (b - j) → d * m.gcd (p ^ c - 1) = p ^ c - 1 →
      2 * m < E ∧ ¬ p ^ c ∣ m ∧ p ^ c < d ^ 2 ∧ (m / E : ℝ) * p ^ b / (p ^ c - 1) < 1 ∧ X * (m / E / p ^ c : ℝ) ≤ 1 ∧ ∀ k ≤ X, ∀ M ≤ e, M ≠ 0 → ModelParameterBounds p E c d i k M (m / E) (1 / E) := by
  have p1 := hp.out.one_lt
  have p2 : (1 : ℝ) < p := by exact_mod_cast p1
  obtain ⟨h, h1, h2⟩ := ((eventually_gt_atTop (8 * (X + 1) * p ^ j * (m₀ * p))).and ((tendsto_pow_atTop_atTop_of_one_lt p2).eventually_ge_atTop (m₀ * p / δ))).exists
  have q0 : 0 < m₀ * (p - 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨y, r, a1, a2⟩ : ∃ y r, L * p ^ (C₀ + h) = m₀ * (p - 1) * y + r ∧ r < m₀ * (p - 1) := ⟨_, _, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ q0⟩
  obtain ⟨N₀, a3⟩ : ∃ N₀, N₀ + r = m₀ + m₀ * (p - 1) := ⟨m₀ + m₀ * (p - 1) - r, by omega⟩
  have a4 : m₀ + m₀ * (p - 1) = m₀ * p := by rw [← mul_one_add]; congr 1; omega
  have a5 : j + C₀ + h - j = C₀ + h := by omega
  refine ⟨j + C₀ + h, 1 + (p - 1) * (y + 1), N₀, by omega, by simp [Nat.ModEq], by omega, by rw [a5, a1]; linarith, ?_, ?_⟩
  · have b1 : (N₀ : ℝ) ≤ m₀ * p := by exact_mod_cast (by omega : N₀ ≤ m₀ * p)
    have b2 : (p : ℝ) ^ h ≤ e * p ^ (C₀ + h) := by exact_mod_cast (Nat.pow_le_pow_right p1.le (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    rw [div_le_iff₀ δ0] at h2
    rw [a5, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨G, hG⟩ : ∃ G, G = N₀ * p ^ C₀ + A * p ^ (j + C₀ + h + A₀) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = G ^ 2 + 2 + e * p ^ i * G + 4 * (e + 1) + A + 2 * i + C₀ := ⟨_, rfl⟩
  filter_upwards [eventually_gt_atTop (j + C₀ + h + Z)] with b hb
  refine ⟨by omega, fun m E d c hc hm hE hd => ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show j + C₀ + h ≤ b by omega)
  rw [Nat.add_sub_cancel_left] at hm
  have c1 : Z < p ^ b := lt_of_le_of_lt (by omega) (Nat.lt_pow_self p1)
  have c2 : p ^ b ≤ N₀ * p ^ b := Nat.le_mul_of_pos_left _ (by omega)
  have c3 : 4 * ((X + 1) * (m * p ^ j)) ≤ p ^ (h + b) := by
    calc _ ≤ 4 * ((X + 1) * (2 * (N₀ * p ^ b) * p ^ j)) := by gcongr; omega
      _ = 8 * (X + 1) * p ^ j * N₀ * p ^ b := by ring
      _ ≤ p ^ h * p ^ b := Nat.mul_le_mul_right _ (((Nat.mul_le_mul_left _ (by omega)).trans h1.le).trans (Nat.lt_pow_self p1).le)
      _ = _ := (pow_add _ _ _).symm
  have c4 : p ^ (h + b) ≤ p ^ c := Nat.pow_le_pow_right p1.le (by omega)
  have c5 : p ^ (h + b) ≤ E := hE ▸ (Nat.pow_le_pow_right p1.le (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have c6 : m ≤ m * p ^ j := Nat.le_mul_of_pos_right _ (by positivity)
  have c7 : ∀ k ≤ X + 1, k * m ≤ (X + 1) * (m * p ^ j) := fun k l => Nat.mul_le_mul l c6
  have c8 : m * p ^ j ≤ (X + 1) * (m * p ^ j) := Nat.le_mul_of_pos_left _ (by omega)
  have c9 : m.gcd (p ^ c - 1) ≤ G := Nat.le_of_dvd (by rw [hG]; have : 0 < N₀ := by omega
                                                       positivity) ((Nat.dvd_add_right ((Nat.gcd_dvd_right m _).mul_left (N₀ * p ^ C₀))).1 (by
    refine ((Nat.gcd_dvd_left m _).mul_right (p ^ (j + C₀ + h + A₀))).trans (dvd_of_eq (Eq.symm ?_))
    rw [hG, hm, ← add_assoc, ← mul_add_one, Nat.sub_add_cancel (by omega), add_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    congr 3; omega))
  have d1 : p ^ c - 1 ≤ d * G := hd ▸ Nat.mul_le_mul_left d c9
  have dq := lt_sq_of_sub_one_le_mul d1 (by omega)
  have d0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at dq)
  have e1 : (E : ℝ) = e * p ^ (C₀ + h + b) := by rw [hE, show j + C₀ + h + b - j = C₀ + h + b by omega]; push_cast; rfl
  have f1 := c7 X (by omega)
  refine ⟨by omega, fun o => by have := Nat.le_of_dvd (by omega) o; omega, dq, ?_, ?_, fun k l M l' M0 => bq_of_inequalities (by omega) ?_ (by omega) ?_ (by have := c7 k (by omega); omega) M0⟩
  · have c1 : (m * p ^ j + 2 : ℝ) ≤ p ^ c := by exact_mod_cast (by omega : m * p ^ j + 2 ≤ p ^ c)
    have c2 : (1 : ℝ) ≤ e := by exact_mod_cast Nat.pos_of_ne_zero e0
    have c3 : (0 : ℝ) ≤ m * p ^ j := by positivity
    rw [e1, add_assoc j, add_assoc j, pow_add _ j, div_lt_one (by linarith), div_mul_eq_mul_div, ← mul_assoc, mul_div_mul_right _ _ (by positivity), div_lt_iff₀ (by linarith)]
    nlinarith
  · rw [div_div, ← mul_div_assoc]
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (show X * m ≤ E by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · exact lt_of_pow_lt_pow_left₀ 2 (by omega) (lt_of_le_of_lt (by rw [← pow_mul]; exact Nat.pow_le_pow_right p1.le (by omega)) dq)
  · calc _ ≤ e * (d * G) * p ^ i := by gcongr
      _ = d * (e * p ^ i * G) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) d0
section
variable {a b : Qb p} {x y : ℝ}
theorem valuation_eq_mul_add (h : HasValuationEq a x) (g : HasValuationEq b y) : HasValuationEq (a * b) (x + y) := by rw [HasValuationEq, norm_mul, h, g, ← Real.rpow_add (by exact_mod_cast hp.out.pos), neg_add]
theorem ve_div_of_ve (h : HasValuationEq a x) (g : HasValuationEq b y) : HasValuationEq (a / b) (x - y) := by rw [HasValuationEq, norm_div, h, g, ← Real.rpow_sub (by exact_mod_cast hp.out.pos), neg_sub_neg, neg_sub]
theorem ve_pow_of_ve (h : HasValuationEq a x) (n : ℕ) : HasValuationEq (a ^ n) (n * x) := by rw [HasValuationEq, norm_pow, h, prime_rpow_neg_pow]
theorem norm_eq_one_of_valuation_eq_zero (h : HasValuationEq a x) (e : x = 0) : ‖a‖ = 1 := by rw [h, e, neg_zero, Real.rpow_zero]
theorem ve_sub_one_of_isPrimitiveRoot {j : ℕ} (j0 : j ≠ 0) (h : IsPrimitiveRoot a (p ^ j)) : HasValuationEq (a - 1) (1 / (p ^ (j - 1) * (p - 1) : ℕ)) := by
  have n : p ^ (j - 1) * (p - 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (by have := hp.out.one_lt; omega)
  rw [HasValuationEq, ← pow_left_inj₀ (norm_nonneg _) (by positivity) n, SenTheoryCharts.norm_primitiveRoot_sub_one_pow₂ (by omega) h, prime_rpow_neg_pow, mul_one_div_cancel (by exact_mod_cast n), Real.rpow_neg_one]
theorem norm_eq_one_of_ne_zero_of_teichmuller (h : PadicElementCondition a) (o : a ≠ 0) : ‖a‖ = 1 := norm_eq_one_of_valuation_eq_zero (hasValuationEq_zero_of_padicElementCondition h o) rfl
theorem exists_rootOfUnity_pow_prime_pow_eq {n : ℕ} (n0 : ¬ p ∣ n) (h : a ^ n = 1) (y : ℕ) : ∃ b : Qb p, b ^ n = 1 ∧ b ^ p ^ y = a := by
  obtain ⟨m, e⟩ := exists_pow_eq_self_of_coprime (x := a) (n := p ^ y) (((hp.out.coprime_iff_not_dvd.2 n0).pow_left y).coprime_dvd_right (orderOf_dvd_of_pow_eq_one h))
  exact ⟨a ^ m, by rw [pow_right_comm, h, one_pow], by rw [pow_right_comm, e]⟩
theorem norm_intCast_pow_prime_pow_sub_lt_one (z : ℤ) (r : ℕ) : ‖(z : Qb p) ^ p ^ r - z‖ < 1 := by
  obtain ⟨k, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z ^ p ^ r - z) p).1 (by push_cast; rw [ZMod.pow_card_pow, sub_self])
  rw [← Int.cast_pow, ← Int.cast_sub, e]
  push_cast
  exact (r2_mul le_rfl (IsUltrametricDist.norm_intCast_le_one _ k)).trans_lt AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂
theorem norm_sub_lt_one_of_pow_prime_pow_sub (r : ℕ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a ^ p ^ r - b ^ p ^ r‖ < 1) : ‖a - b‖ < 1 := by
  have := norm_sub_lt_of_lt_of_lt₂ h ((r1_frob hp.out r ha hb).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) (r2_sub ha hb)).trans_lt AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂))
  rw [sub_sub_cancel, norm_pow] at this
  exact lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [one_pow])
theorem norm_mul_lt_one_of_le_one_of_lt_one (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by rw [mul_comm]; exact (r2_mul le_rfl ha).trans_lt hb
theorem norm_sub_lt_one_of_div_pow_norm_ne {ω ω' : Qb p} (o : ‖ω‖ = 1) (o' : ‖ω'‖ = 1) (a0 : a ≠ 0) (e : ‖b‖ = ‖a‖) (h : ∀ r : Fin 2, ‖a / ω ^ (r + 1 + 1 : ℕ) - b / ω' ^ (r + 1 + 1 : ℕ)‖ ≠ ‖a‖) : ‖ω - ω'‖ < 1 := by
  have k := fun r : Fin 2 => lt_of_le_of_ne (r2_sub (by simp [o]) (by simp [o', e])) (h r)
  have n : ω ≠ 0 := fun z => by simp [z] at o
  have n' : ω' ≠ 0 := fun z => by simp [z] at o'
  have := norm_sub_lt_of_lt_of_lt₂ (k 0) ((r2_mul le_rfl o'.le).trans_lt (k 1))
  rw [show _ - _ = a * (ω - ω') / ω ^ 3 by simp only [Fin.val_zero, Fin.val_one]; field_simp; ring, norm_div, norm_mul, norm_pow, o, one_pow, div_one] at this
  exact (mul_lt_iff_lt_one_right (norm_pos_iff.2 a0)).1 this
end
variable {K₁ K : IntermediateField ℚ_[p] (Qb p)} {E b m d i k M A e r : ℕ} {ϖ β a ω : Qb p} {S Ψ B Ψ₁ B₁ : (Qb p)[X]} {R R₁ : Set (Qb p)} {γ : ℝ} {Z : Subgroup (Qb p ≃ₐ[K] Qb p)}
theorem vg_inv_of_ba_of_norm_lt_one (ba : Ba K E ϖ) (h : a ∈ K) (l : ‖a‖ < 1) : ValuationAtLeast₂ a (1 / E) := by
  obtain rfl | a0 := eq_or_ne a 0
  · exact cl_z _
  obtain ⟨n, e⟩ := ba.2.2.2.2.2 a h a0
  have E0 : (0 : ℝ) < E := by exact_mod_cast Nat.pos_of_ne_zero ba.2.1
  rw [e, c2_r1, div_pos_iff_of_pos_right E0] at l
  rw [ValuationAtLeast₂, e, prime_rpow_neg_le_rpow_neg_iff, div_le_div_iff_of_pos_right E0]
  exact_mod_cast (show 0 < n by exact_mod_cast l)
theorem exists_nat_ve_div_of_ro (ro : LocalFieldPairCondition K₁ K e r ϖ) (h : a ∈ K₁) (a0 : a ≠ 0) (l : ‖a‖ ≤ 1) : ∃ n : ℕ, HasValuationEq a (n / e) := by
  obtain ⟨n, v⟩ := (ro.2.2.2 a h).1 a0
  have E0 : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero fun h => ro.2.1.2.1 (by simp [h])
  have := (prime_rpow_neg_le_rpow_neg_iff (p := p) (y := 0)).1 (by rw [← v]; simpa using l)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by simpa using (le_div_iff₀ E0).1 this)
  exact ⟨n, by simpa using v⟩
theorem norm_pow_mul_eq_one_of_ro_of_ve (ro : LocalFieldPairCondition K₁ K e r ϖ) (h : HasValuationEq a (-(M / e))) : ‖ϖ ^ (M * p ^ r) * a‖ = 1 := norm_eq_one_of_valuation_eq_zero (valuation_eq_mul_add (ve_pow_of_ve ro.2.1.2.2.2.2.1 _) h) (by
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  push_cast; field_simp; ring)
theorem exists_vg_div_pow_mul_sub_one_of_ba (ba : Ba K E ϖ) (h : β ∈ K) (v : HasValuationEq β ((k * p ^ i + A : ℕ) / E)) : ∃ β₀ ∈ K, ValuationAtLeast₂ (β / (β₀ ^ p ^ i * ϖ ^ A) - 1) (1 / E) := by
  have u := norm_eq_one_of_valuation_eq_zero (ve_div_of_ve v (ve_pow_of_ve ba.2.2.2.2.1 (k * p ^ i + A))) (by ring)
  obtain ⟨t, t1, t2, -, t3⟩ := exists_teichmuller_norm_sub_pow_lt_one u.le i
  have t0 : t ^ p ^ i ≠ 0 := fun z => by rw [z, sub_zero, u] at t3; exact t3.false
  have mt := ba.2.2.1 t t1
  refine ⟨t * ϖ ^ k, mul_mem mt (pow_mem ba.2.2.2.1 _), vg_inv_of_ba_of_norm_lt_one ba (sub_mem (div_mem h (mul_mem (pow_mem (mul_mem mt (pow_mem ba.2.2.2.1 _)) _) (pow_mem ba.2.2.2.1 _))) (one_mem _)) ?_⟩
  rwa [mul_pow, ← pow_mul, mul_assoc, ← pow_add, mul_comm, ← div_div, div_sub_one t0, norm_div, norm_eq_one_of_ne_zero_of_teichmuller t2 t0, div_one]
theorem aq_of_coeff_congruences (ba : Ba K E ϖ) {t s : ℕ → Qb p} {t₀ c : Qb p} {κ : ℕ} {l : ℝ} (o : PadicElementCondition ω) (o0 : ω ≠ 0) (h0 : PadicElementCondition t₀) (c1 : ‖c‖ = 1) (h1 : ‖c - t₀ ^ p ^ r‖ < 1)
    (h : ∀ m, B.coeff m ∈ K ∧ PadicElementCondition (t m) ∧ ValuationAtLeast₂ (ϖ ^ M * B.coeff m - t m) (1 / E) ∧ (m * l ≤ 1 → ‖t m ^ p ^ r - c * s m‖ < 1)) (g : ∀ m : ℕ, ‖(m + 1) * s (m + 1) - NegativePowerCoeff (ω ^ p ^ r) κ m‖ < 1) :
    DerivativeHasNegativePowerLead K ϖ ω t₀ B M κ l (1 / E) := fun m => by
  have E0 : (0 : ℝ) < 1 / E := by have := Nat.pos_of_ne_zero ba.2.1; positivity
  refine ⟨(h m).1, by simpa using r2_add ((h m).2.2.1.trans (c2_r1.2 E0).le) (c2_t1 (h m).2.1), fun u => vg_inv_of_ba_of_norm_lt_one ba ?_ ?_⟩
  · rw [coeff_derivative]
    exact sub_mem (mul_mem (pow_mem ba.2.2.2.1 _) (mul_mem (h _).1 (add_mem (_root_.natCast_mem _ _) (one_mem _)))) (mul_mem (ba.2.2.1 _ h0) (mul_mem (_root_.intCast_mem _ _) (pow_mem (inv_mem (ba.2.2.1 _ o)) _)))
  obtain ⟨-, a1, a2, a3⟩ := h (m + 1)
  have g := g m
  unfold NegativePowerCoeff at g ⊢
  generalize Ring.choose (-κ : ℤ) m = z at g ⊢
  have n1 := fun z : ℤ => IsUltrametricDist.norm_intCast_le_one (Qb p) z
  have n2 : ‖ω⁻¹ ^ (κ + m)‖ ≤ 1 := by simp [norm_eq_one_of_ne_zero_of_teichmuller o o0]
  have n3 : ∀ {a : Qb p}, ‖a‖ ≤ 1 → ‖a ^ p ^ r‖ ≤ 1 := fun h => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
  rw [← inv_pow, pow_right_comm] at g
  generalize ω⁻¹ ^ (κ + m) = y at g n2 ⊢
  have f := norm_sub_lt_one_of_pow_prime_pow_sub r (r2_mul (n1 (m + 1)) (c2_t1 a1)) (r2_mul (c2_t1 h0) (r2_mul (n1 z) n2)) ((norm_sub_lt_of_lt_of_lt₂ (norm_add_lt_of_lt_of_lt (norm_add_lt_of_lt_of_lt (norm_add_lt_of_lt_of_lt (norm_mul_lt_one_of_le_one_of_lt_one (n3 (c2_t1 a1)) (norm_intCast_pow_prime_pow_sub_lt_one (m + 1) r))
    (norm_mul_lt_one_of_le_one_of_lt_one (n1 (m + 1)) (a3 (by simpa using u)))) (norm_mul_lt_one_of_le_one_of_lt_one c1.le g)) (norm_mul_lt_one_of_le_one_of_lt_one (r2_mul (n1 z) (n3 n2)) h1)) (norm_mul_lt_one_of_le_one_of_lt_one (r2_mul (n3 (c2_t1 h0)) (n3 n2)) (norm_intCast_pow_prime_pow_sub_lt_one z r))).trans_eq' (congrArg _ (by
      simp only [mul_pow]; push_cast; ring)))
  exact (norm_add_lt_of_lt_of_lt (norm_mul_lt_one_of_le_one_of_lt_one (n1 (m + 1)) (a2.trans_lt (c2_r1.2 E0))) f).trans_eq' (congrArg _ (by rw [coeff_derivative]; push_cast; ring))
theorem norm_pow_bounds_and_eval_le_one_of_bq (ba : Ba K E ϖ) (mo : IsModelPolynomialWithSmallRoots K E b m d β S Ψ R) (bd : ModelParameterBounds p E b d i k M (m / E) (1 / E)) (ap : ∀ n, ‖ϖ ^ M * B.coeff n‖ ≤ 1) :
    ‖ϖ ^ M‖ ≤ 1 ∧ ‖(p : Qb p)‖ ≤ ‖ϖ ^ M‖ ∧ ∀ w ∈ R, ‖ϖ ^ M * B.eval w‖ ≤ 1 := by
  have e := ve_pow_of_ve ba.2.2.2.2.1 M
  have := bd.2.2.1
  have : (0 : ℝ) ≤ 1 / E := by positivity
  refine ⟨by rw [e]; simpa using (prime_rpow_neg_le_rpow_neg_iff (p := p) (y := 0)).2 (by positivity), by rw [e, norm_prime_eq_rpow_neg_one₂, prime_rpow_neg_le_rpow_neg_iff, mul_one_div]; linarith, fun w hw => ?_⟩
  rw [mo.2.2.2.2.2.2.2.2.2.2.2.2] at hw
  simpa using r2_O.1 (eval_mem_subring_of_coeff_mem (T := (algebraicIntegerValuationSubring p).toSubring) (P := C (ϖ ^ M) * B) (fun i => r2_O.2 (by rw [coeff_C_mul]; exact ap i)) (r2_O.2 hw.2.le))
theorem exists_fixing_coX_not_dvd_sub (ba : Ba K E ϖ) (mo : IsModelPolynomialWithSmallRoots K E b m d β S Ψ R) (bd : ModelParameterBounds p E b d i k M (m / E) (1 / E)) (ap : ∀ n, ‖ϖ ^ M * B.coeff n‖ ≤ 1) {w w' : Qb p} (hw : w ∈ R) (hw' : w' ∈ R)
    (cl : ∀ Y, Y ^ p - Y = B.eval w' - B.eval w → ∃ σ ∈ Z, (∀ z ∈ R, σ z = z) ∧ ‖σ Y - Y‖ = 1) : ∃ σ ∈ Z, (∀ z ∈ R, σ z = z) ∧ ∀ a a' : ℕ, characterValueIs σ (B.eval w) a → characterValueIs σ (B.eval w') a' → ¬ (p : ℤ) ∣ a' - a := by
  obtain ⟨U, hU⟩ := exists_artinSchreier_root₅ (B.eval w' - B.eval w)
  obtain ⟨σ, s1, s2, s3⟩ := cl U hU
  obtain ⟨e1, e2, e3⟩ := norm_pow_bounds_and_eval_le_one_of_bq ba mo bd ap
  exact ⟨σ, s1, s2, fun a a' x y => not_dvd_of_characterValueIs (by push_cast; exact (co_sub ba.2.2.1 e1 e2 ⟨e3 _ hw', y⟩ ⟨e3 _ hw, x⟩).2) hU s3⟩
theorem not_dvd_exponent_difference (ba : Ba K E ϖ) (mo : IsModelPolynomialWithSmallRoots K E b m d β S Ψ R) (mo₁ : IsModelPolynomialWithSmallRoots K E b m d β S Ψ₁ R₁) (bd : ModelParameterBounds p E b d i k M (m / E) (1 / E)) (ap : ∀ n, ‖ϖ ^ M * B.coeff n‖ ≤ 1) (ap₁ : ∀ n, ‖ϖ ^ M * B₁.coeff n‖ ≤ 1)
    {w w' z z' : Qb p} (hw : w ∈ R) (hw' : w' ∈ R) (hz : z ∈ R₁) (hz' : z' ∈ R₁) (c2 : ∀ Y, Y ^ p - Y = B.eval w' - B.eval w - B₁.eval z' + B₁.eval z → ∃ σ ∈ Z, (∀ x ∈ R ∪ R₁, σ x = x) ∧ ‖σ Y - Y‖ = 1) :
    ∃ σ ∈ Z, (∀ x ∈ R ∪ R₁, σ x = x) ∧ ∀ a₀ a₁ a₂ a₃ : ℕ, characterValueIs σ (B.eval w') a₀ → characterValueIs σ (B.eval w) a₁ → characterValueIs σ (B₁.eval z') a₂ → characterValueIs σ (B₁.eval z) a₃ → ¬ (p : ℤ) ∣ a₀ - a₁ - (a₂ - a₃) := by
  obtain ⟨U, hU⟩ := exists_artinSchreier_root₅ (B.eval w' - B.eval w - (B₁.eval z' - B₁.eval z))
  obtain ⟨σ, s1, s2, s3⟩ := c2 U (by rw [hU]; ring)
  obtain ⟨e1, e2, e3⟩ := norm_pow_bounds_and_eval_le_one_of_bq ba mo bd ap
  obtain ⟨-, -, e4⟩ := norm_pow_bounds_and_eval_le_one_of_bq ba mo₁ bd ap₁
  exact ⟨σ, s1, s2, fun _ _ _ _ x y x' y' => not_dvd_of_characterValueIs (by
    push_cast; exact (co_sub ba.2.2.1 e1 e2 (co_sub ba.2.2.1 e1 e2 ⟨e3 _ hw', x⟩ ⟨e3 _ hw, y⟩) (co_sub ba.2.2.1 e1 e2 ⟨e4 _ hz', x'⟩ ⟨e4 _ hz, y'⟩)).2) hU s3⟩
theorem norm_coeff_zero_one_eq_one_of_mq (o : p ≠ 2) {l : ℝ} (mq : HasInverseSquareLead K ϖ β ω Ψ A i l γ) (l1 : l ≤ 1) (γ0 : 0 < γ) : ‖Ψ.coeff 0‖ = 1 ∧ ‖Ψ.coeff 1‖ = 1 := by
  obtain ⟨a1, a2, ⟨c, c0, c1, h⟩, -⟩ := mq
  have k : ∀ m : ℕ, m * l ≤ 1 → ‖NegativePowerCoeff ω 2 m‖ = 1 → ‖Ψ.coeff m‖ = 1 := fun m u v => by
    have e : ‖c * NegativePowerCoeff ω 2 m‖ = 1 := by rw [norm_mul, v, norm_eq_one_of_ne_zero_of_teichmuller c1 c0, one_mul]
    rw [← e, ← r1_add (((h m u).trans_lt (c2_r1.2 γ0)).trans_eq e.symm), add_sub_cancel]
  have t : ‖((2 : ℕ) : Qb p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes hp.out Nat.prime_two).2 o
  exact ⟨k 0 (by simp) (by simp [NegativePowerCoeff, norm_eq_one_of_ne_zero_of_teichmuller a1 a2]), k 1 (by simpa) (by simpa [NegativePowerCoeff, norm_eq_one_of_ne_zero_of_teichmuller a1 a2] using t)⟩
end ProPGrothendieck.CurveTowers.T.L
