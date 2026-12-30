import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.Part01
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Carrier

open Polynomial IsUltrametricDist
noncomputable section
namespace MumfordTateTateForms.LG.Sd.R
variable {p : ℕ} [hp : Fact p.Prime] {x y : ℂ_[p]}
theorem nq (x : ℚ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] x‖ = ‖x‖ := norm_algebraMap' _ x
theorem np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), nq, Padic.norm_p]
theorem p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
theorem np1 : ‖(p : ℂ_[p])‖ < 1 := np (p := p) ▸ inv_lt_one_of_one_lt₀ p1
theorem nz {c : ℤ} (h : ¬(p : ℤ) ∣ c) : ‖(c : ℂ_[p])‖ = 1 := by
  rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]), nq]
  exact (Padic.norm_int_le_one c).antisymm (not_lt.1 fun l => h (Padic.norm_intCast_lt_one_iff.1 l))
theorem norm_sub_le_max_padicComplex₅ (x y : ℂ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by simpa [sub_eq_add_neg] using norm_add_le_max x (-y)
theorem near (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have := norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this
theorem mle {x y : ℂ_[p]} {r : ℝ} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ r) : ‖x * y‖ ≤ r :=
  norm_mul x y ▸ (mul_le_of_le_one_left (norm_nonneg _) a).trans b
theorem ple (a : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := norm_pow x n ▸ pow_le_one₀ (norm_nonneg _) a
theorem ev_le (h : ‖x‖ ≤ 1) (P : ℤ[X]) : ‖aeval x P‖ ≤ 1 := by
  rw [aeval_eq_sum_range]
  exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
    rw [zsmul_eq_mul]; exact mle (norm_intCast_le_one _ _) (ple h i)
theorem good_point_of_norm_sub_lt_one (g : Gd y) (h : ‖x - y‖ < 1) : Gd x :=
  ⟨(near (g.1 ▸ h)).trans g.1, (near (by rw [g.2]; simpa using h)).trans g.2⟩
theorem pow_near (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  rw [← Commute.geom_sum₂_mul (.all _ _)]
  exact mle (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => mle (ple a _) (ple b _)) le_rfl

theorem dvd_of_small (P : ℤ[X]) (h : ∀ x : ℂ_[p], Gd x → ‖aeval x P‖ < 1) : C (p : ℤ) ∣ P := by
  have k : ∀ P : ℤ[X], P.map (Int.castRingHom (ZMod p)) = 0 → C (p : ℤ) ∣ P := fun P e =>
    (C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using congrArg (coeff · i) e)
  by_contra n
  have n0 := mt (k P) n
  obtain ⟨M, e, -, m⟩ := lifts_and_degree_eq_and_monic (f := Int.castRingHom (ZMod p))
    ((mem_lifts _).2 (map_surjective _ (ZMod.ringHom_surjective _) _)) (monic_mul_leadingCoeff_inv n0)
  obtain ⟨c, hc⟩ := ZMod.intCast_surjective (P.map (Int.castRingHom (ZMod p))).leadingCoeff
  have c0 := leadingCoeff_ne_zero.2 n0
  obtain ⟨H, hH⟩ := k (P - C c * M) (by
    rw [Polynomial.map_sub, Polynomial.map_mul, e, map_C, eq_intCast, hc, mul_left_comm, ← C_mul, mul_inv_cancel₀ c0]; simp)
  have m1 : (X * ((X - C 1) * M)).Monic := monic_X.mul ((monic_X_sub_C _).mul m)
  have d1 : 0 < (X * ((X - C 1) * M)).degree := natDegree_pos_iff_degree_pos.1 (by rw [natDegree_X_mul ((monic_X_sub_C _).mul m).ne_zero]; omega)
  have d2 : (1 : ℤ[X]).degree < (X * ((X - C 1) * M)).degree := by rwa [degree_one]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ_[p] (X * ((X - C 1) * M) - 1) (by rw [degree_sub_eq_left_of_degree_lt d2]; exact d1.ne')
  have x1 : ‖x‖ ≤ 1 := int_norm (R := ℤ) (.id _) (fun r => by simpa using norm_intCast_le_one ℂ_[p] r) ⟨_, m1.sub_of_left d2, hx⟩
  have x2 : ‖x - 1‖ ≤ 1 := (norm_sub_le_max_padicComplex₅ _ _).trans (by simp [x1])
  have x3 := ev_le x1 M
  simp only [map_sub, map_mul, aeval_X, map_one, sub_eq_zero] at hx
  have := congrArg norm hx
  rw [norm_mul, norm_mul, norm_one] at this
  have a := norm_nonneg x
  have b := norm_nonneg (x - 1)
  have c' := norm_nonneg (aeval x M)
  have e1 : ‖x‖ = 1 := by nlinarith [mul_le_one₀ x2 c' x3]
  rw [e1, one_mul] at this
  have e2 : ‖x - 1‖ = 1 := by nlinarith
  rw [e2, one_mul] at this
  have e3 : ‖aeval x (C c * M)‖ = 1 := by
    rw [map_mul, norm_mul, this, aeval_C, eq_intCast, nz (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hc ▸ c0)), one_mul]
  refine (h x ⟨e1, e2⟩).ne ((near ?_).trans e3)
  rw [e3, ← map_sub, hH, map_mul, mul_comm]
  exact (mle (ev_le x1 H) le_rfl).trans_lt (by simpa using np1 (p := p))
theorem clear (f : ℂ_[p] → ℂ_[p]) (D : ℕ) (h : ∀ x, Gd x → ‖f x‖ ≤ 1) : ∀ (n : ℕ) (d : ℤ) (P : ℤ[X]), d.natAbs = n → d ≠ 0 → P.natDegree ≤ D →
    (∀ x, Gd x → aeval x P = d * f x) → ∃ (d : ℤ) (P : ℤ[X]), ¬(p : ℤ) ∣ d ∧ P.natDegree ≤ D ∧ ∀ x, Gd x → aeval x P = d * f x := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d P e d0 l v
  by_cases k : (p : ℤ) ∣ d
  · obtain ⟨d, rfl⟩ := k
    obtain ⟨P, rfl⟩ := dvd_of_small (p := p) P fun x g => by
      rw [v x g]; push_cast; rw [mul_assoc, mul_comm]
      exact (mle (mle (norm_intCast_le_one _ _) (h x g)) le_rfl).trans_lt np1
    have p0 : (p : ℤ) ≠ 0 := left_ne_zero_of_mul d0
    have d1 := right_ne_zero_of_mul d0
    refine ih d.natAbs ?_ d P rfl d1 (by rwa [natDegree_C_mul p0] at l) fun x g => mul_left_cancel₀ (a := (p : ℂ_[p])) (by exact_mod_cast p0) ?_
    · rw [← e, Int.natAbs_mul, Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.2 d1) hp.out.one_lt
    · simpa [mul_assoc] using v x g
  · exact ⟨d, P, k, l, v⟩

theorem alg_le {t : ℂ} (h : IsAlgebraic ℚ t) : ∃ C : ℕ, ∀ (q : ℕ) [Fact q.Prime] (j : ℂ →+* ℂ_[q]), C ≤ q → ‖j t‖ ≤ 1 := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine ⟨d.natAbs + 1, fun q _ j l => ?_⟩
  have := int_norm j (fun r => by simpa using norm_intCast_le_one ℂ_[q] r) i
  rwa [zsmul_eq_mul, map_mul, map_intCast, norm_mul, nz fun k => by have := Int.natAbs_le_of_dvd_ne_zero k d0; omega, one_mul] at this
theorem alg_one {t : ℂ} (h : IsAlgebraic ℚ t) (t0 : t ≠ 0) : ∃ C : ℕ, ∀ (q : ℕ) [Fact q.Prime] (j : ℂ →+* ℂ_[q]), C ≤ q → ‖j t‖ = 1 := by
  obtain ⟨C, a⟩ := alg_le h
  obtain ⟨C', b⟩ := alg_le h.inv
  refine ⟨C + C', fun q _ j l => (a q j (by omega)).antisymm ?_⟩
  have := b q j (by omega)
  rwa [map_inv₀, norm_inv, inv_le_one₀ (by simpa using t0)] at this
theorem good_parameter_of_isAlgebraic_large_prime {t : ℂ} (h : IsAlgebraic ℚ t) (t0 : t ≠ 0 ∧ t ≠ 1) : ∃ C : ℕ, ∀ (q : ℕ) [Fact q.Prime] (j : ℂ →+* ℂ_[q]), C ≤ q → Gd (j t) := by
  obtain ⟨C, a⟩ := alg_one h t0.1
  obtain ⟨C', b⟩ := alg_one (h.sub isAlgebraic_one) (sub_ne_zero.2 t0.2)
  exact ⟨C + C', fun q _ j l => ⟨a q j (by omega), by simpa using b q j (by omega)⟩⟩

theorem prod_near {I : Type} (s : Finset I) (a b : I → ℂ_[p]) {ε : ℝ} (e : 0 ≤ ε) (h : ∀ i, ‖a i‖ ≤ 1 ∧ ‖b i‖ ≤ 1 ∧ ‖a i - b i‖ ≤ ε) :
    ‖∏ i ∈ s, b i‖ ≤ 1 ∧ ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using e
  | insert i s n ih =>
    rw [Finset.prod_insert n, Finset.prod_insert n]
    refine ⟨mle (h i).2.1 ih.1, ?_⟩
    rw [show ∀ u v : ℂ_[p], a i * u - b i * v = a i * (u - v) + v * (a i - b i) by intros; ring]
    exact (norm_add_le_max _ _).trans (max_le (mle (h i).1 ih.2) (mle ih.1 (h i).2.2))
theorem norm_tensorPower_sub_le {k : ℕ} (A B : M2 ℂ_[p]) {ε : ℝ} (e : 0 ≤ ε) (h : ∀ a b, ‖A a b‖ ≤ 1 ∧ ‖B a b‖ ≤ 1 ∧ ‖A a b - B a b‖ ≤ ε) (v : TensorCoordinates₂ 1 k ℂ_[p]) :
    ‖tp A v - tp B v‖ ≤ ε * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => by
  simp only [tp, slotwiseTensorAction, Pi.sub_apply, ← Finset.sum_sub_distrib, ← sub_mul]
  exact norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
    rw [norm_mul]; exact mul_le_mul (prod_near _ _ _ e fun i => h _ _).2 (norm_le_pi_norm v b) (norm_nonneg _) e
variable {S S' : Type} [CommRing S] [CommRing S'] {k : ℕ}
theorem tensor_power_action_mul₂ (A B : M2 S) (v : TensorCoordinates₂ 1 k S) : tp (A * B) v = tp A (tp B v) := tensorPower_mul₃ A B v
theorem tensor_power_action_smul (A : M2 S) (c : S) (v : TensorCoordinates₂ 1 k S) : tp A (c • v) = c • tp A v := tensorProdAction_smul _ v c
theorem tensorPower_smul_matrix₂ (A : M2 S) (c : S) (v : TensorCoordinates₂ 1 k S) : tp (c • A) v = c ^ (2 * k) • tp A v := slotwisePower_smul (fun _ => A) v c
theorem tensor_power_action_one₂ (v : TensorCoordinates₂ 1 k S) : tp 1 v = v := tensorProdAction_one v
theorem tensor_power_action_map (f : S →+* S') (A : M2 S) (v : TensorCoordinates₂ 1 k S) : f ∘ tp A v = tp (A.map f) (f ∘ v) := tensorProdAction_map (fun _ => A) v f
def ad {S : Type} [Neg S] (A : Matrix (Fin 2) (Fin 2) S) : Matrix (Fin 2) (Fin 2) S := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
theorem ad_mul (A : Matrix (Fin 2) (Fin 2) S) : ad A * A = A.det • 1 ∧ A * ad A = A.det • 1 := by
  rw [ad, ← Matrix.adjugate_fin_two]; exact ⟨A.adjugate_mul, A.mul_adjugate⟩
theorem flip {m : ℕ} (T φ : Matrix (Fin 2) (Fin 2) ℂ_[p]) (δ : ℂ_[p]) (u w : TensorCoordinates₂ 1 k ℂ_[p]) (d : T.det = p) (e : tp T u = (p : ℂ_[p]) ^ k • w) (hδ : ‖δ‖ = 1)
    (h : ∀ a b, ‖φ a b‖ ≤ 1 ∧ ‖φ a b - δ * T a b‖ ≤ ((p : ℝ) ^ (m + 2))⁻¹) :
    (∃ ψ : M2 ℂ_[p], (∀ s t, ‖ψ s t‖ ≤ 1) ∧ ψ * ad φ = (p : ℂ_[p]) • 1) ∧ ‖tp (δ⁻¹ • ad φ) w - (p : ℂ_[p]) ^ k • u‖ ≤ ‖w‖ / p ^ m := by
  have q := p1 (p := p)
  have p0 : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have δ0 : δ ≠ 0 := by rintro rfl; simp at hδ
  have l1 : ((p : ℝ) ^ (m + 2))⁻¹ < (p : ℝ)⁻¹ := inv_strictAnti₀ (by positivity) (lt_self_pow₀ q (by omega))
  have l2 : ((p : ℝ) ^ (m + 2))⁻¹ ≤ ((p : ℝ) ^ m)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ q.le (by omega))
  have t : ∀ a b, ‖δ * T a b‖ ≤ 1 := fun a b => by
    simpa using (norm_sub_le_max_padicComplex₅ (φ a b) (φ a b - δ * T a b)).trans (max_le (h a b).1 ((h a b).2.trans (l1.le.trans (inv_le_one_of_one_le₀ q.le))))
  have n : ‖δ ^ 2 * p‖ = (p : ℝ)⁻¹ := by rw [norm_mul, norm_pow, hδ, np]; simp
  have dφ : ‖φ.det‖ = (p : ℝ)⁻¹ := n ▸ near (by
    rw [n, ← d, Matrix.det_fin_two, Matrix.det_fin_two, show φ 0 0 * φ 1 1 - φ 0 1 * φ 1 0 - δ ^ 2 * (T 0 0 * T 1 1 - T 0 1 * T 1 0) =
      φ 0 0 * (φ 1 1 - δ * T 1 1) + δ * T 1 1 * (φ 0 0 - δ * T 0 0) - (φ 0 1 * (φ 1 0 - δ * T 1 0) + δ * T 1 0 * (φ 0 1 - δ * T 0 1)) by ring]
    refine lt_of_le_of_lt ((norm_sub_le_max_padicComplex₅ _ _).trans (max_le ?_ ?_)) l1 <;>
      exact (norm_add_le_max _ _).trans (max_le (mle (h _ _).1 (h _ _).2) (mle (t _ _) (h _ _).2)))
  have d0 : φ.det ≠ 0 := by rw [← norm_ne_zero_iff, dφ]; positivity
  refine ⟨⟨(p / φ.det) • φ, fun s t => mle (by rw [norm_div, np, dφ, div_self (by positivity)]) (h s t).1, ?_⟩, ?_⟩
  · rw [Matrix.smul_mul, (ad_mul φ).2, smul_smul, div_mul_cancel₀ _ d0]
  · have : tp (ad T) w = (p : ℂ_[p]) ^ k • u := smul_right_injective _ (pow_ne_zero k p0) (by
      simp only
      rw [← tensor_power_action_smul, ← e, ← tensor_power_action_mul₂, (ad_mul T).1, tensorPower_smul_matrix₂, tensor_power_action_one₂, d, smul_smul, ← pow_add, ← two_mul k])
    rw [← this, div_eq_inv_mul]
    have z : ∀ a b, ‖δ⁻¹ * φ a b‖ ≤ 1 ∧ ‖T a b‖ ≤ 1 ∧ ‖δ⁻¹ * φ a b - T a b‖ ≤ ((p : ℝ) ^ m)⁻¹ := fun a b =>
      ⟨mle (by simp [hδ]) (h a b).1, by simpa [hδ] using t a b, by
        rw [show δ⁻¹ * φ a b - T a b = δ⁻¹ * (φ a b - δ * T a b) by field_simp]; exact mle (by simp [hδ]) ((h a b).2.trans l2)⟩
    have z' : ∀ a b, ‖δ⁻¹ * -φ a b‖ ≤ 1 ∧ ‖-T a b‖ ≤ 1 ∧ ‖δ⁻¹ * -φ a b - -T a b‖ ≤ ((p : ℝ) ^ m)⁻¹ := fun a b => by
      rw [mul_neg, ← neg_sub', norm_neg, norm_neg, norm_neg]; exact z a b
    refine norm_tensorPower_sub_le _ _ (by positivity) (fun a b => ?_) w
    fin_cases a <;> fin_cases b
    exacts [z 1 1, z' 0 1, z' 1 0, z 0 0]

end MumfordTateTateForms.LG.Sd.R
