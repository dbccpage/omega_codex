import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FourthRootReduction

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients.H
open Polynomial IntermediateField
theorem irreducible_X_pow_four_sub_C {F : Type} [Field F] {a : F} (h : ∀ b, b ^ 2 ≠ a) (h' : ∀ b, -4 * b ^ 4 ≠ a) : Irreducible (X ^ 4 - C a) := by
  refine X_pow_mul_sub_C_irreducible (n := 2) (m := 2) (X_pow_sub_C_irreducible_of_prime Nat.prime_two h) fun E _ _ x m => X_pow_sub_C_irreducible_of_prime Nat.prime_two fun y e => ?_
  have i : IsIntegral F x := by_contra fun n => X_pow_sub_C_ne_zero two_pos a (m ▸ minpoly.eq_zero n)
  obtain ⟨f, d, rfl⟩ := (adjoin.powerBasis i).exists_eq_aeval y
  rw [adjoin.powerBasis_dim, m, natDegree_X_pow_sub_C] at d
  rw [eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 d)] at e
  generalize f.coeff 1 = t, f.coeff 0 = s at e
  have e : (algebraMap F E t * x + algebraMap F E s) ^ 2 = x := by simpa using congrArg Subtype.val e
  have x2 : x ^ 2 = algebraMap F E a := by simpa [m, sub_eq_zero] using minpoly.aeval F x
  have k : algebraMap F E (1 - 2 * s * t) * x = algebraMap F E (s ^ 2 + a * t ^ 2) := by
    simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat]
    linear_combination -e + algebraMap F E t ^ 2 * x2
  by_cases z : 1 - 2 * s * t = 0
  · rw [z, map_zero, zero_mul, eq_comm, map_eq_zero] at k
    exact h' s (by linear_combination -4 * s ^ 2 * k - a * (1 + 2 * s * t) * z)
  · refine h ((s ^ 2 + a * t ^ 2) / (1 - 2 * s * t)) ((algebraMap F E).injective ?_)
    rw [map_pow, map_div₀, ← k, mul_div_cancel_left₀ _ ((_root_.map_ne_zero _).2 z), x2]
theorem not_dvd_finrank_of_adjoin_fourth_roots {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {p : ℕ} [hp : Fact p.Prime] (p2 : p ≠ 2) {c : K} {S : Set L}
    (a : Algebra.adjoin K S = ⊤) (h : ∀ x ∈ S, x ^ 4 = algebraMap K L c) : ¬ p ∣ Module.finrank K L := fun d => by
  obtain ⟨σ, o⟩ := exists_prime_orderOf_dvd_card' (G := L ≃ₐ[K] L) p (by rwa [IsGalois.card_aut_eq_finrank])
  have f : ∀ η : L, η ^ 4 = 1 → (σ ^ 2) η = η := fun η e => by
    have : (η - 1) * (η + 1) * (η ^ 2 + 1) = 0 := by linear_combination e
    rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg] at this
    rcases this with (rfl | rfl) | w
    · simp
    · simp
    · have : σ η ^ 2 = η ^ 2 := by rw [← map_pow, w]; simp
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with u | u <;> simp [sq, u]
  have : σ ^ (2 * 4) = 1 := AlgEquiv.coe_algHom_injective (AlgHom.ext_of_adjoin_eq_top a fun x m => by
    rcases eq_or_ne x 0 with rfl | n
    · simp
    generalize σ ^ (2 * 4) = ρ, (pow_mul σ 2 4) = w
    generalize σ ^ 2 = τ at f w
    have e : (τ x / x) ^ 4 = 1 := by rw [div_pow, ← map_pow, h x m, τ.commutes, ← h x m, div_self (pow_ne_zero _ n)]
    have u : τ x = τ x / x * x := (div_mul_cancel₀ _ n).symm
    have g := f _ e
    generalize τ x / x = η at e u g
    change ρ x = x
    simp only [w, pow_succ, pow_zero, one_mul, AlgEquiv.mul_apply, u, map_mul, g]
    linear_combination x * e)
  exact p2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow (n := 3) (o ▸ orderOf_dvd_of_pow_eq_one this)))
theorem dvd_of_norm_pow_eq_norm_uniformizer_pow {K : Type} [NormedField K] {z : K} (z0 : z ≠ 0) (z1 : ‖z‖ < 1) (m : ∀ t : K, ‖t‖ < 1 → ‖t‖ ≤ ‖z‖) {t : K} {a b : ℕ} (a0 : a ≠ 0) (h : ‖t‖ ^ a = ‖z‖ ^ b) : a ∣ b := by
  have p := norm_pos_iff.2 z0
  refine Nat.dvd_of_mod_eq_zero (by_contra fun n => ?_)
  have e : ‖t / z ^ (b / a)‖ ^ a = ‖z‖ ^ (b % a) := by
    rw [norm_div, div_pow, h, norm_pow, ← pow_mul, div_eq_iff (by positivity), ← pow_add, Nat.mod_add_div']
  have := m _ ((pow_lt_one_iff_of_nonneg (norm_nonneg _) a0).1 (e ▸ pow_lt_one₀ p.le z1 n))
  exact ((pow_le_pow_left₀ (norm_nonneg _) this a).trans_lt (pow_lt_pow_right_of_lt_one₀ p z1 (Nat.mod_lt _ (Nat.pos_of_ne_zero a0)))).ne e
section
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem norm_add_le_of_norm_le {a b : K} {r : ℝ} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a + b‖ ≤ r := (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)
theorem norm_add_lt_of_norm_lt {a b : K} {r : ℝ} (h : ‖a‖ < r) (k : ‖b‖ < r) : ‖a + b‖ < r := (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt h k)
theorem norm_add_eq_left_of_norm_lt₂ {a b : K} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]
theorem eq_one_of_pow_two_pow_eq_one_of_norm_sub_one_lt (h2 : ‖(2 : K)‖ = 1) (n : ℕ) : ∀ z : K, z ^ 2 ^ n = 1 → ‖z - 1‖ < 1 → z = 1 := by
  induction n with
  | zero => exact fun z e _ => by simpa using e
  | succ n i =>
    intro z e l
    have a : ‖2 + (z - 1)‖ = 1 := (norm_add_eq_left_of_norm_lt₂ (h2 ▸ l)).trans h2
    have := i (z ^ 2) (by rw [← pow_mul, ← pow_succ', e]) (by rwa [show z ^ 2 - 1 = (2 + (z - 1)) * (z - 1) by ring, norm_mul, a, one_mul])
    refine (sq_eq_one_iff.1 this).resolve_right ?_
    rintro rfl
    norm_num at a
theorem exists_norm_eq_one_not_square [ProperSpace K] (h2 : ‖(2 : K)‖ = 1) : ∃ u : K, ‖u‖ = 1 ∧ ∀ z, z ^ 2 ≠ u := by
  let S : Set K := {z | ∃ n, z ^ 2 ^ n = 1}
  have hS : ∀ z ∈ S, ‖z‖ = 1 := fun z ⟨n, hn⟩ => norm_eq_one_of_pow_eq_one_of_ne_zero (by positivity) hn
  obtain ⟨t, -, ht, hc⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : K) 1) one_pos
  have hf : S.Finite := by
    refine (ht.biUnion (t := fun x => S ∩ Metric.ball x 1) fun x _ => Set.Subsingleton.finite ?_).subset fun z hz => ?_
    · rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
      have hb0 : b ≠ 0 := by intro h; simpa [h] using hS b hb
      have hd : ‖a - b‖ < 1 := by
        rw [← dist_eq_norm]
        exact (IsUltrametricDist.dist_triangle_max a x b).trans_lt (max_lt ha' (Metric.mem_ball'.1 hb'))
      have hb1 := hS b hb
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      refine (div_eq_one_iff_eq hb0).1 (eq_one_of_pow_two_pow_eq_one_of_norm_sub_one_lt h2 (m + n) _ ?_ ?_)
      · rw [div_pow, pow_add, pow_mul, hm, mul_comm, pow_mul b, hn]; simp
      · rwa [div_sub_one hb0, norm_div, hb1, div_one]
    · have := hc (show z ∈ Metric.closedBall (0 : K) 1 by simpa using (hS z hz).le)
      simp only [Set.mem_iUnion] at this ⊢
      obtain ⟨x, hx, hx'⟩ := this
      exact ⟨x, hx, hz, hx'⟩
  haveI : Finite S := hf
  by_contra hc
  push Not at hc
  let f : S → S := fun z => ⟨z.1 ^ 2, by obtain ⟨n, hn⟩ := z.2; exact ⟨n, by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]⟩⟩
  have hs : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨z, hz⟩ := hc u (hS u hu)
    obtain ⟨n, hn⟩ := hu
    exact ⟨⟨z, n + 1, by rw [pow_succ', pow_mul, hz, hn]⟩, Subtype.ext hz⟩
  have : (-1 : K) = 1 := congrArg Subtype.val (Finite.injective_iff_surjective.2 hs (a₁ := ⟨-1, 1, by simp⟩) (a₂ := ⟨1, 0, by simp⟩) (Subtype.ext (by simp [f])))
  rw [show (2 : K) = 0 by linear_combination -this] at h2
  simp at h2
def oneUnitProductSecondOrder (ρ : ℝ) (P S Q : K) : Prop := ‖S‖ ≤ ρ ∧ ‖Q‖ ≤ ρ ^ 2 ∧ ‖2 * (P - 1) - (-2 * S + S ^ 2 - Q)‖ ≤ ρ ^ 3
theorem oneUnitProductSecondOrder_mul_pow {ρ : ℝ} (r : ρ ≤ 1) {x P S Q : K} (h : ‖x‖ ≤ ρ) (t : oneUnitProductSecondOrder ρ P S Q) (n : ℕ) : oneUnitProductSecondOrder ρ (P * (1 - x) ^ n) (S + n * x) (Q + n * x ^ 2) := by
  induction n with
  | zero => simpa using t
  | succ n i =>
    rw [pow_succ, ← mul_assoc, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← add_assoc]
    generalize P * (1 - x) ^ n = P, S + n * x = S, Q + n * x ^ 2 = Q at i
    obtain ⟨a, b, c⟩ := i
    have r0 := (norm_nonneg _).trans h
    refine ⟨norm_add_le_of_norm_le a h, norm_add_le_of_norm_le b (by rw [norm_pow]; gcongr), ?_⟩
    rw [show 2 * (P * (1 - x) - 1) - (-2 * (S + x) + (S + x) ^ 2 - (Q + x ^ 2)) = (2 * (P - 1) - (-2 * S + S ^ 2 - Q)) * (1 + -x) + (Q + -S ^ 2) * x by ring]
    refine norm_add_le_of_norm_le ?_ ?_ <;> rw [norm_mul]
    · exact (mul_le_of_le_one_right (norm_nonneg _) (norm_add_le_of_norm_le norm_one.le (by rw [norm_neg]; exact h.trans r))).trans c
    · rw [pow_succ ρ 2]
      exact mul_le_mul (norm_add_le_of_norm_le b (by rw [norm_neg, norm_pow]; gcongr)) h (norm_nonneg _) (by positivity)
theorem norm_sub_one_pow_eq_of_norm_pow_sub_one {p : ℕ} (hp : p.Prime) {y : K} {r : ℝ} (r1 : r ≤ 1) (l : ‖(p : K)‖ < r) (h : ‖y ^ p - 1‖ = r) : ‖y - 1‖ ^ p = r := by
  have a : ‖y‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 (by simpa using norm_add_le_of_norm_le (h.le.trans r1) (norm_one (α := K)).le)
  let O := (NormedField.valuation (K := K)).integer
  obtain ⟨s, e⟩ := exists_add_pow_prime_eq hp (⟨y, a⟩ : O) (-1)
  obtain ⟨u, e'⟩ := exists_add_pow_prime_eq hp (1 : O) (-1)
  have : (y - 1) ^ p = y ^ p - 1 + p * (u - ⟨y, a⟩ * s : O).1 := by
    have e := congrArg Subtype.val e
    have e' := congrArg Subtype.val e'
    push_cast at e e' ⊢
    rw [add_neg_cancel, zero_pow hp.ne_zero, one_pow] at e'
    rw [sub_eq_add_neg y]
    linear_combination e - e'
  rw [← norm_pow, this, norm_add_eq_left_of_norm_lt₂, h]
  rw [h, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (u - ⟨y, a⟩ * s : O).2).trans_lt l
end
end ProPGrothendieck.ForallProSigmaSurfaceQuotients.H
