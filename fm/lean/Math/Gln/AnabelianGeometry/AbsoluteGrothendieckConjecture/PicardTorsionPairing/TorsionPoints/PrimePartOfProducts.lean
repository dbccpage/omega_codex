import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.DivisibilityTorsionPairing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.PadicBound

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ClassGroupPTorsion
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_le_one_of_isIntegral_int₄ {b : K} (h : IsIntegral ℤ b) : ‖b‖ ≤ 1 := by
  have h1 : IsIntegral (NormedField.valuation (K := K)).integer b := h.tower_top
  exact (Valuation.integer.integers (NormedField.valuation (K := K))).mem_of_integral h1

theorem exists_norm_pow_sub_one_le_norm_natCast [CharZero K] {b : K} (h : IsIntegral ℤ b) (h1 : ‖b‖ = 1) {n : ℕ} (hn : n ≠ 0) :
    ∃ j : ℕ, 1 ≤ j ∧ ‖b ^ j - 1‖ ≤ ‖(n : K)‖ := by
  let R := Algebra.adjoin ℤ {b}
  have : Module.Finite ℤ R := Algebra.finite_adjoin_simple_of_isIntegral h
  let I : Ideal R := Ideal.span {(n : R)}
  have : Finite (R ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I (by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hn)
  let β : R := ⟨b, Algebra.self_mem_adjoin_singleton ℤ b⟩
  obtain ⟨a, c, hac, e⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun m : ℕ => Ideal.Quotient.mk I (β ^ m)) fun _ => Set.mem_univ _
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 e.symm)
  have h2 : (r : K) * n = b ^ a * (b ^ (c - a) - 1) := by
    have := congrArg Subtype.val hr
    push_cast at this
    rw [this, mul_sub, ← pow_add, Nat.add_sub_cancel' hac.le, mul_one]
  have h3 := congrArg norm h2
  rw [norm_mul, norm_mul, norm_pow, h1, one_pow, one_mul] at h3
  refine ⟨c - a, by omega, h3 ▸ mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isIntegral_int₄ ?_)⟩
  exact (Algebra.IsIntegral.isIntegral (R := ℤ) r).map R.val

theorem norm_pow_sub_one_le_norm_sub_one₆ {y : K} (hy : ‖y‖ ≤ 1) (i : ℕ) : ‖y ^ i - 1‖ ≤ ‖y - 1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show y ^ (i + 1) - 1 = y * (y ^ i - 1) + (y - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans ih

theorem norm_pow_pow_sub_one_le_pow_mul (l : ℕ) {y : K} (h : ‖y - 1‖ < ‖(l : K)‖) (i : ℕ) : ‖y ^ l ^ i - 1‖ ≤ ‖(l : K)‖ ^ i * ‖y - 1‖ := by
  have hp : ‖(l : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K l
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, norm_pow_sub_one_eq_mul l _ (ih.trans_lt ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hp)).trans_lt h)), pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

theorem norm_multiset_map_prod_le_pow_card₂ (s : Multiset K) {c : ℝ} (f : K → K) (h : ∀ b ∈ s, ‖f b‖ ≤ c) : ‖(s.map f).prod‖ ≤ c ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    have h1 := h a (Multiset.mem_cons_self _ _)
    exact mul_le_mul h1 (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _) ((norm_nonneg _).trans h1)

theorem exists_forall_norm_pow_sub_one_le_norm_natCast [CharZero K] (s : Multiset K) (h : ∀ b ∈ s, IsIntegral ℤ b ∧ ‖b‖ = 1) {n : ℕ} (hn : n ≠ 0) :
    ∃ j : ℕ, 1 ≤ j ∧ ∀ b ∈ s, ‖b ^ j - 1‖ ≤ ‖(n : K)‖ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨j, j1, j2⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    obtain ⟨i, i1, i2⟩ := exists_norm_pow_sub_one_le_norm_natCast (h a (Multiset.mem_cons_self _ _)).1 (h a (Multiset.mem_cons_self _ _)).2 hn
    refine ⟨i * j, Nat.mul_pos i1 j1, fun b hb => ?_⟩
    have h1 : ∀ m : ℕ, ‖b ^ m‖ ≤ 1 := fun m => by rw [norm_pow, (h b hb).2, one_pow]
    rcases Multiset.mem_cons.1 hb with rfl | hb'
    · rw [pow_mul]; exact (norm_pow_sub_one_le_norm_sub_one₆ (h1 _) _).trans i2
    · rw [mul_comm, pow_mul]; exact (norm_pow_sub_one_le_norm_sub_one₆ (h1 _) _).trans (j2 b hb')

theorem prime_part_prod_one_sub_pow : Pad_Cut := by
  intro l hl s N h hN hs hi hh
  have hn : ∀ m : ℕ, ‖(m : PadicAlgCl l)‖ = ‖(m : ℚ_[l])‖ := fun m => by
    rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l))]
    exact PadicAlgCl.norm_extends l (m : ℚ_[l])
  have hN1 : ‖s.prod‖ = 1 := by
    rw [hs, hn, Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hl.out).2 hN
  have h1 : ∀ b ∈ s, ‖b‖ = 1 := fun b hb => by
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hb
    have h2 := norm_multiset_map_prod_le_pow_card₂ t id fun c hc => norm_le_one_of_isIntegral_int₄ (hi c (Multiset.mem_cons_of_mem hc))
    rw [Multiset.map_id, one_pow] at h2
    rw [Multiset.prod_cons, norm_mul] at hN1
    refine le_antisymm (norm_le_one_of_isIntegral_int₄ (hi b hb)) ?_
    rw [← hN1]
    exact mul_le_of_le_one_right (norm_nonneg _) h2
  obtain ⟨j₀, j1, j2⟩ := exists_forall_norm_pow_sub_one_le_norm_natCast s (fun b hb => ⟨hi b hb, h1 b hb⟩) (pow_ne_zero 2 hl.out.ne_zero)
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  have hlt : ‖((l ^ 2 : ℕ) : PadicAlgCl l)‖ < ‖(l : PadicAlgCl l)‖ := by
    rw [Nat.cast_pow, norm_pow, norm_natCast_padicAlgCl, sq]
    exact mul_lt_of_lt_one_left (inv_pos.2 (by linarith)) (inv_lt_one_of_one_lt₀ hl1)
  refine ⟨j₀, j1, fun j i hj => ?_⟩
  have h3 := norm_multiset_map_prod_le_pow_card₂ s (c := ‖(l : PadicAlgCl l)‖ ^ i) (fun b => 1 - b ^ (j₀ * j * l ^ i)) fun b hb => by
    have h4 : ‖(b ^ j₀) ^ j - 1‖ < ‖(l : PadicAlgCl l)‖ :=
      ((norm_pow_sub_one_le_norm_sub_one₆ (by rw [norm_pow, h1 b hb, one_pow]) j).trans (j2 b hb)).trans_lt hlt
    rw [norm_sub_rev, pow_mul, pow_mul]
    exact (norm_pow_pow_sub_one_le_pow_mul l h4 i).trans (mul_le_of_le_one_right (by positivity)
      (h4.le.trans (IsUltrametricDist.norm_natCast_le_one _ l)))
  rw [← hh _ (Nat.mul_pos (Nat.mul_pos j1 hj) (pow_pos hl.out.pos i)), hn, norm_natCast_padicAlgCl, ← pow_mul, mul_comm i] at h3
  have h5 := (Padic.norm_int_le_pow_iff_dvd (p := l) (h (j₀ * j * l ^ i) : ℤ) (s.card * i)).1 (by
    rw [Int.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow]; exact h3)
  exact_mod_cast h5

end AbsoluteGrothendieck.PicTorsionPairing
