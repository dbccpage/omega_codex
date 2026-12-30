import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
private theorem norm_add_lt_one₃ {x y : Qb p} (a : ‖x‖ < 1) (b : ‖y‖ < 1) : ‖x + y‖ < 1 := (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt a b)
private theorem norm_mul_lt_one₄ {x y : Qb p} (a : ‖x‖ ≤ 1) (b : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) a).trans_lt b
private theorem norm_eq_one_of_norm_sub_lt_one₂ {x y : Qb p} (a : ‖y‖ = 1) (b : ‖x - y‖ < 1) : ‖x‖ = 1 := by
  rw [← sub_add_cancel x y, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [a]; exact b.ne), a, max_eq_right b.le]
private theorem norm_pow_sub_pow_lt_one₄ {t s : Qb p} (a : ‖t‖ ≤ 1) (b : ‖s‖ ≤ 1) (c : ‖t - s‖ < 1) (k : ℕ) : ‖t ^ k - s ^ k‖ < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    convert norm_add_lt_one₃ (norm_mul_lt_one₄ a ih) (norm_mul_lt_one₄ (x := s ^ k) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) b) c) using 2
    ring
private theorem exists_artinSchreier_root_norm_le_one {q : ℕ} (q1 : 1 < q) {c : Qb p} (h : ‖c‖ ≤ 1) : ∃ t, ‖t‖ ≤ 1 ∧ t ^ q = t + c := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (X ^ q - (X + C c) : (Qb p)[X]) (by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_add_C, degree_X_pow]; exact_mod_cast q1), degree_X_pow]
    exact_mod_cast q1.ne_zero)
  replace ht : t ^ q = t + c := by simpa [sub_eq_zero] using ht
  refine ⟨t, le_of_not_gt fun o => ?_, ht⟩
  have := (IsUltrametricDist.norm_add_le_max t c).trans (max_le le_rfl (h.trans o.le))
  rw [← ht, norm_pow] at this
  exact this.not_gt (lt_self_pow₀ o q1)
theorem unitFrobeniusDecomposition_of : L1 → L2 → L5 → UnitFrobeniusDecomposition := by
  intro l1 l2 l5 p hp G o φ u n ⟨m, ⟨f, f0, hf⟩, _⟩ hu u1
  obtain ⟨π, π0, π1, π2, π3, π4⟩ := l2 p G o
  obtain ⟨-, r, -, -, nr⟩ := l1 p
  have nm := (nr (PadicInertiaSubgroup₂ p) (.inl (.inl rfl))).1
  obtain ⟨K, hK⟩ : ∃ K : IntermediateField ℚ_[p] (Qb p), ∀ z, IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) z ↔ z ∈ K := ⟨_, fun z => (IntermediateField.mem_fixedField_iff _ z).symm⟩
  have kφ : ∀ z ∈ K, φ z ∈ K := fun z h => (hK _).1 fun g a => by
    have := congrArg φ ((hK _).2 h (φ⁻¹ * g * φ) ⟨G.mul_mem (G.mul_mem (G.inv_mem m) a.1) m, nm.conj_mem' _ a.2 _⟩)
    rwa [← AlgEquiv.mul_apply, mul_assoc, mul_inv_cancel_left] at this
  simp only [hK] at π1 π4 hu ⊢
  have q1 : 1 < p ^ f := Nat.one_lt_pow f0.ne' hp.out.one_lt
  have pp := norm_pos_iff.2 π2
  have ds : ∀ z ∈ K, ‖z‖ < 1 → ‖z‖ ≤ ‖π‖ := fun z a b => by
    by_cases z0 : z = 0
    · simp [z0]
    obtain ⟨k, hk⟩ := π4 z z0 a
    rw [hk] at b ⊢
    simpa using zpow_le_zpow_right_of_le_one₀ pp π3.le (show 1 ≤ k from (zpow_lt_one_iff_right_of_lt_one₀ pp π3).1 b)
  have dg : ∀ t : Qb p, ‖t‖ ≤ 1 → ∃ s ∈ K, ‖s‖ ≤ 1 ∧ ‖s - t‖ < 1 ∧ ‖t ^ p ^ f - φ s‖ < 1 := fun t a => by
    obtain ⟨s, b, c, d⟩ : ∃ s ∈ K, ‖s‖ ≤ 1 ∧ ‖t - s‖ < 1 := by
      rcases a.eq_or_lt with a | a
      · obtain ⟨s, ⟨b, c⟩, -⟩ := r t a
        exact ⟨s, (hK _).1 fun g h => (mem_fixingSubgroup_iff _).1 h.2 s b, (norm_eq_one_of_norm_sub_lt_one₂ a (norm_sub_rev t s ▸ c)).le, c⟩
      · exact ⟨0, zero_mem _, by simp, by simpa using a⟩
    have := norm_add_lt_one₃ (norm_pow_sub_pow_lt_one₄ a c d (p ^ f)) ((norm_sub_rev _ _).trans_lt (hf s c))
    rw [sub_add_sub_cancel] at this
    exact ⟨s, b, c, (norm_sub_rev _ _).trans_lt d, this⟩
  have n1 : ∀ v : Qb p, ‖v‖ = 1 → ‖φ v‖ = 1 := fun v a => norm_eq_one_of_norm_sub_lt_one₂ (by rw [norm_pow, a, one_pow]) (hf v a.le)
  have key : ∀ i, ∃ v ∈ K, ‖v‖ = 1 ∧ ‖u * v - φ v‖ ≤ ‖π‖ ^ (i + 1) := fun i => by
    induction i with
    | zero =>
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.sub_pos_of_lt q1)
      have t1 : ‖t‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.sub_pos_of_lt q1).ne').1 (by rw [← norm_pow, ht, u1])
      obtain ⟨s, a, -, b, c⟩ := dg t t1.le
      refine ⟨s, a, norm_eq_one_of_norm_sub_lt_one₂ t1 b, (ds _ (sub_mem (mul_mem hu a) (kφ s a)) ?_).trans_eq (pow_one _).symm⟩
      rw [← pow_sub_one_mul q1.ne_zero, ht] at c
      convert norm_add_lt_one₃ (norm_mul_lt_one₄ u1.le b) c using 2
      ring
    | succ i ih =>
      obtain ⟨v, a, b, c⟩ := ih
      have v0 : φ v * π ^ (i + 1) ≠ 0 := mul_ne_zero (norm_ne_zero_iff.1 (by rw [n1 v b]; exact one_ne_zero)) (pow_ne_zero _ π2)
      have nv : ‖φ v * π ^ (i + 1)‖ = ‖π‖ ^ (i + 1) := by rw [norm_mul, n1 v b, one_mul, norm_pow]
      obtain ⟨w, w1, w2, w3⟩ : ∃ w ∈ K, ‖w‖ ≤ 1 ∧ u * v - φ v = w * (φ v * π ^ (i + 1)) := ⟨_, div_mem (sub_mem (mul_mem hu a) (kφ v a)) (mul_mem (kφ v a) (pow_mem π1 _)),
        by rw [norm_div, nv]; exact div_le_one_of_le₀ c (by positivity), (div_mul_cancel₀ _ v0).symm⟩
      obtain ⟨t, t1, ht⟩ := exists_artinSchreier_root_norm_le_one q1 w2
      obtain ⟨s, s1, s2, s3, s4⟩ := dg t t1
      have e : ‖s * π ^ (i + 1)‖ < 1 := norm_mul_lt_one₄ s2 (by rw [norm_pow]; exact pow_lt_one₀ pp.le π3 i.succ_ne_zero)
      refine ⟨v * (1 + s * π ^ (i + 1)), mul_mem a (add_mem (one_mem _) (mul_mem s1 (pow_mem π1 _))), by rw [norm_mul, b, one_mul]; exact norm_eq_one_of_norm_sub_lt_one₂ norm_one (by simpa using e), ?_⟩
      rw [show u * (v * (1 + s * π ^ (i + 1))) - φ (v * (1 + s * π ^ (i + 1))) = φ v * π ^ (i + 1) * (w + s - φ s + w * (s * π ^ (i + 1))) by
        simp only [map_mul, map_add, map_one, map_pow, π0 φ m]; linear_combination (1 + s * π ^ (i + 1)) * w3, norm_mul, nv, pow_succ _ (i + 1)]
      refine mul_le_mul_of_nonneg_left (ds _ (add_mem (sub_mem (add_mem w1 s1) (kφ s s1)) (mul_mem w1 (mul_mem s1 (pow_mem π1 _)))) (norm_add_lt_one₃ ?_ (norm_mul_lt_one₄ w2 e))) (by positivity)
      convert norm_add_lt_one₃ s3 s4 using 2
      rw [ht]; ring
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : Qb p) ≠ 0)) (n + 2)) π3
  obtain ⟨v, a, b, c⟩ := key i
  have v0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [b]; exact one_ne_zero)
  have v1 : φ v ≠ 0 := (map_ne_zero φ).2 v0
  obtain ⟨y, y1, -, y2⟩ := l5 p n 1 (u * v / φ v) hp.out.not_dvd_one (by
    rw [div_sub_one v1, norm_div, n1 v b, div_one]
    exact c.trans ((pow_le_pow_of_le_one pp.le π3.le i.le_succ).trans hi.le))
  exact ⟨v, y, a, (hK _).1 fun g h => y2 g ((hK _).2 (div_mem (mul_mem hu a) (kφ v a)) g h), v0, by rw [← one_mul (p ^ n), y1]; field_simp⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
