import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.Strips

noncomputable section
namespace FiniteCoverTheory.Cost.Exchange
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory Set Real Probes Probes.Layers

theorem exists_multiple {d y : ℝ} (p : 0 < d) (q : 0 < y) : ∃ n : ℕ, 0 < n ∧ y ≤ d * n ∧ d * n ≤ y + d :=
  ⟨⌈y / d⌉₊, by positivity, (div_le_iff₀' p).1 (Nat.le_ceil _), by
    have := (Nat.ceil_lt_add_one (div_pos q p).le).le
    rw [← sub_le_iff_le_add, le_div_iff₀ p] at this; linarith⟩

theorem exists_numbers {C : ℝ} (p : 1 ≤ C) : ∃ k : ℕ, 0 < k ∧ ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ ℓ ∈ Icc ε (1 / 2), ∃ (n N : ℕ) (η : ℝ), 0 < n ∧ 0 < N ∧ 0 < η ∧
    N * η = ℓ ∧ ε ^ k ≤ η ^ 6 ∧ (2 * ε⁻¹ ^ 2 + 2) / n + 4 * n ^ 3 * (C * η) ≤ ε ∧ 3 * n ^ 2 * (C * η) ≤ ε ∧ n * η ≤ 1 ∧ C * η ≤ ε ∧ η ≤ ε := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (4 * 729 * C) one_lt_two
  refine ⟨(c + 12) * 6, by omega, fun ε ⟨pε, uε⟩ ℓ l => ?_⟩
  have one k : ε ^ k ≤ 1 := pow_le_one₀ pε.le (by linarith)
  obtain ⟨n, pn, ln, un⟩ := exists_multiple (pow_pos pε 3) (by norm_num : (0 : ℝ) < 8)
  obtain ⟨N, pN, lN, uN⟩ := exists_multiple (pow_pos pε 10) (pow_pos two_pos c)
  obtain ⟨η, pη, rfl⟩ : ∃ η > 0, N * η = ℓ := ⟨ℓ / N, div_pos (pε.trans_le l.1) (by positivity), by field_simp⟩
  have n1 := (Nat.one_le_cast (α := ℝ)).2 pn
  have main : 4 * n ^ 3 * (C * η) ≤ ε / 2 := le_of_mul_le_mul_left (a := ε ^ 9) (calc
    _ = 4 * (ε ^ 3 * n) ^ 3 * C * η := by ring
    _ ≤ 4 * 9 ^ 3 * C * η := by gcongr; linarith [one 3]
    _ ≤ ε ^ 10 * N * η := by gcongr ?_ * _; linarith
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left l.2 (pow_pos pε 10).le]) (by positivity)
  have sq : 3 * n ^ 2 * (C * η) ≤ ε := le_trans (b := 4 * n ^ 3 * (C * η)) (by gcongr <;> first | exact n1 | norm_num) (by linarith)
  have lη := le_mul_of_one_le_left pη.le p
  have n2 : (n : ℝ) ≤ 3 * n ^ 2 := by nlinarith
  have small : C * η ≤ ε := (le_mul_of_one_le_left (by positivity) (n1.trans n2)).trans sq
  refine ⟨n, N, η, pn, pN, pη, rfl, ?_, ?_, sq, (mul_le_mul n2 lη pη.le (by positivity)).trans (by linarith), small, by linarith⟩
  · rw [pow_mul]; gcongr
    have : ε ^ c * 2 ^ c ≤ 1 := mul_pow ε 2 c ▸ pow_le_one₀ (by positivity) (by linarith)
    have : ε ^ c * (ε ^ 10 * N) ≤ 2 := (mul_le_mul_of_nonneg_left uN (by positivity)).trans (by linarith [one (c + 10), pow_add ε c 10])
    refine le_of_mul_le_mul_left (le_trans ?_ l.1) (Nat.cast_pos.2 pN)
    rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ε)]
  · have : (2 * ε⁻¹ ^ 2 + 2) / n ≤ ε / 2 := by field_simp; linarith [one 2]
    linarith

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z)

theorem once : ∃ k : ℕ, 0 < k ∧ ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ ℓ ∈ Icc ε (1 / 2), ∀ ⦃ι : Type⦄ [Fintype ι] ⦃U : ι → Set Z⦄ ⦃A : ι → L.Sub Unit⦄ ⦃b⦄ ⦃w₁ w : ℕ⦄
    ⦃R h : ℝ⦄, IsPartition 1 .univ U → (∀ i, Value P true (1 / 2) (A i)) → 0 < w₁ → 1 ≤ R → 0 < h → w₁ * R * h ≤ ε ^ k * w →
      NearBoundedHeightSubbundle R (ε ^ k / w₁) (cellwiseSubspace P b w₁ U A (strip 1 0 ℓ)) → ∀ ξ, NearBoundedHeightSubbundle (2 * (h * exp ξ)) (ε * (h * ℓ) / w)
        (cellwiseSubspace P (!b) w (mirror (ξ + ℓ) ⁻¹' U ·) (fun i => turned P b h (ξ + ℓ) (A i)) (strip h ξ ℓ)) := by
  obtain ⟨C, pC, steps⟩ := exists_steps P
  obtain ⟨k, pk, num⟩ := exists_numbers pC
  refine ⟨k, pk, fun ε hε ℓ l ι _ U A b w₁ w R h c val n₁ lR p big near ξ => ?_⟩
  obtain ⟨_, N, η, -, pN, pη, e, lη, -, -, -, small, uη⟩ := num ε hε ℓ l
  have le {j} (l : j ≤ 6) : ε ^ k ≤ η ^ j := lη.trans (pow_le_pow_of_le_one pη.le (by linarith [hε.2]) l)
  have big : w₁ * R * h ≤ η ^ 2 * w := big.trans (by gcongr ?_ * _; exact le (by omega))
  have hw := (le_mul_of_one_le_left p.le (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 n₁) lR)).trans big
  obtain ⟨Good, -, -, bound, ex⟩ := steps ξ pN pη e l.2 p hw
  obtain ⟨X, g, d⟩ := ex c val n₁ lR big (near.mono le_rfl (by gcongr ?_ / _; exact le (by omega)))
  obtain ⟨bd, sub, hX⟩ := bound _ _ g
  have pℓ := hε.1.trans_le l.1
  have hw : h ≤ w := hw.trans (mul_le_of_le_one_left w.cast_nonneg (pow_le_one₀ pη.le (by linarith [hε.2])))
  have co := jetCorank_anti sub
  rw [(P.fibred (open_strip p.le ξ ℓ) (by rw [mass_strip pℓ.le]; nlinarith [l.2])).jetCorank_eq_mass_div₂, mass_strip pℓ.le, le_div_iff₀' (p.trans_le hw)] at co
  refine ⟨X, bd, hX.trans ?_, by rw [dist_comm, le_div_iff₀' (p.trans_le hw)]; exact d.trans (by gcongr)⟩
  have := jetCorank_nonneg X
  rw [exp_add, Nat.cast_one]
  calc
    _ ≤ exp ξ * 2 * (h * (1 / 2) + 1 * 1 * (h * (1 / 2))) := by
      gcongr _ * ?_ * (?_ + _ * ?_ * (_ * ?_))
      exacts [by linarith [exp_le_two_mul pℓ.le l.2, l.2], co.trans (by gcongr; exact l.2), by linarith [hε.2], l.2]
    _ = _ := by ring

theorem twice : ∃ k : ℕ, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ ℓ ∈ Icc ε (1 / 2), ∀ ⦃ι : Type⦄ [Fintype ι] ⦃U : ι → Set Z⦄ ⦃A : ι → L.Sub Unit⦄ ⦃w₁ w : ℕ⦄
    ⦃R h : ℝ⦄, IsPartition 1 .univ U → (∀ i, Value P true (1 / 2) (A i)) → 0 < w₁ → 1 ≤ R → 0 < h → h * ℓ < w →
      NearBoundedHeightSubbundle R (ε ^ k / w₁) (cellwiseSubspace P false w₁ U A (strip 1 0 ℓ)) → ∀ ξ, NearBoundedHeightSubbundle (12 * w₁ * R / ε ^ k * (h * exp ξ)) (ε * (h * ℓ) / w)
        (cellwiseSubspace P false w (fun i => (· * Z.real (-ξ)) ⁻¹' U i) (fun i => P.c.tr (Z.real (ξ + ℓ + log h)) (A i)) (strip h ξ ℓ)) := by
  obtain ⟨k, pk, once⟩ := once P
  refine ⟨k * (k + 2), fun ε hε ℓ l ι _ U A w₁ w R h c val n₁ lR p m near ξ => ?_⟩
  have second := once ε hε ℓ l (ι := ι)
  have pδ := pow_pos hε.1 k
  have uδ := pow_le_of_le_one hε.1.le (by linarith [hε.2]) pk.ne'
  rw [pow_mul] at near ⊢
  generalize ε ^ k = δ at *
  have δ1 : δ ≤ 1 := by linarith [hε.2]
  have pℓ := hε.1.trans_le l.1
  have pw := (mul_pos p pℓ).trans m
  have wR : 1 ≤ w₁ * R := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 n₁) lR
  obtain ⟨w₂, n₂, l₂, u₂⟩ := exists_multiple (pow_pos pδ k) (by positivity : 0 < w₁ * R * 1)
  obtain ⟨W, -, lW, uW⟩ := exists_multiple pδ (by positivity : 0 < w₂ * 2 * h)
  have first := once δ ⟨pδ, uδ.trans hε.2⟩ ℓ ⟨uδ.trans l.1, l.2⟩ c val n₁ lR one_pos l₂
    (near.mono le_rfl (by gcongr ?_ / _; exact pow_le_pow_of_le_one pδ.le δ1 (by omega))) 0
  rw [show (fun i => turned P false 1 (0 + ℓ) (A i)) = A by simp [turned, moved]] at first
  obtain ⟨X, bd, hX, d⟩ := second (w := w + W) (part_preimage c (continuous_mirror (0 + ℓ)) (preserving_mirror _)) val n₂ one_le_two p
    (lW.trans (by gcongr; omega)) (first.mono (by simp) (by gcongr; nlinarith [l.2])) ξ
  have eU i : mirror (ξ + ℓ) ⁻¹' (mirror (0 + ℓ) ⁻¹' U i) = (· * Z.real (-ξ)) ⁻¹' U i := by
    rw [preimage_preimage]; congr; ext z
    rw [mirror_eq (ξ + ℓ), mirror, inv_inv, mul_assoc, ← Z.real_neg, ← Z.real_add]; congr 2; ring
  simp only [eU] at d
  have c' := part_preimage c (continuous_mul_const (Z.real (-ξ))) (measurePreserving_mul_right _ _)
  have o := open_strip (Z := Z) p.le ξ ℓ
  have T := P.neutral_of_const (P.const_T (w + W) w)
  obtain ⟨Y, y, hY, -, -, dY⟩ := exists_narrow (b := false) (s := 0) (Nat.cast_pos.1 pw) (w.le_add_right W)
    (fun i => ((val i).base le_rfl).moved (ξ + ℓ + log h)) (fun i => (open_cell o (c'.isOpen i)).profile)
    (fun i => by linarith [mass_cell_le c' o i, mass_strip (Z := Z) (h := h) (ξ := ξ) pℓ.le]) (Bdl.inf bd T.1) inf_le_right
  refine ⟨Y, y, le_of_mul_le_mul_left (hY.trans_le ?_) pw, ?_⟩
  · have w1 : (1 : ℝ) ≤ w := Nat.one_le_cast.2 (Nat.cast_pos.1 pw)
    have one j : δ ^ j ≤ w₁ * R := (pow_le_one₀ pδ.le δ1).trans wR
    have a : δ ^ k * w₂ * (δ * h) ≤ 2 * (w₁ * R) * w := by gcongr ?_ * ?_; exacts [by linarith [one k], by nlinarith [l.1]]
    have b : δ ^ (k + 2) * (w + 1) ≤ w₁ * R * (w + w) := by gcongr; exact one _
    have : ((w + W : ℕ) : ℝ) ≤ 6 * w₁ * R * w / δ ^ (k + 2) := by
      rw [le_div_iff₀ (by positivity)]; rw [pow_add] at b ⊢; push_cast
      linarith [mul_le_mul_of_nonneg_left uW (by positivity : 0 ≤ δ ^ k * δ)]
    exact (mul_le_mul this (by linarith [ht_inf_le bd T.1, T.2] : _ ≤ 2 * (h * exp ξ)) (ht_nonneg (Bdl.inf bd T.1)) (by positivity)).trans_eq (by ring)
  · rw [dist_comm, le_div_iff₀' (by push_cast; positivity)] at d ⊢
    exact dY.trans_le (le_trans (mul_le_mul_of_nonneg_left ((dist_inf_inf ..).trans_eq (by rw [dist_self, add_zero]; rfl)) (Nat.cast_nonneg _)) d)

end FiniteCoverTheory.Cost.Exchange
