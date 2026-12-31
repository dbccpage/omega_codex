import Gln.GaussianModel.Cohomology.Complexes.StandardConditions.Existence

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Variety RamanujanBound.Lines
open scoped ENNReal

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {r : ℕ} [NeZero r]

theorem Conditions.exists_trunc_rk {R : Type} [Ring R] [BigLength R] (s : Scale r) (L : (Axes.lines r).Mod R) (p q : ℤ) : ∃ T : (Axes.lines r).Mod R,
    (∀ a ∈ box r 0, ∀ n, T.obj.hl a n = if p ≤ n ∧ n ≤ q then L.obj.hl a n else 0) ∧
      ∀ θ ∈ Set.Icc ((p + r) * π + π / 2) ((q - r) * π - π / 2), (s.lines R).rk θ L ≤ (s.lines R).mass T := by
  have cut (j : ℤ) (E : (Axes.lines r).Mod R) : ∃ A B : (Axes.lines r).Mod R, IsExt A.obj E.obj B.obj ∧ BoxCohomologyVanishesAbove 0 j A.obj ∧ BoxCohomologyVanishesBelow 0 (j + 1) B.obj := by
    obtain ⟨A, V, _, _, t, h, k⟩ := exists_trunc 0 j E.obj
    have f : isFin _ A := Box.isFin_of_le (c := 0) E.property fun a m n => by rw [cohomologyLength_trunc_left t.isExt h k m]; split_ifs <;> simp
    exact ⟨⟨A, f⟩, ⟨V, t.isExt.fin₃ f E.property⟩, t.isExt, h, k⟩
  obtain ⟨M, B, t, le, ge⟩ := cut q L
  obtain ⟨A, T, t', le', ge'⟩ := cut (p - 1) M
  refine ⟨T, fun a m n => by rw [cohomologyLength_trunc_right t' le' ge' m, cohomologyLength_trunc_left t le ge m]; grind, fun θ ⟨_, _⟩ => ?_⟩
  have := r.cast_nonneg (α := ℝ)
  have a : (s.lines R).below ((p + r) * π) A := le'.below (z := s.point) (by push_cast; nlinarith [pi_pos, Complex.arg_le_pi (s.point - 0)])
  have b : (s.lines R).above ((q - r) * π) B := ge.above (z := s.point) (by push_cast; nlinarith [pi_pos, Complex.neg_pi_lt_arg (1 + 0 - s.point)])
  grw [(s.lines R).rk_le₂ (FinPart.isExt_iff.2 t), (s.lines R).rk_le₂ (FinPart.isExt_iff.2 t'), (s.lines R).rk_of_below (θ := θ) a,
    (s.lines R).rk_of_above (θ := θ) b, zero_add, add_zero, Stability.rk_le_mass]

theorem exists_mass_slice_le (s : Scale r) (w : ℕ) : ∃ C : ℕ, ∀ {k : Type} [Field k] {X : Variety k} [X.Projective] {S : Polar X r}
    {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {σ : Stability (FiniteComplexes X R)}, S.Standard s σ → ∀ (E : FiniteComplexes X R) (j : ℤ),
      .ofReal (σ.mass (σ.slice ((j - w) * π) ((j + w) * π) E)) ≤ C * ∑ i ∈ .Icc (-(w + r + 1) : ℤ) (w + r + 1), S.row E.obj (j + i) := by
  obtain ⟨C, size⟩ := Lines.exists_esize_le r 0
  obtain ⟨C', up⟩ := Axes.exists_cohomologyLength_up_le r
  refine ⟨(4 * w + 2) * s.K * C * (box r 0).card * C', @fun k _ X _ S R _ _ _ _ σ h E j => ?_⟩
  obtain ⟨T, e, rk⟩ := Conditions.exists_trunc_rk s ((FinPart.map (S.U R)).obj E) (j - (w + r + 1)) (j + (w + r + 1))
  have mass : σ.mass (σ.slice ((j - w) * π) ((j + w) * π) E) ≤ ((4 * w + 2) * s.K : ℕ) * ‖T‖ := by
    have b := σ.between_slice ((j - w) * π) ((j + w) * π) E
    have i := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume) (s := .Icc ((j - w) * π - π / 2) ((j + w) * π + π / 2))
      (f := (σ.rk · (σ.slice ((j - w) * π) ((j + w) * π) E))) (C := (s.lines R).mass T) (by simp) fun θ ⟨_, _⟩ => by
        grw [norm_of_nonneg (σ.rk_nonneg ..), σ.rk_hi_le, σ.rk_lo_le,
          Stability.rk_le_map h.turns_U (by linarith [s.le, two_le_pi]) (fun E => (h.Z_U E).symm), rk θ ⟨by angles, by angles⟩]
    have := w.cast_nonneg (α := ℝ); have := pi_pos
    have z θ (n : θ ∉ Set.Icc ((j - w) * π - π / 2) ((j + w) * π + π / 2)) : σ.rk θ (σ.slice ((j - w) * π) ((j + w) * π) E) = 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at n
      obtain _ | _ := n
      exacts [σ.rk_of_above b.above, σ.rk_of_below b.below]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero z, σ.integral_rk, norm_of_nonneg (by simp), volume_real_Icc_of_le (by nlinarith)] at i
    push_cast; grw [mul_assoc, ← (s.mass_le_K T).1]
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * w + 1) ((s.lines R).mass_nonneg T)) (sub_nonneg.2 pi_le_four)]
  have sum a (m : a ∈ box r 0) : ∑' n, T.obj.hl a n ≤ C' * ∑ i ∈ .Icc (-(w + r + 1) : ℤ) (w + r + 1), S.row E.obj (j + i) := by
    rw [← (Equiv.addLeft j).tsum_eq, Equiv.coe_addLeft, tsum_eq_sum (s := .Icc (-(w + r + 1) : ℤ) (w + r + 1)) fun i n => (e a m (j + i)).trans (by grind), Finset.mul_sum]
    refine Finset.sum_le_sum fun i n => (e a m (j + i)).trans_le ?_
    rw [ite_eq_left (by grind)]
    exact (up R ((S.axes.toSpace.push R).obj ((S.toLarge R).obj E.obj)) 0 _ a m).trans (by simp [Polar.row])
  grw [mass, ENNReal.ofReal_mul' T.norm_nonneg, T.ofReal_norm, ENNReal.ofReal_natCast, size R T.obj (j - (w + r + 1)) (j + (w + r + 1))
    (fun a m n _ => (e a m n).trans (ite_eq_right (by omega))) (fun a m n _ => (e a m n).trans (ite_eq_right (by omega))), Finset.sum_le_card_nsmul _ _ _ sum]
  simp [mul_assoc]

variable (r) in
theorem exists_cut (m : ℕ) : ∃ C : ℕ, ∀ {k : Type} [Field k] {X : Variety k} [X.Projective] (S : Polar X r), S.Regular m →
    ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {E : Cx X R}, isFin _ E → ∀ j : ℤ, ∃ A B, IsExt A E B ∧ isFin _ A ∧ isFin _ B ∧
      (∀ i > j + C, A.ExactAt i ∧ ∀ a, A.hl a i = 0) ∧ (∀ i < j - C, B.ExactAt i ∧ ∀ a, B.hl a i = 0) ∧
        ∀ i, S.row A i + S.row B i ≤ C * ∑ l ∈ .Icc (-C : ℤ) C, S.row E (i + l) := by
  obtain ⟨v, ex⟩ := exists_standard r m
  obtain ⟨s, l⟩ : ∃ s : Scale r, v ≤ s.v := ⟨⟨_, by norm_num, le_rfl, 0, v⟩, le_rfl⟩
  obtain ⟨C, le⟩ := exists_mass_slice_le s (r + 1)
  refine ⟨⌈s.C⌉₊ * C + (2 * r + 2), @fun k _ X _ S reg R _ _ _ _ E fin j => ?_⟩
  obtain ⟨σ, h⟩ := ex S reg s l R
  obtain ⟨E, rfl⟩ : ∃ F : FiniteComplexes X R, F.obj = E := ⟨⟨E, fin⟩, rfl⟩
  have := s.le; have := two_le_pi; have := s.one_le_C
  have a (i : ℤ) (l : j + r + 1 ≤ i) := h.exactAt_of_below (σ.below_lo (j * π) E) i (by rify at l; nlinarith)
  have b (i : ℤ) (l : i + r + 1 ≤ j) := h.exactAt_of_above (σ.above_hi (j * π) E) i (by rify at l; nlinarith)
  refine ⟨_, _, FinPart.isExt_iff.1 (σ.isExt (j * π) E), (σ.lo _ E).2, (σ.hi _ E).2,
    fun i _ => ⟨a i (by omega), S.cohomologyLength_eq_zero_of_exactAt fun i _ _ => a i (by omega)⟩, fun i _ => ⟨b i (by omega), S.cohomologyLength_eq_zero_of_exactAt fun i _ _ => b i (by omega)⟩, fun i => ?_⟩
  replace le := le h E i
  push_cast at le
  grw [h.row_le, h.row_le (σ.hi _ E), ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by simp)) (mul_nonneg (by linarith) (by simp)), ← mul_add,
    ← σ.mass_cuts (((σ.cuts _ E).lo _).hi _), ENNReal.ofReal_mul (by linarith), le, Nat.le_ceil s.C, ← mul_assoc, ENNReal.ofReal_natCast]
  exact mul_le_mul' (by simp) (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by omega) (by omega)))

variable (X) in
theorem exists_reduction : ∃ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] (μ : FiniteComplexes X R → ℝ), ∀ c ≥ 0,
    (∀ A E B, IsExt A E B → μ E ≤ μ A + μ B) → (∀ (E : FiniteComplexes X R) (j : ℤ), (∀ i, N < |i - j| → E.obj.ExactAt i) → μ E ≤ c * ‖E‖) →
      ∀ E, μ E ≤ C * c * ‖E‖ := by
  obtain ⟨m, reg⟩ := (polar X).exists_regular
  obtain ⟨v, ex⟩ := exists_standard (X.width + 1) m
  obtain ⟨s, l⟩ : ∃ s : Scale (X.width + 1), v ≤ s.v := ⟨⟨_, by norm_num, le_rfl, 0, v⟩, le_rfl⟩
  refine ⟨X.width + 3, s.C ^ 2, sq_nonneg _, @fun R _ _ _ _ μ c _ add thin E => ?_⟩
  obtain ⟨σ, h⟩ := ex _ reg s l R
  have := s.le; have := two_le_pi; have := s.one_le_C
  have mass : σ.mass E ≤ s.C * ‖E‖ := h.mass_le E
  refine (σ.le_mass_of_thin (c := c * s.C) pi_pos (fun _ _ _ _ t => add _ _ _ t.isExt) (fun θ E b => ?_) E).trans (by grw [mass]; linarith)
  have := (le_div_iff₀ pi_pos).1 (Int.floor_le (θ / π)); have := (div_lt_iff₀ pi_pos).1 (Int.lt_floor_add_one (θ / π))
  grw [mul_assoc, ← h.size_le]
  refine thin E ⌊θ / π⌋ fun i l => ?_
  obtain l | l := lt_abs.1 l <;> rw [← Int.add_one_le_iff] at l <;> rify at l
  exacts [h.exactAt_of_below b.below i (by push_cast; nlinarith), h.exactAt_of_above b.above i (by push_cast; nlinarith)]

end GaussianCohomology.Cut
