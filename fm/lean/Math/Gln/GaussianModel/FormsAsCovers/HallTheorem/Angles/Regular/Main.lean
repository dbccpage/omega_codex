import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.ConditionPaths

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing

variable {r : ℕ} {s : Setting r} {t : s.D → ℝ} {M : ℝ}

theorem extrapolate (add : TriAdditive t) (a : ℚ) (X) (M0 : 0 ≤ M) (h : ∀ j ≤ r, |t ((s.T ((j + 1) * a)).obj X)| ≤ M) : |t X| ≤ 3 ^ (r + 1) * M := by
  have z := s.dies a add
  simp only [← Nat.lt_add_one_iff] at h
  obtain ⟨n, e⟩ : ∃ n, r + 1 = n := ⟨_, rfl⟩
  simp only [e] at z h ⊢; clear e
  induction n generalizing t M with
  | zero => simpa [show t = 0 from z]
  | succ n ih =>
    have k := ih ((add.comp (s.T a)).sub add) (add_nonneg M0 M0) z fun j l =>
      (abs_sub ..).trans (add_le_add (add.iso (s.sum (a := (j + 1) * a) (b := a) (((j + 1 : ℕ) + 1) * a) X (by push_cast; ring)) ▸ h (j + 1) (by omega)) (h j (by omega)))
    have l := h 0 (by simp); rw [Nat.cast_zero, zero_add, one_mul] at l
    rw [abs_sub_comm] at k; rw [pow_succ]
    linarith [abs_sub_abs_le_abs_sub (t X) (t ((s.T a).obj X)), le_mul_of_one_le_left M0 (one_le_pow₀ (a := 3) (n := n) (by simp))]

theorem le_of_halves {σ : Stability s.D} (add : TriAdditive t) (h : ∀ X, σ.Between 0 (π / 2) X ∨ σ.Between (-(π / 2)) 0 X → |t X| ≤ M * σ.mass X) (X) :
    |t X| ≤ M * σ.mass X := by
  have cut (θ X) (a : |t (σ.lo θ X)| ≤ M * σ.mass (σ.lo θ X)) (b : |t (σ.hi θ X)| ≤ M * σ.mass (σ.hi θ X)) : |t X| ≤ M * σ.mass X := by
    rw [add (σ.isExt θ X), ← σ.mass_lo_add_hi θ, mul_add]; exact (abs_add_le ..).trans (add_le_add a b)
  have heart (n : ℤ) {X} (w : σ.Between (n * π - π / 2) (n * π + π / 2) X) : |t X| ≤ M * σ.mass X := by
    replace w : σ.Between (-(π / 2)) (π / 2) _ := w.shift n
    have := cut 0 _ (h _ (.inr (w.1.between_lo 0))) (h _ (.inl (w.2.between_hi 0)))
    rw [σ.mass_shift, add.shift] at this
    obtain e | e := Int.units_eq_one_or n.negOnePow <;> simpa [e] using this
  refine σ.le_mass_of_thin (φ := (|t ·|)) pi_pos (fun _ _ _ _ c => add c.1 ▸ abs_add_le ..) (fun θ X w => ?_) X
  obtain ⟨n, ⟨a, b⟩, -⟩ := existsUnique_zsmul_near_of_pos pi_pos (θ + π / 2)
  simp at a b
  exact cut (n * π + π / 2) X (heart n (w.1.between_lo _).mono) (heart (n + 1) (w.2.between_hi _).mono)

theorem exists_regular (r : ℕ) : ∃ δ > 0, ∃ e > 0, ∀ z : CentralCharge r, dist z (charge r 1) < δ → Admissible z → ∀ K > 0, ∃ C ≥ 0,
    ∀ (s : Setting r) (σ : Stability s.D), Good σ z K → ∀ t, TriAdditive t → ∀ A ≥ 0, ∀ φ > π / 2, Bound σ e φ t A → ∀ X, |t X| ≤ C * A * σ.mass X := by
  have := two_le_pi; have := one_le_quotBound r
  obtain ⟨R, J, big, const, nondeg⟩ := exists_roots r
  obtain ⟨c, c0, sep⟩ := exists_separate r
  obtain ⟨K₀, k₁, k₂⟩ : ∃ K, ‖charge r (R.poly J 0)‖ + 1 ≤ K ∧ 2 * 16 ^ J / c ≤ K := ⟨_, le_max_left .., le_max_right ..⟩
  have K0 : 0 < K₀ := lt_of_lt_of_le (by positivity) k₂
  have S0 := speed_nonneg r K₀
  obtain ⟨a, a0, wide⟩ : ∃ a > 0, Narrow r K₀ ((r + 1) * a) :=
    let ⟨a, n, _⟩ := exists_narrow r K₀ one_pos; ⟨a / (r + 1), div_pos n.1 (by positivity), by rwa [mul_div_cancel₀ _ (by positivity)]⟩
  have narrow {j} (l : j ≤ r) : Narrow r K₀ ((j + 1) * a) := ⟨by positivity, le_trans (by push_cast; gcongr) wide.2⟩
  obtain ⟨d, d0, detect⟩ := exists_detect (Complex.reCLM.comp (charge r (R.poly J 0))) nondeg a0
  obtain ⟨β, ⟨β0, β1⟩, drop⟩ := exists_drop (r := r) (K := K₀) (a := a) (by simpa using narrow r.zero_le) (half_pos d0)
  obtain ⟨e, e0, e1⟩ : ∃ e > (0 : ℚ), speed r K₀ * |(e : ℝ)| ≤ β / 2 := by
    obtain ⟨x, p, l⟩ := exists_pos_mul_lt (half_pos β0) (speed r K₀)
    obtain ⟨e, p, k⟩ := exists_pos_rat_lt p
    exact ⟨e, p, by rw [abs_of_pos (mod_cast p)]; grw [k, l]⟩
  obtain ⟨ε, ε0, ε1⟩ := exists_pos_mul_lt (sin_pos_of_pos_of_lt_pi (half_pos β0) (by angles)) (2 * K₀)
  obtain ⟨ε, pos, _, l₁, l₂, l₃⟩ : ∃ ε > 0, 2 * K₀ * ε < sin (β / 2) ∧ ε ≤ 1 ∧ ε ≤ c / 2 ∧ ε ≤ d / 2 / (1 + quotBound r) :=
    ⟨min ε (min 1 (min (c / 2) (d / 2 / (1 + quotBound r)))), by positivity, by grw [min_le_left]; exact ε1, by simp⟩
  obtain ⟨δ, δ0, path⟩ := exists_path (r := r) R J ε pos
  refine ⟨δ, δ0, e, e0, fun z near adm K Kp => ?_⟩
  obtain ⟨w, -, hw, K', -, C, C0, C', C1, path⟩ := path z near adm K Kp
  refine ⟨C' * (3 ^ (r + 1) * (C' * (C * (C * 2))) * (C * C)), by positivity, fun s σ good t add A A0 φ lt bd X => ?_⟩
  obtain ⟨τ, path, good, transfer, mass, jets⟩ := path s σ good
  have near (t v) : |(w t v).re - (charge r (R.poly J 0) v).re| ≤ ε * ‖v‖ := const t v ▸
    (Complex.abs_re_le_norm ((w t - charge r (R.poly J t)) v)).trans (ContinuousLinearMap.le_of_opNorm_le _ (dist_eq_norm (w t) _ ▸ (hw t).2.le) v)
  replace detect (t v) : ∃ b ∈ Icc 0 a, d / 2 * ‖v‖ ≤ |(w t (move b v)).re| := (detect v).imp fun b ⟨m, (l : _ ≤ |(charge r _ _).re|)⟩ => ⟨m, by
    have b1 : |(b : ℝ)| ≤ 1 := by nlinarith only [(narrow r.zero_le).mem (b := b) (by simpa using m), two_le_speed r K₀, abs_nonneg (b : ℝ)]
    have k : ‖move b v‖ ≤ (1 + quotBound r) * ‖v‖ := by
      rw [move]; grw [norm_add_le, norm_smul, Real.norm_eq_abs, b1, show ‖quot b v‖ ≤ quotBound r * _ from (exists_quot_le r).choose_spec.2 b b1 v, norm_der]; linarith
    have x := near t (move b v); rw [abs_sub_comm] at x; grw [k] at x
    linarith [abs_sub_abs_le_abs_sub (charge r (R.poly J 0) (move b v)).re (w t (move b v)).re,
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 l₃) (norm_nonneg v)]⟩
  have g : Good (τ 0) (w 0) K₀ := { good 0 with
    norm := by linarith [norm_le_insert' (w 0) (charge r (R.poly J 0)), dist_eq_norm (w 0) _ ▸ (hw 0).2]
    bound X := by
      obtain ⟨k, l, h⟩ := sep (s.χ X)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right k₂ (by simp))
      rw [div_mul_eq_mul_div, le_div_iff₀ c0]
      linarith [R.poly_zero k ▸ jets k (l.trans big) X, mul_le_mul_of_nonneg_right l₂ (norm_nonneg (s.χ X))] }
  have close := path.close (β := β / 2) g.speed S0 ⟨by angles, by angles⟩ ‹2 * K₀ * ε < _› (fun t X => by
    simp only [Stability.proj, cos_zero, sin_zero, one_mul, zero_mul, add_zero, (good _).Z]
    grw [abs_sub_le _ (charge r (R.poly J 0) (s.χ X)).re, near, abs_sub_comm, near, g.bound]; linarith) (fun t ζ ζ0 => by
      obtain ⟨b, n, l⟩ := exists_narrow r K' ζ0
      obtain ⟨d', p, k⟩ := exists_detect (Complex.reCLM.comp (w t)) (fun v x (y : (w t v).re = 0) => by
        obtain ⟨b, -, l⟩ := detect t v
        rw [move, quot_eq _ (by simp [x]), x, smul_zero, add_zero, y, abs_zero] at l
        exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right l (half_pos d0))) n.1
      obtain ⟨β, m, drop⟩ := exists_drop n p
      exact ⟨b, (abs_of_pos (mod_cast n.1)).trans_le l.le, β, m.1, drop s _ _ (good t) k⟩) 1
  replace drop := drop s _ _ g (detect 0)
  obtain ⟨u, add, bd, back⟩ := transfer e φ _ t A A0 lt add bd
  obtain ⟨W, -, bd⟩ := bd (π / 2)
  have inner {Y} (w : (τ 0).Between (-(π / 2) + β) (π / 2 - β) Y) : |u Y| ≤ C' * A * (C * (C * (τ 0).mass Y)) := by
    have x : ((τ 1).comap (s.T e)).above (-(π / 2)) Y := show (τ 1).above _ _ from (close.2 _ (((g.turns e e1).above w.1).shift (-1))).of_shift
    have y : ((τ 1).comap (s.T (-e))).below (π / 2) Y := close.1 _ ((g.turns (-e) (ε := β / 2) (by simpa)).below w.2).mono
    have := bd Y x y
    rw [(Stability.mass_lo_eq_zero _).2 x, (Stability.mass_hi_eq_zero _).2 y] at this
    grw [this, (mass 1 Y).1, (mass 0 Y).2]; simp
  refine (back (3 ^ (r + 1) * (C' * A * (C * (C * 2))) * (C * C)) (by positivity) (fun X => ?_) X).trans (by linarith)
  refine (le_of_halves (σ := τ 0) (M := 3 ^ (r + 1) * (C' * A * (C * (C * 2)))) add (fun X w => ?_) X).trans (by grw [(mass 0 X).1, (mass 1 X).2]; linarith)
  have m0 := (τ 0).mass_nonneg X
  have le (j : ℕ) : a ≤ (j + 1) * a := le_mul_of_one_le_left a0.le (by simp)
  refine le_trans (b := 3 ^ (r + 1) * (C' * A * (C * (C * (2 * (τ 0).mass X))))) ?_ (by linarith)
  obtain w | w := w
  · refine extrapolate add a X (by positivity) fun j l => ?_
    have k := (narrow l).mem ⟨(narrow l).1.le, le_rfl⟩
    grw [inner ⟨((g.turns _ k).above w.1).mono, g.speed.below S0 ((drop X).1 w.2.mono) (le j)⟩, g.mass_twist k]
  · refine extrapolate add (-a) X (by positivity) fun j l => ?_
    have x := (((drop (X⟦(-1 : ℤ)⟧)).2 (w.1.shift (-1))).of_iso (((s.T (-a)).commShiftIso (-1 : ℤ)).app X)).of_shift (θ := -(π / 2) + β)
    rw [mul_neg]
    grw [inner ⟨g.speed.above S0 x (neg_le_neg (le j)), ((g.turns _ (narrow l).neg).below w.2).mono⟩, g.mass_twist (narrow l).neg]

end FormsAsCovers.Hall.Angles.Regular
