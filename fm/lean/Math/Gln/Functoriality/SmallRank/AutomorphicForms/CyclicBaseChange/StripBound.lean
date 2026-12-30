import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Gauges
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.C.ArchimedeanStripBound
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates BaseChangeAndInduction UnitaryWhittaker.ArchimedeanZetaAssembly
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem contX {Z Zd aa bb G : ℂ → ℂ} {x T : ℝ}
    (hG : IsEntireGluing x (fun s => Z s * aa s) (fun s => Zd (1 - s) * bb s) G)
    (Zb : ∀ a b : ℝ, x < a → ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Z s‖ ≤ C)
    (Zdb : ∀ a b : ℝ, x < a → ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Zd s‖ ≤ C)
    (as : Differentiable ℂ aa) (nz : ∀ s : ℂ, T ≤ |s.im| → aa s ≠ 0)
    (inv : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T ≤ |s.im| → ‖(aa s)⁻¹‖ ≤ C * Real.exp (C * |s.im|))
    (po : ∀ σ : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, s.re = σ → T ≤ |s.im| → ‖bb s / aa s‖ ≤ C * |s.im| ^ N) (a b : ℝ) :
    ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → max T 0 + 2 ≤ |s.im| → ‖G s / aa s‖ ≤ C * (1 + |s.im|) ^ N := by
  set Xr := max (max |a| |b|) |x| + 2 with hXr
  have xa : |a| ≤ Xr - 2 := by simp only [hXr]; linarith [le_max_left |a| |b|, le_max_left (max |a| |b|) |x|]
  have xb : |b| ≤ Xr - 2 := by simp only [hXr]; linarith [le_max_right |a| |b|, le_max_left (max |a| |b|) |x|]
  have xx : |x| ≤ Xr - 2 := by simp only [hXr]; linarith [le_max_right (max |a| |b|) |x|]
  have X0 : 0 < Xr := by linarith [abs_nonneg a]
  have xlt : x < Xr := by linarith [le_abs_self x]
  have xlt2 : -Xr < -x := by linarith [le_abs_self x]
  set T1 := max T 0 + 1 with hT1
  set T2 := T1 + 1 with hT2
  have T10 : 0 ≤ T1 := by simp only [hT1]; linarith [le_max_right T 0]
  have T1T : T < T1 := by simp only [hT1]; linarith [le_max_left T 0]
  have ne : ∀ s : ℂ, T < |s.im| → aa s ≠ 0 := fun s hs => nz s hs.le
  set F : ℂ → ℂ := fun s => G s / aa s with hF
  have oT : IsOpen {s : ℂ | T1 < |s.im|} := isOpen_lt continuous_const Complex.continuous_im.abs
  have dF : DifferentiableOn ℂ F {s : ℂ | T1 < |s.im|} :=
    hG.1.differentiableOn.div as.differentiableOn fun s hs => ne s (T1T.trans hs)
  obtain ⟨B, N, H1⟩ : ∃ (B : ℝ) (N : ℕ), ∀ s : ℂ, |s.re| = Xr → T2 ≤ |s.im| → ‖F s‖ ≤ B * (1 + |s.im|) ^ N := by
    obtain ⟨C1, c1⟩ := Zb Xr Xr xlt
    obtain ⟨C2, c2⟩ := Zdb (1 + Xr) (1 + Xr) (by linarith)
    obtain ⟨C3, N, c3⟩ := po (-Xr)
    refine ⟨|C1| + |C2| * |C3|, N, fun s hs h2 => ?_⟩
    have hT' : T ≤ |s.im| := by simp only [hT2] at h2; linarith
    have n0 := ne s (by simp only [hT2] at h2; linarith)
    have y0 := abs_nonneg s.im
    have o1 : 1 ≤ (1 + |s.im|) ^ N := one_le_pow₀ (by linarith)
    have o2 : |s.im| ^ N ≤ (1 + |s.im|) ^ N := by gcongr; linarith
    have q0 : 0 ≤ |C2| * |C3| := by positivity
    rcases eq_or_eq_neg_of_abs_eq hs with h | h
    · have e : F s = Z s := by
        simp only [hF]; rw [(hG.2.1 s).1 (by linarith)]; field_simp
      rw [e]
      have := c1 s h.ge h.le
      have a0 : ‖Z s‖ ≤ |C1| := this.trans (le_abs_self _)
      have p1 := abs_nonneg C1
      nlinarith
    · have e : F s = Zd (1 - s) * (bb s / aa s) := by
        simp only [hF]; rw [(hG.2.1 s).2 (by linarith)]; ring
      rw [e, norm_mul]
      have a1 : ‖Zd (1 - s)‖ ≤ |C2| := (c2 (1 - s) (by simp; linarith) (by simp; linarith)).trans (le_abs_self _)
      have a2 : ‖bb s / aa s‖ ≤ |C3| * (1 + |s.im|) ^ N := (c3 s h hT').trans (by
        calc C3 * |s.im| ^ N ≤ |C3| * |s.im| ^ N := by gcongr; exact le_abs_self C3
          _ ≤ _ := by gcongr)
      calc ‖Zd (1 - s)‖ * ‖bb s / aa s‖ ≤ |C2| * (|C3| * (1 + |s.im|) ^ N) := by gcongr
        _ = (|C2| * |C3|) * (1 + |s.im|) ^ N := by ring
        _ ≤ _ := by gcongr; linarith [abs_nonneg C1]
  obtain ⟨C, H2⟩ : ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ Xr → T2 ≤ |s.im| → ‖F s‖ ≤ C * Real.exp (C * s.im ^ 2) := by
    obtain ⟨C4, c4⟩ := hG.2.2 Xr
    obtain ⟨C5, c5⟩ := inv (-Xr) Xr
    set K2 := |C5| * Real.exp |C5| + |C5|
    refine ⟨|C4| * K2 + |C4| + K2, fun s hs h2 => ?_⟩
    have hT' : T ≤ |s.im| := by simp only [hT2] at h2; linarith
    have hb := abs_le.1 hs
    have b5 : ‖(aa s)⁻¹‖ ≤ K2 * Real.exp (K2 * s.im ^ 2) := by
      refine bd_sq (abs_nonneg _) ((c5 s hb.1 hb.2 hT').trans ?_)
      have y0 := abs_nonneg s.im
      have e1 : Real.exp (C5 * |s.im|) ≤ Real.exp (|C5| * |s.im|) := Real.exp_le_exp.2 (by gcongr; exact le_abs_self C5)
      calc C5 * Real.exp (C5 * |s.im|) ≤ |C5| * Real.exp (C5 * |s.im|) := by gcongr; exact le_abs_self C5
        _ ≤ _ := by gcongr
    have b4 : ‖G s‖ ≤ |C4| * Real.exp (|C4| * s.im ^ 2) := (c4 s hs).trans (by
      have y2 := sq_nonneg s.im
      have e1 : Real.exp (C4 * s.im ^ 2) ≤ Real.exp (|C4| * s.im ^ 2) := Real.exp_le_exp.2 (by gcongr; exact le_abs_self C4)
      calc C4 * Real.exp (C4 * s.im ^ 2) ≤ |C4| * Real.exp (C4 * s.im ^ 2) := by gcongr; exact le_abs_self C4
        _ ≤ _ := by gcongr)
    simp only [hF]
    rw [div_eq_mul_inv, norm_mul]
    exact mul_exp_sq (abs_nonneg _) (by positivity) (norm_nonneg _) (norm_nonneg _) b4 b5
  have im_abs : ∀ s : ℂ, T2 ≤ s.im → |s.im| = s.im := fun s h => abs_of_nonneg (by simp only [hT2] at h; linarith)
  have T2p : 0 < T2 := by simp only [hT2]; linarith
  obtain ⟨B1, P1⟩ := phragmenLindelof_half_strip_polynomial (F := F) (T := T2) (T' := T1) (C := C) (B := B) (N := N) X0 T10 (by simp only [hT2]; linarith)
    (dF.mono fun s hs => by
      have : T1 < s.im := hs
      exact lt_of_lt_of_le this (le_abs_self _))
    (fun s h1 h2 => H2 s h1 (by rw [im_abs s h2]; exact h2))
    (fun s h1 h2 => by
      have := H1 s h1 (by rw [im_abs s h2]; exact h2)
      rwa [im_abs s h2] at this)
  have neg_im : ∀ s : ℂ, T2 ≤ s.im → |(-s).im| = s.im := fun s h => by rw [Complex.neg_im, abs_neg, im_abs s h]
  obtain ⟨B2, P2⟩ := phragmenLindelof_half_strip_polynomial (F := fun s => F (-s)) (T := T2) (T' := T1) (C := C) (B := B) (N := N) X0 T10 (by simp only [hT2]; linarith)
    (dF.comp (by fun_prop) fun s hs => by
      have : T1 < s.im := hs
      show T1 < |(-s).im|
      rw [Complex.neg_im, abs_neg]
      exact lt_of_lt_of_le this (le_abs_self _))
    (fun s h1 h2 => by
      have := H2 (-s) (by simpa using h1) (by rw [neg_im s h2]; exact h2)
      simpa using this)
    (fun s h1 h2 => by
      have := H1 (-s) (by simpa using h1) (by rw [neg_im s h2]; exact h2)
      rwa [neg_im s h2] at this)
  refine ⟨(|B1| + |B2|) * (1 + Xr) ^ N, N, fun s h1 h2 h3 => ?_⟩
  have hr : |s.re| ≤ Xr := (abs_le_max_abs_abs h1 h2).trans (by
    have : max |a| |b| ≤ Xr - 2 := max_le xa xb
    linarith)
  have y0 := abs_nonneg s.im
  have h : T2 ≤ |s.im| := by simp only [hT2, hT1]; linarith
  have fin : ∀ B' : ℝ, |B'| ≤ |B1| + |B2| → ‖F s‖ ≤ B' * (1 + Xr + |s.im|) ^ N →
      ‖F s‖ ≤ ((|B1| + |B2|) * (1 + Xr) ^ N) * (1 + |s.im|) ^ N := fun B' hB h => by
    have a1 : (1 + Xr + |s.im|) ^ N ≤ (1 + Xr) ^ N * (1 + |s.im|) ^ N := by
      rw [← mul_pow]; gcongr; nlinarith
    calc ‖F s‖ ≤ |B'| * (1 + Xr + |s.im|) ^ N := h.trans (by gcongr; exact le_abs_self B')
      _ ≤ (|B1| + |B2|) * ((1 + Xr) ^ N * (1 + |s.im|) ^ N) := by gcongr
      _ = _ := by ring
  rcases le_or_gt 0 s.im with h0 | h0
  · rw [abs_of_nonneg h0] at h
    have := P1 s hr h
    rw [← abs_of_nonneg h0] at this
    exact fin B1 (by linarith [abs_nonneg B2]) this
  · rw [abs_of_neg h0] at h
    have := P2 (-s) (by simpa using hr) (by simpa using h)
    simp only [neg_neg, Complex.neg_im] at this
    rw [← abs_of_neg h0] at this
    exact fin B2 (by linarith [abs_nonneg B1]) this

theorem polynomial_bound_div_in_strips {νs : Measure (ArchimedeanGL₃ K n)} {F f} {x T : ℝ} {aa bb G : ℂ → ℂ}
    (hG : IsEntireGluing x (fun s => PsI νs F f s * aa s) (fun s => DualZetaIntegral₃ νs F f (1 - s) * bb s) G)
    (dP : IsUniformlyDominatedFamily νs adI (fun _ => ArchimedeanZetaIntegrand₂ F f) {0} x) (dQ : IsUniformlyDominatedFamily νs adI (fun _ => DualZetaIntegrand F f) {0} x)
    (mP : Measurable (ArchimedeanZetaIntegrand₂ F f)) (mQ : Measurable (DualZetaIntegrand F f)) (as : Differentiable ℂ aa)
    (nz : ∀ s : ℂ, T ≤ |s.im| → aa s ≠ 0)
    (ia : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T ≤ |s.im| → ‖(aa s)⁻¹‖ ≤ C * Real.exp (C * |s.im|))
    (pa : ∀ σ : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, s.re = σ → T ≤ |s.im| → ‖bb s / aa s‖ ≤ C * |s.im| ^ N) :
    Differentiable ℂ G ∧ (∀ s : ℂ, x + 1 < s.re → G s = PsI νs F f s * aa s ∧ G (1 - s) = DualZetaIntegral₃ νs F f s * bb (1 - s)) ∧
      ∀ p q : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, p ≤ s.re → s.re ≤ q → max T 0 + 2 ≤ |s.im| → ‖G s / aa s‖ ≤ C * (1 + |s.im|) ^ N := by
  have hp := fun h => RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos (K := K) (n := n) h
  have Zb : ∀ a b : ℝ, x < a → ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖PsI νs F f s‖ ≤ C := fun a b xa => by
    obtain ⟨C, hC⟩ := mellin_bounded_on_vertical_strip hp dP (fun _ => mP) a b xa
    exact ⟨C, hC 0 (mem_singleton 0)⟩
  have Zdb : ∀ a b : ℝ, x < a → ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖DualZetaIntegral₃ νs F f s‖ ≤ C := fun a b xa => by
    obtain ⟨C, hC⟩ := mellin_bounded_on_vertical_strip hp dQ (fun _ => mQ) a b xa
    exact ⟨C, hC 0 (mem_singleton 0)⟩
  refine ⟨hG.1, fun s hs => ⟨(hG.2.1 s).1 (by linarith), ?_⟩, contX hG Zb Zdb as nz ia pa⟩
  have := (hG.2.1 (1 - s)).2 (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  simpa only [sub_sub_cancel] using this

theorem polynomial_bound_step_of_exp_bound (hL : Link) {νs : Measure (ArchimedeanGL₃ K n)} (c2 : C2 νs) (c3 : C3 K) {Wv : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} {wl : ℂ → ArchimedeanGL₃ K n → ℂ}
    (hV : FT Wv) (hw : FT wl) (x : ArchimedeanGL₃ K (n + 1)) {aa bb : ℂ → ℂ → ℂ} {Vf : Set ℂ} (oV : IsOpen Vf) (ne : Vf.Nonempty)
    (sub : Vf ⊆ Metric.ball 0 2) (as : ∀ τ, Differentiable ℂ (aa · τ)) (bs : ∀ τ, Differentiable ℂ (bb · τ))
    (at' : ∀ s, Differentiable ℂ (aa s)) (bt : ∀ s, Differentiable ℂ (bb s))
    (gr : ∀ R' : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ R' → ∀ τ ∈ Metric.ball (0 : ℂ) 2, ‖aa s τ‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖bb s τ‖ ≤ C * Real.exp (C * |s.im|))
    (hG : ∀ τ ∈ Vf, ∃ G, IsEntireGluing (1 / 4) (fun s => PsI νs (fun g => Wv τ (eI K (n + 1) * g * x)) (wl τ) s * aa s τ)
      (fun s => DualZetaIntegral₃ νs (fun g => Wv τ (eI K (n + 1) * g * x)) (wl τ) (1 - s) * bb s τ) G) {T : ℝ}
    (nz : ∀ s : ℂ, T ≤ |s.im| → aa s 0 ≠ 0)
    (ia : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T ≤ |s.im| → ‖(aa s 0)⁻¹‖ ≤ C * Real.exp (C * |s.im|))
    (pa : ∀ σ : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, s.re = σ → T ≤ |s.im| → ‖bb s 0 / aa s 0‖ ≤ C * |s.im| ^ N) :
    ∃ (G : ℂ → ℂ) (y : ℝ), Differentiable ℂ G ∧
      (∀ s : ℂ, y < s.re → G s = PsI νs (fun g => Wv 0 (eI K (n + 1) * g * x)) (wl 0) s * aa s 0 ∧
        G (1 - s) = DualZetaIntegral₃ νs (fun g => Wv 0 (eI K (n + 1) * g * x)) (wl 0) s * bb (1 - s) 0) ∧
      ∀ p q : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, p ≤ s.re → s.re ≤ q → max T 0 + 2 ≤ |s.im| → ‖G s / aa s 0‖ ≤ C * (1 + |s.im|) ^ N := by
  obtain ⟨r, hr⟩ := lp_of hV hw x 2
  obtain ⟨x₁, -, dP, dQ, H⟩ := lp_link hL c2 c3 hr oV ne sub as bs at' bt gr hG
  have m0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by simp
  obtain ⟨G, hG0⟩ := H 0 m0
  exact ⟨G, x₁ + 1, polynomial_bound_div_in_strips hG0 (dom_at dP m0) (dom_at dQ m0) (measurable_zetaIntegrand₂ hr 0) (measurable_dualZetaIntegrand c3 hr 0) (as 0) nz ia pa⟩
end CyclicBaseChange.C.ArchimedeanStripBound
