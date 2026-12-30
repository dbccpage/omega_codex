import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.GodementStepBounds
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MellinTransforms
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalIntegrands
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GodementUniformBounds
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (UniT)
variable {n : ℕ}
theorem gg_monotone_exponent {β β' : ℝ} (h : β ≤ β') (N : ℕ) (g : G ℂ n) : gg β N g ≤ gg β' N g := by
  unfold gg
  have dp := fun a => LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g a
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun a _ => ?_) fun a _ => ?_)
    (Finset.prod_nonneg fun p _ => inv_nonneg.2 (pow_nonneg (by have := dp p.1.1; have := dp p.1.2; positivity) _))
  · have := dp a
    positivity
  · have p := dp a
    have m1 : 1 ≤ max (dI g a) (dI g a)⁻¹ := by
      rcases le_total 1 (dI g a) with c | c
      · exact le_max_of_le_left c
      · exact le_max_of_le_right ((one_le_inv₀ p).2 c)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le m1 (by gcongr)) (by positivity)
theorem whittaker_gauge_of_le {b : Bool} {β β' : ℝ} {W : G ℂ n → ℂ} (hW : WhittakerWithSharpGauge b β W) (h : β ≤ β') : WhittakerWithSharpGauge b β' W :=
  ⟨hW.cont, hW.ne, fun ε hε N => by
    obtain ⟨C, hC⟩ := hW.bd ε hε N
    exact ⟨|C|, fun g => (hC g).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _)).trans
      (mul_le_mul_of_nonneg_left (gg_monotone_exponent (by linarith) N g) (abs_nonneg C)))⟩⟩
theorem ch0 (u : ℂ) : chC 0 u = fun x => ab x u := by
  funext x; simp [chC, ab, dk, Complex.finrank_real_complex]
theorem xc0 (u : ℂ) : IsQuasiCharacterOfExponent (chC 0 u) u.re := by
  rw [ch0]
  refine ⟨fun x hx => ContinuousAt.continuousWithinAt ?_, fun x hx => ab_norm hx u⟩
  exact (Complex.continuous_ofReal.comp continuous_norm).continuousAt.cpow continuousAt_const
    (Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hx))
theorem ab_diff {x : ℂ} (hx : x ≠ 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ fun τ => ab x (f τ) := by
  unfold ab
  exact (hf.const_mul _).const_cpow (Or.inl (by simpa using hx))
structure IsHolomorphicWhittakerFamily (R β : ℝ) (w : ℂ → G ℂ n → ℂ) : Prop where
  wh : ∀ τ ∈ Metric.ball (0 : ℂ) R, WhittakerWithSharpGauge false β (w τ)
  hol : ∀ g, DifferentiableOn ℂ (fun τ => w τ g) (Metric.ball 0 R)
  bd : ∀ N : ℕ, ∃ C : ℝ, ∀ τ ∈ Metric.ball (0 : ℂ) R, ∀ g, ‖w τ g‖ ≤ C * gg β N g
theorem isHolomorphicWhittakerFamily_godement (hI : IwasawaMeasureFormula) {R β A : ℝ} {w : ℂ → G ℂ n → ℂ} (hf : IsHolomorphicWhittakerFamily R β w) (a c : ℂ) (hA : ‖a‖ + R * ‖c‖ ≤ A) (h0 : 0 ≤ A)
    (hβ : β ≤ A) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) : IsHolomorphicWhittakerFamily R (A + 1) (fun τ => God false (chC 0 (a + τ * c)) (w τ) Φ) := by
  have hν : ∀ τ ∈ Metric.ball (0 : ℂ) R, |(a + τ * c).re| ≤ A := fun τ hτ => by
    have t : ‖τ‖ ≤ R := (mem_ball_zero_iff.1 hτ).le
    have := norm_add_le a (τ * c)
    rw [norm_mul] at this
    have := mul_le_mul_of_nonneg_right t (norm_nonneg c)
    linarith [Complex.abs_re_le_norm (a + τ * c)]
  refine ⟨fun τ hτ => whittaker_gauge_of_le (Wh_God_of_Wh hI (xc0 _) (hν τ hτ) (whittaker_gauge_of_le (hf.wh τ hτ) hβ) Φ) (by linarith), fun g => ?_, fun N => ?_⟩
  · have e : (fun τ => God false (chC 0 (a + τ * c)) (w τ) Φ g) = fun τ => chC 0 (a + τ * c) (dt g) * ab (dt g) (n / 2) *
        ∫ h, I false (chC 0 (a + τ * c)) (w τ) Φ g h ∂μG ℂ n := funext fun τ => godement_eq_integral _ _ _ _ _
    have hd : ∀ x : ℂ, x ≠ 0 → Differentiable ℂ fun τ => chC 0 (a + τ * c) x := fun x hx => by
      simp only [ch0]; exact ab_diff hx (by fun_prop)
    rw [e]
    refine (((hd _ (SchwartzFiniteDifferences.glDet_ne_zero₃ g)).differentiableOn).mul_const _).mul ?_
    obtain ⟨D, iD, hD⟩ := exists_godement_majorant_uniform hI false h0 Φ (ContinuousMatrixHeight g) (Metric.ball 0 R) w hf.bd
    refine RankinSelbergTheory.holo_int Metric.isOpen_ball (fun h => ?_) (fun τ hτ => ?_) fun τ₀ h₀ =>
      ⟨D, iD, _, Metric.isOpen_ball.mem_nhds h₀, .of_forall fun h τ hτ => hD g le_rfl τ hτ _ _ (xc0 _) (hν τ hτ) h⟩
    · unfold I
      exact ((hf.hol h⁻¹).const_mul _).mul (((hd _ (SchwartzFiniteDifferences.glDet_ne_zero₃ h)).differentiableOn).mul_const _)
    · exact ((I_cont (b := false) (xc0 _) (hf.wh τ hτ).cont Φ).comp (Continuous.prodMk_left g)).aestronglyMeasurable
  · obtain ⟨C₂, h2⟩ := hf.bd 0
    obtain ⟨Cc, hc⟩ := godementWhittaker_uniform_gauge_bound (𝕜 := ℂ) (n := n) hI false h0 le_rfl one_pos N Φ |C₂|
    refine ⟨Cc, fun τ hτ g => hc _ _ _ β (xc0 _) (hν τ hτ) (hf.wh τ hτ) (fun g => ?_) g⟩
    exact (h2 τ hτ g).trans ((mul_le_mul_of_nonneg_right (le_abs_self C₂) (SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _)).trans
      (mul_le_mul_of_nonneg_left (gg_monotone_exponent (by linarith) 0 g) (abs_nonneg C₂)))
theorem isHolomorphicWhittakerFamily_iterated_godement (hI : IwasawaMeasureFormula) {m : ℕ} (R α' : ℝ) (u v : ℕ → ℂ) (w : G ℂ m → ℂ) (Φ : Tw ℂ) (h0 : 0 ≤ α') (hw : WhittakerWithSharpGauge false α' w) (d : ℕ) :
    ∃ β : ℝ, 0 ≤ β ∧ IsHolomorphicWhittakerFamily R β (fun τ => unramifiedPadding (fun j => u j + τ * v j) w (fun j => Φ j) d) := by
  induction d with
  | zero =>
    refine ⟨α' + 1, by linarith, fun τ hτ => whittaker_gauge_of_le hw (by linarith), fun g => differentiableOn_const _, fun N => ?_⟩
    obtain ⟨C, hC⟩ := hw.bd 1 one_pos N
    exact ⟨C, fun τ hτ g => hC g⟩
  | succ d ih =>
    obtain ⟨β, b0, hf⟩ := ih
    exact ⟨_, by positivity, isHolomorphicWhittakerFamily_godement hI hf (u d) (v d) (le_max_right β (‖u d‖ + R * ‖v d‖)) (b0.trans (le_max_left _ _)) (le_max_left _ _) (Φ (m + d))⟩
end CyclicBaseChange.I.GodementUniformBounds
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GodementUniformBounds
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral
variable {n : ℕ}
theorem psi_dom (hI : IwasawaMeasureFormula) {α β R : ℝ} {W : G ℂ (n + 1) → ℂ} {w : ℂ → G ℂ n → ℂ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hW : WhittakerWithSharpGauge true α W)
    (hf : IsHolomorphicWhittakerFamily R β w) {σ₁ σ₂ : ℝ} (h1 : α + 1 + β < σ₁) (h2 : α + 1 + β < σ₂) : ∃ B : G ℂ n → ℝ, Integrable B (νS ℂ n) ∧
      ∀ τ ∈ Metric.ball (0 : ℂ) R, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ∀ h, ‖W (em h) * w τ h * ab (dt h) (s - 1 / 2)‖ ≤ B h := by
  have one : ∀ σ, α + 1 + β < σ → ∃ B : G ℂ n → ℝ, Integrable B (νS ℂ n) ∧ ∀ τ ∈ Metric.ball (0 : ℂ) R, ∀ h,
      ‖W (em h)‖ * ‖w τ h‖ * ‖dt h‖ ^ (dk ℂ * (σ - 1 / 2)) ≤ B h := fun σ hσ => by
    obtain ⟨N, i, -⟩ := (ArchimedeanWhittakerTheory.GodementSections.gauge_integrable_of_iwasawaMeasureFormula hI ℂ n (α + 1) β σ (by linarith) hβ).1 (by linarith)
    obtain ⟨C₁, c₁⟩ := hW.bd 1 one_pos N
    obtain ⟨C₂, c₂⟩ := hf.bd 0
    refine ⟨_, i.const_mul (|C₁| * |C₂|), fun τ hτ h => ?_⟩
    have a₁ := (c₁ (em h)).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _))
    have a₂ := (c₂ τ hτ h).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _))
    calc _ ≤ |C₁| * gg (α + 1) N (em h) * (|C₂| * gg β 0 h) * ‖dt h‖ ^ (dk ℂ * (σ - 1 / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul a₁ a₂ (norm_nonneg _) ((norm_nonneg _).trans a₁)) (by positivity)
      _ = _ := by ring
  obtain ⟨B₁, i₁, b₁⟩ := one σ₁ h1
  obtain ⟨B₂, i₂, b₂⟩ := one σ₂ h2
  refine ⟨fun h => B₁ h + B₂ h, i₁.add i₂, fun τ hτ s s1 s2 h => ?_⟩
  have d0 := norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ h)
  have dd : (0 : ℝ) ≤ dk ℂ := by positivity
  have e : ‖ab (dt h) (s - 1 / 2)‖ = ‖dt h‖ ^ (dk ℂ * (s.re - 1 / 2)) := by
    rw [ab_norm (SchwartzFiniteDifferences.glDet_ne_zero₃ h)]; simp
  have q := rpow_le_rpow_add_rpow (a := dk ℂ * (σ₁ - 1 / 2)) (b := dk ℂ * (s.re - 1 / 2)) (c := dk ℂ * (σ₂ - 1 / 2)) d0 (by gcongr) (by gcongr)
  rw [norm_mul, norm_mul, e]
  calc _ ≤ ‖W (em h)‖ * ‖w τ h‖ * (‖dt h‖ ^ (dk ℂ * (σ₁ - 1 / 2)) + ‖dt h‖ ^ (dk ℂ * (σ₂ - 1 / 2))) := by gcongr
    _ ≤ _ := by rw [mul_add]; exact add_le_add (b₁ τ hτ h) (b₂ τ hτ h)
theorem psi_fam (hI : IwasawaMeasureFormula) {α β R : ℝ} {W : G ℂ (n + 1) → ℂ} {w : ℂ → G ℂ n → ℂ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hW : WhittakerWithSharpGauge true α W)
    (hf : IsHolomorphicWhittakerFamily R β w) : (∀ s : ℂ, α + β + 2 < s.re → DifferentiableOn ℂ (fun τ : ℂ => AdjacentRankRankinSelbergIntegral s W (w τ)) (Metric.ball 0 R)) ∧
    (∀ τ ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (fun s => AdjacentRankRankinSelbergIntegral s W (w τ)) {s | α + β + 2 < s.re}) ∧
    ∃ C : ℝ, ∀ τ ∈ Metric.ball (0 : ℂ) R, ∀ s : ℂ, α + β + 2 < s.re → s.re < α + β + 2 + 2 → ‖AdjacentRankRankinSelbergIntegral s W (w τ)‖ ≤ C := by
  have cF : ∀ τ ∈ Metric.ball (0 : ℂ) R, ∀ s, Continuous fun h : G ℂ n => W (em h) * w τ h * ab (dt h) (s - 1 / 2) := fun τ hτ s =>
    ((hW.cont.comp ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.em_cont).mul (hf.wh τ hτ).cont).mul (ab_cont _)
  refine ⟨fun s hs => ?_, fun τ hτ => ?_, ?_⟩
  · obtain ⟨B, iB, hB⟩ := psi_dom hI hα hβ hW hf (σ₁ := s.re) (σ₂ := s.re) (by linarith) (by linarith)
    exact RankinSelbergTheory.holo_int (G := fun τ h => W (em h) * w τ h * ab (dt h) (s - 1 / 2)) Metric.isOpen_ball
      (fun h => ((hf.hol h).const_mul _).mul_const _) (fun τ hτ => (cF τ hτ s).aestronglyMeasurable)
      fun τ₀ h₀ => ⟨B, iB, _, Metric.isOpen_ball.mem_nhds h₀, .of_forall fun h τ hτ => hB τ hτ s le_rfl le_rfl h⟩
  · refine RankinSelbergTheory.holo_int (G := fun s h => W (em h) * w τ h * ab (dt h) (s - 1 / 2)) (isOpen_lt continuous_const Complex.continuous_re)
      (fun h => (((ab_diff (SchwartzFiniteDifferences.glDet_ne_zero₃ h) (f := fun s => s - 1 / 2) (by fun_prop)).const_mul (W (em h) * w τ h)).differentiableOn))
      (fun s _ => (cF τ hτ s).aestronglyMeasurable) fun s₀ h₀ => ?_
    have h₀' : α + β + 2 < s₀.re := h₀
    obtain ⟨B, iB, hB⟩ := psi_dom hI hα hβ hW hf (σ₁ := (α + β + 2 + s₀.re) / 2) (σ₂ := s₀.re + 1) (by linarith) (by linarith)
    have o : {s : ℂ | (α + β + 2 + s₀.re) / 2 < s.re ∧ s.re < s₀.re + 1} ∈ 𝓝 s₀ :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        ⟨by show _ < s₀.re; linarith, by show s₀.re < _; linarith⟩
    exact ⟨B, iB, _, o, .of_forall fun h s hs => hB τ hτ s hs.1.le hs.2.le h⟩
  · obtain ⟨B, iB, hB⟩ := psi_dom hI hα hβ hW hf (σ₁ := α + β + 2) (σ₂ := α + β + 2 + 2) (by linarith) (by linarith)
    exact ⟨∫ h, B h ∂νS ℂ n, fun τ hτ s s1 s2 =>
      norm_integral_le_of_norm_le iB (.of_forall fun h => hB τ hτ s s1.le s2.le h)⟩
end CyclicBaseChange.I.GodementUniformBounds
namespace CyclicBaseChange.I
open ArchimedeanWhittakerTheory.GodementSections
theorem holomorphy_in_exponents (hI : IwasawaMeasureFormula) : PaddingHolomorphy := fun m d α α' R u v W w Φ hα hα' hW hw => by
  obtain ⟨β, b0, hf⟩ := GodementUniformBounds.isHolomorphicWhittakerFamily_iterated_godement hI R α' u v w Φ hα' hw d
  exact ⟨α + β + 2, GodementUniformBounds.psi_fam hI hα b0 hW hf⟩
end CyclicBaseChange.I
end
end
