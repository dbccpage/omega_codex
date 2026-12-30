import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.ArchimedeanHeight
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
section
open MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates BaseChangeAndInduction

variable {X : Type} [MeasurableSpace X]

def MellinIntegral₂ (ν : Measure X) (ad : X → ℝ) (P : X → ℂ) (s : ℂ) : ℂ := ∫ h, P h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2) ∂ν

def IsUniformlyDominatedFamily (ν : Measure X) (ad : X → ℝ) (P : ℂ → X → ℂ) (U : Set ℂ) (x : ℝ) : Prop :=
  ∀ a b : ℝ, x < a → a ≤ b → ∃ D : X → ℝ, Integrable (fun h => D h * ad h ^ (a - 1 / 2)) ν ∧
    Integrable (fun h => D h * ad h ^ (b - 1 / 2)) ν ∧ ∀ τ ∈ U, ∀ h, ‖P τ h‖ ≤ D h

def IsEntireGluing (x : ℝ) (A B G : ℂ → ℂ) : Prop := Differentiable ℂ G ∧ (∀ s : ℂ, (x < s.re → G s = A s) ∧ (s.re < -x → G s = B s)) ∧
  ∀ b : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ b → ‖G s‖ ≤ C * Real.exp (C * s.im ^ 2)

section mel
variable {ν : Measure X} {ad : X → ℝ} (ha : ∀ h, 0 < ad h) (hm : Measurable ad) {P : ℂ → X → ℂ} {U : Set ℂ} {x : ℝ}
include ha

theorem nrm (h : X) (p : ℂ) (s : ℂ) : ‖p * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2)‖ = ‖p‖ * ad h ^ (s.re - 1 / 2) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ha h)]
  simp

theorem two {D : X → ℝ} {p : ℂ} {h : X} {a b : ℝ} {s : ℂ} (hp : ‖p‖ ≤ D h) (h1 : a ≤ s.re) (h2 : s.re ≤ b) :
    ‖p * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2)‖ ≤ D h * ad h ^ (a - 1 / 2) + D h * ad h ^ (b - 1 / 2) := by
  rw [nrm ha]
  have r2 := rpow_le_two (ha h) (show a - 1 / 2 ≤ s.re - 1 / 2 by linarith) (show s.re - 1 / 2 ≤ b - 1 / 2 by linarith)
  have D0 : 0 ≤ D h := (norm_nonneg _).trans hp
  have p0 := Real.rpow_nonneg (ha h).le (s.re - 1 / 2)
  calc ‖p‖ * ad h ^ (s.re - 1 / 2) ≤ D h * (ad h ^ (a - 1 / 2) + ad h ^ (b - 1 / 2)) := by gcongr
    _ = _ := by ring

theorem mellin_bounded_on_vertical_strip (hD : IsUniformlyDominatedFamily ν ad P U x) (Pm : ∀ τ, Measurable (P τ)) (a b : ℝ) (xa : x < a) :
    ∃ C : ℝ, ∀ τ ∈ U, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖MellinIntegral₂ ν ad (P τ) s‖ ≤ C := by
  by_cases ab : a ≤ b
  · obtain ⟨D, i1, i2, hb⟩ := hD a b xa ab
    refine ⟨∫ h, (D h * ad h ^ (a - 1 / 2) + D h * ad h ^ (b - 1 / 2)) ∂ν, fun τ hτ s h1 h2 => ?_⟩
    exact norm_integral_le_of_norm_le (i1.add i2) (Eventually.of_forall fun h => two ha (hb τ hτ h) h1 h2)
  · exact ⟨0, fun τ _ s h1 h2 => absurd (h1.trans h2) ab⟩

include hm
theorem measurable_ofReal_cpow (z : ℂ) : Measurable fun h => ((ad h : ℝ) : ℂ) ^ z := (Complex.measurable_ofReal.comp hm).pow_const z

theorem integrable_mellinIntegrand (hD : IsUniformlyDominatedFamily ν ad P U x) (Pm : ∀ τ, Measurable (P τ)) {τ : ℂ} (hτ : τ ∈ U) {s : ℂ} (hs : x < s.re) :
    Integrable (fun h => P τ h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2)) ν := by
  obtain ⟨D, i1, i2, hb⟩ := hD s.re s.re hs le_rfl
  exact (i1.add i2).mono' ((Pm τ).mul (measurable_ofReal_cpow ha hm _)).aestronglyMeasurable
    (Eventually.of_forall fun h => two ha (hb τ hτ h) le_rfl le_rfl)

theorem mellin_differentiableOn_halfPlane (hD : IsUniformlyDominatedFamily ν ad P U x) (Pm : ∀ τ, Measurable (P τ)) {τ : ℂ} (hτ : τ ∈ U) :
    DifferentiableOn ℂ (MellinIntegral₂ ν ad (P τ)) {s | x < s.re} := by
  refine ArchimedeanWhittakerTheory.holInt (half_open x) (fun s h => P τ h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2)) (Eventually.of_forall fun h => ?_)
    (fun s _ => ((Pm τ).mul (measurable_ofReal_cpow ha hm _)).aestronglyMeasurable) fun s₀ h0 => ?_
  · refine Differentiable.differentiableOn ?_
    refine (differentiable_const _).mul fun s => ?_
    exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.2 (ha h).ne'))
  · have h0' : x < s₀.re := h0
    obtain ⟨D, i1, i2, hb⟩ := hD ((x + s₀.re) / 2) (s₀.re + 1) (by linarith) (by linarith)
    have S : {s : ℂ | (x + s₀.re) / 2 < s.re ∧ s.re < s₀.re + 1} ∈ 𝓝 s₀ :=
      ((half_open _).inter (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨by show _ < s₀.re; linarith, by show s₀.re < _; linarith⟩
    exact ⟨_, S, _, i1.add i2, Eventually.of_forall fun h s hs => two ha (hb τ hτ h) hs.1.le hs.2.le⟩

theorem mellin_differentiableOn_parameter (hU : IsOpen U) (hD : IsUniformlyDominatedFamily ν ad P U x) (Pm : ∀ τ, Measurable (P τ)) (Pd : ∀ h, DifferentiableOn ℂ (P · h) U)
    {s : ℂ} (hs : x < s.re) : DifferentiableOn ℂ (fun τ => MellinIntegral₂ ν ad (P τ) s) U := by
  refine ArchimedeanWhittakerTheory.holInt hU (fun τ h => P τ h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2)) (Eventually.of_forall fun h => ?_)
    (fun τ _ => ((Pm τ).mul (measurable_ofReal_cpow ha hm _)).aestronglyMeasurable) fun τ₀ h0 => ?_
  · exact (Pd h).mul (differentiableOn_const _)
  · obtain ⟨D, i1, i2, hb⟩ := hD s.re s.re hs le_rfl
    exact ⟨U, hU.mem_nhds h0, _, i1.add i2, Eventually.of_forall fun h τ hτ => two ha (hb τ hτ h) le_rfl le_rfl⟩
end mel

theorem bd_mul {u v : ℂ} {K C y : ℝ} (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ C * Real.exp (C * y)) (hy : 0 ≤ y) :
    ‖u * v‖ ≤ (K * |C| + |C|) * Real.exp ((K * |C| + |C|) * y) := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans hu
  have c0 := abs_nonneg C
  have e1 : Real.exp (C * y) ≤ Real.exp (|C| * y) := Real.exp_le_exp.2 (by gcongr; exact le_abs_self C)
  have e2 : Real.exp (|C| * y) ≤ Real.exp ((K * |C| + |C|) * y) := Real.exp_le_exp.2 (by
    gcongr; nlinarith [mul_nonneg K0 c0])
  have v1 : ‖v‖ ≤ |C| * Real.exp (|C| * y) := hv.trans (by
    calc C * Real.exp (C * y) ≤ |C| * Real.exp (C * y) := by gcongr; exact le_abs_self C
      _ ≤ _ := by gcongr)
  rw [norm_mul]
  calc ‖u‖ * ‖v‖ ≤ K * (|C| * Real.exp (|C| * y)) := by gcongr
    _ ≤ (K * |C| + |C|) * Real.exp ((K * |C| + |C|) * y) := by
      have := Real.exp_pos (|C| * y)
      calc K * (|C| * Real.exp (|C| * y)) = (K * |C|) * Real.exp (|C| * y) := by ring
        _ ≤ (K * |C| + |C|) * Real.exp (|C| * y) := by gcongr; linarith
        _ ≤ _ := by gcongr

theorem bd_sq {z : ℝ} {C y : ℝ} (C0 : 0 ≤ C) (hz : z ≤ C * Real.exp (C * |y|)) :
    z ≤ (C * Real.exp C + C) * Real.exp ((C * Real.exp C + C) * y ^ 2) := by
  have y1 : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  have e0 := Real.exp_pos C
  have e1 : Real.exp (C * |y|) ≤ Real.exp C * Real.exp (C * y ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have y2 := sq_nonneg y
  have e2 : Real.exp (C * y ^ 2) ≤ Real.exp ((C * Real.exp C + C) * y ^ 2) := Real.exp_le_exp.2 (by
    gcongr; nlinarith [mul_nonneg C0 e0.le])
  calc z ≤ C * (Real.exp C * Real.exp (C * y ^ 2)) := hz.trans (by gcongr)
    _ = (C * Real.exp C) * Real.exp (C * y ^ 2) := by ring
    _ ≤ (C * Real.exp C + C) * Real.exp (C * y ^ 2) := by gcongr; linarith
    _ ≤ _ := by gcongr

theorem link_line (hL : ArchimedeanWhittakerTheory.R.Link) {ν : Measure X} {ad : X → ℝ} (ha : ∀ h, 0 < ad h) (hm : Measurable ad)
    {P Q : ℂ → X → ℂ} {U V : Set ℂ} {x : ℝ} {aa bb : ℂ → ℂ → ℂ} (hU : IsOpen U) (hc : Convex ℝ U) (hV : IsOpen V)
    (hn : V.Nonempty) (hVU : V ⊆ U) (x0 : 0 ≤ x) (Pm : ∀ τ, Measurable (P τ)) (Qm : ∀ τ, Measurable (Q τ))
    (Pd : ∀ h, DifferentiableOn ℂ (P · h) U) (Qd : ∀ h, DifferentiableOn ℂ (Q · h) U)
    (DP : IsUniformlyDominatedFamily ν ad P U x) (DQ : IsUniformlyDominatedFamily ν ad Q U x)
    (as : ∀ τ ∈ U, Differentiable ℂ (aa · τ)) (bs : ∀ τ ∈ U, Differentiable ℂ (bb · τ))
    (at' : ∀ s, DifferentiableOn ℂ (aa s) U) (bt : ∀ s, DifferentiableOn ℂ (bb s) U)
    (gr : ∀ R : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ R → ∀ τ ∈ U, ‖aa s τ‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖bb s τ‖ ≤ C * Real.exp (C * |s.im|))
    (hG : ∀ τ ∈ V, ∃ G, IsEntireGluing x (fun s => MellinIntegral₂ ν ad (P τ) s * aa s τ) (fun s => MellinIntegral₂ ν ad (Q τ) (1 - s) * bb s τ) G) :
    ∀ τ ∈ U, ∃ G, IsEntireGluing x (fun s => MellinIntegral₂ ν ad (P τ) s * aa s τ) (fun s => MellinIntegral₂ ν ad (Q τ) (1 - s) * bb s τ) G := by
  refine hL ℂ U V x (fun s τ => MellinIntegral₂ ν ad (P τ) s * aa s τ) (fun s τ => MellinIntegral₂ ν ad (Q τ) (1 - s) * bb s τ) hU hc hV hn hVU
    (fun τ hτ => ⟨?_, ?_⟩) (fun s => ⟨fun hs => ?_, fun hs => ?_⟩) ?_ hG
  · exact (mellin_differentiableOn_halfPlane ha hm DP Pm hτ).mul (as τ hτ).differentiableOn
  · refine DifferentiableOn.mul ?_ (bs τ hτ).differentiableOn
    refine (mellin_differentiableOn_halfPlane ha hm DQ Qm hτ).comp (by fun_prop) fun s hs => ?_
    have : s.re < -x := hs
    show x < (1 - s).re
    simp only [Complex.sub_re, Complex.one_re]; linarith
  · exact (mellin_differentiableOn_parameter ha hm hU DP Pm Pd hs).mul (at' s)
  · exact (mellin_differentiableOn_parameter ha hm hU DQ Qm Qd (by simp only [Complex.sub_re, Complex.one_re]; linarith)).mul (bt s)
  · intro a b xa p₀ hp
    obtain ⟨C1, h1⟩ := mellin_bounded_on_vertical_strip ha DP Pm a b xa
    obtain ⟨C2, h2⟩ := mellin_bounded_on_vertical_strip ha DQ Qm (1 + a) (1 + b) (by linarith)
    obtain ⟨C3, h3⟩ := gr (max |a| |b|)
    refine ⟨(|C1| + |C2|) * |C3| + |C3|, ?_⟩
    filter_upwards [hU.mem_nhds hp] with τ hτ s sa sb
    have hr : |s.re| ≤ max |a| |b| := abs_le_max_abs_abs sa sb
    have hr' : |(-s).re| ≤ max |a| |b| := by simpa using hr
    constructor
    · exact bd_mul ((h1 τ hτ s sa sb).trans ((le_abs_self _).trans (by linarith [abs_nonneg C2]))) (h3 s hr τ hτ).1 (abs_nonneg _)
    · have i : (-s).im = -s.im := by simp
      have := (h3 (-s) hr' τ hτ).2
      rw [i, abs_neg] at this
      refine bd_mul ((h2 τ hτ (1 - -s) ?_ ?_).trans ((le_abs_self _).trans (by linarith [abs_nonneg C1]))) this (abs_nonneg _)
      · simp; linarith
      · simp; linarith

theorem glue {Z Zd aa bb : ℂ → ℂ} {a' x : ℝ} (h2 : a' < 1 / 2) (hx : a' ≤ x) (Zh : DifferentiableOn ℂ Z {s | a' < s.re})
    (Zdh : DifferentiableOn ℂ Zd {s | a' < s.re}) (Zb : ∀ a b : ℝ, a' < a → ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Z s‖ ≤ C)
    (Zdb : ∀ a b : ℝ, a' < a → ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Zd s‖ ≤ C)
    (as : Differentiable ℂ aa) (bs : Differentiable ℂ bb)
    (gr : ∀ R : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ R → ‖aa s‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖bb s‖ ≤ C * Real.exp (C * |s.im|))
    (E : ∀ s : ℂ, a' < s.re → s.re < 1 - a' → Z s * aa s = Zd (1 - s) * bb s) :
    ∃ G, IsEntireGluing x (fun s => Z s * aa s) (fun s => Zd (1 - s) * bb s) G := by
  set G : ℂ → ℂ := fun s => if 1 / 2 ≤ s.re then Z s * aa s else Zd (1 - s) * bb s with hGd
  have e1 : ∀ s : ℂ, a' < s.re → G s = Z s * aa s := fun s hs => by
    simp only [hGd]; split_ifs with h
    · rfl
    · exact (E s hs (by linarith [not_le.1 h])).symm
  have e2 : ∀ s : ℂ, s.re < 1 - a' → G s = Zd (1 - s) * bb s := fun s hs => by
    simp only [hGd]; split_ifs with h
    · exact E s (by linarith) hs
    · rfl
  have d2 : DifferentiableOn ℂ (fun s => Zd (1 - s) * bb s) {s | s.re < 1 - a'} := by
    refine DifferentiableOn.mul ?_ bs.differentiableOn
    refine Zdh.comp (by fun_prop) fun s hs => ?_
    have : s.re < 1 - a' := hs
    show a' < (1 - s).re
    simp only [Complex.sub_re, Complex.one_re]; linarith
  refine ⟨G, fun s => ?_, fun s => ⟨fun hs => e1 s (by linarith), fun hs => e2 s (by linarith)⟩, fun b => ?_⟩
  · rcases lt_or_ge a' s.re with h | h
    · have o := (half_open a').mem_nhds h
      exact ((Zh.mul as.differentiableOn).differentiableAt o).congr_of_eventuallyEq
        (by filter_upwards [o] with t ht using e1 t ht)
    · have o : {t : ℂ | t.re < 1 - a'} ∈ 𝓝 s := (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by
        show s.re < _; linarith)
      exact (d2.differentiableAt o).congr_of_eventuallyEq (by filter_upwards [o] with t ht using e2 t ht)
  · obtain ⟨C1, c1⟩ := Zb (1 / 2) b h2
    obtain ⟨C2, c2⟩ := Zdb (1 / 2) (1 + b) h2
    obtain ⟨C3, c3⟩ := gr b
    set K := |C1| + |C2|
    set D := K * |C3| + |C3|
    have D0 : 0 ≤ D := by positivity
    refine ⟨D * Real.exp D + D, fun s hs => ?_⟩
    refine bd_sq D0 ?_
    have hb := abs_le.1 hs
    rcases le_or_gt (1 / 2) s.re with h | h
    · rw [e1 s (by linarith)]
      exact bd_mul ((c1 s h hb.2).trans ((le_abs_self _).trans (by simp only [K]; linarith [abs_nonneg C2]))) (c3 s hs).1 (abs_nonneg _)
    · rw [e2 s (by linarith)]
      refine bd_mul ((c2 (1 - s) ?_ ?_).trans ((le_abs_self _).trans (by simp only [K]; linarith [abs_nonneg C1]))) (c3 s hs).2 (abs_nonneg _)
      · simp; linarith
      · simp; linarith

theorem functional_equation_change_of_factors {Z Zd aa bb aa2 bb2 G : ℂ → ℂ} {a' x : ℝ} (hG : IsEntireGluing x (fun s => Z s * aa s) (fun s => Zd (1 - s) * bb s) G)
    (Zh : DifferentiableOn ℂ Z {s | a' < s.re}) (Zdh : DifferentiableOn ℂ Zd {s | a' < s.re})
    (as : Differentiable ℂ aa) (bs : Differentiable ℂ bb) (c : ∀ s, aa s * bb2 s = aa2 s * bb s) {z : ℂ} (bz : bb z ≠ 0)
    (as2 : Differentiable ℂ aa2) (bs2 : Differentiable ℂ bb2) :
    ∀ s : ℂ, a' < s.re → s.re < 1 - a' → Z s * aa2 s = Zd (1 - s) * bb2 s := by
  obtain ⟨Gd, GE, -⟩ := hG
  have e1 : ∀ s : ℂ, a' < s.re → G s - Z s * aa s = 0 := half_zero (X' := x)
    (Gd.differentiableOn.sub (Zh.mul as.differentiableOn)) fun s hs => sub_eq_zero.2 ((GE s).1 hs)
  have e2 : ∀ t : ℂ, a' < t.re → G (1 - t) - Zd t * bb (1 - t) = 0 := half_zero (X' := 1 + x)
    (((Gd.comp (by fun_prop : Differentiable ℂ fun t : ℂ => 1 - t))).differentiableOn.sub
      (Zdh.mul (bs.comp (by fun_prop : Differentiable ℂ fun t : ℂ => 1 - t)).differentiableOn)) fun t ht => by
      have := (GE (1 - t)).2 (by simp; linarith)
      simp only [sub_sub_cancel] at this
      exact sub_eq_zero.2 this
  have o : IsOpen {s : ℂ | a' < s.re ∧ s.re < 1 - a'} :=
    (half_open a').inter (isOpen_lt Complex.continuous_re continuous_const)
  have f1 : ContinuousOn (fun s => Z s * aa2 s - Zd (1 - s) * bb2 s) {s : ℂ | a' < s.re ∧ s.re < 1 - a'} := by
    refine DifferentiableOn.continuousOn (𝕜 := ℂ) ?_
    refine ((Zh.mul as2.differentiableOn).mono fun s hs => hs.1).sub (DifferentiableOn.mul ?_ bs2.differentiableOn)
    refine Zdh.comp (by fun_prop) fun s hs => ?_
    show a' < (1 - s).re
    have := hs.2
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have := zero_of_mul o f1 (isMeromorphicNowhereLocallyZero_of_entire bs bz) fun s hs => by
    have a1 := sub_eq_zero.1 (e1 s hs.1)
    have a2 := sub_eq_zero.1 (e2 (1 - s) (by simp; linarith [hs.2]))
    simp only [sub_sub_cancel] at a2
    have a3 : Z s * aa s = Zd (1 - s) * bb s := a1.symm.trans a2
    have a4 := c s
    linear_combination bb2 s * a3 - Z s * a4
  exact fun s h1 h2 => sub_eq_zero.1 (this s ⟨h1, h2⟩)
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
section
open MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates BaseChangeAndInduction

def uu (s : ℂ) : ℂ := 1 - Complex.I * s
theorem uu_re_eq_one_add_im (s : ℂ) : (uu s).re = 1 + s.im := by simp [uu]
theorem uu_im_eq_neg_re (s : ℂ) : (uu s).im = -s.re := by simp [uu]
theorem uu_pow_three_re (s : ℂ) : ((uu s) ^ 3).re = (1 + s.im) ^ 3 - 3 * (1 + s.im) * s.re ^ 2 := by
  have : ∀ z : ℂ, (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := fun z => by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
  rw [this, uu_re_eq_one_add_im, uu_im_eq_neg_re]; ring
theorem differentiable_uu : Differentiable ℂ uu := by unfold uu; fun_prop
theorem one_add_im_le_norm_uu {s : ℂ} (h : 0 ≤ s.im) : 1 + s.im ≤ ‖uu s‖ := by
  have := Complex.abs_re_le_norm (uu s)
  rw [uu_re_eq_one_add_im, abs_of_nonneg (by linarith)] at this; exact this
theorem norm_uu_le_one_add_abs_re_add_im {s : ℂ} (h : 0 ≤ s.im) : ‖uu s‖ ≤ 1 + |s.re| + s.im := by
  have := Complex.norm_le_abs_re_add_abs_im (uu s)
  rw [uu_re_eq_one_add_im, uu_im_eq_neg_re, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 + s.im)] at this; linarith
theorem uu_ne_zero_of_im_nonneg {s : ℂ} (h : 0 ≤ s.im) : uu s ≠ 0 := fun e => by
  have := one_add_im_le_norm_uu h; rw [e, norm_zero] at this; linarith

theorem phragmenLindelof_half_strip_polynomial {F : ℂ → ℂ} {Xr T T' C B : ℝ} {N : ℕ} (X0 : 0 < Xr) (T0 : 0 ≤ T') (hT : T' < T)
    (hF : DifferentiableOn ℂ F {s | T' < s.im})
    (hg : ∀ s : ℂ, |s.re| ≤ Xr → T ≤ s.im → ‖F s‖ ≤ C * Real.exp (C * s.im ^ 2))
    (hb : ∀ s : ℂ, |s.re| = Xr → T ≤ s.im → ‖F s‖ ≤ B * (1 + s.im) ^ N) :
    ∃ B' : ℝ, ∀ s : ℂ, |s.re| ≤ Xr → T ≤ s.im → ‖F s‖ ≤ B' * (1 + Xr + s.im) ^ N := by
  set F1 : ℂ → ℂ := fun s => F s / uu s ^ N with hF1
  have d1 : DifferentiableOn ℂ F1 {s | T' < s.im} := hF.div (differentiable_uu.pow N).differentiableOn fun s hs =>
    pow_ne_zero _ (uu_ne_zero_of_im_nonneg (T0.trans (le_of_lt hs)))
  have n1 : ∀ s : ℂ, 0 ≤ s.im → ‖F1 s‖ * (1 + s.im) ^ N ≤ ‖F s‖ := fun s h => by
    have u0 := uu_ne_zero_of_im_nonneg h
    have : ‖F s‖ = ‖F1 s‖ * ‖uu s‖ ^ N := by
      simp only [hF1, norm_div, norm_pow]; field_simp
    rw [this]
    have := one_add_im_le_norm_uu h
    gcongr
  have n2 : ∀ s : ℂ, 0 ≤ s.im → ‖F1 s‖ ≤ ‖F s‖ := fun s h => by
    have := n1 s h
    have o : 1 ≤ (1 + s.im) ^ N := one_le_pow₀ (by linarith)
    nlinarith [norm_nonneg (F1 s)]
  have Kc : IsCompact (Icc (-Xr) Xr ×ℂ ({T} : Set ℝ)) := isCompact_Icc.reProdIm isCompact_singleton
  obtain ⟨b2, hb2⟩ := Kc.exists_bound_of_continuousOn (f := F1) (d1.continuousOn.mono fun s hs => by
    have : s.im = T := hs.2
    show T' < s.im
    rw [this]; exact hT)
  set B3 := |B| + |b2| + 1 with hB3
  have T1 : 0 ≤ T := T0.trans hT.le
  have main : ∀ ε : ℝ, 0 < ε → ∀ s : ℂ, |s.re| ≤ Xr → T ≤ s.im →
      ‖F1 s‖ * Real.exp (-ε * ((uu s) ^ 3).re) ≤ B3 * Real.exp (2 * ε * Xr ^ 3) := by
    intro ε ε0 s hs hs2
    set A := 2 * |C| + 3 * ε * Xr ^ 2 with hA
    set Y := max (s.im + 1) (A / ε) with hY
    have Y1 : s.im + 1 ≤ Y := le_max_left _ _
    have Y2 : A / ε ≤ Y := le_max_right _ _
    set E : ℂ → ℂ := fun z => Complex.exp (-(ε : ℂ) * (uu z) ^ 3) with hE
    have En : ∀ z, ‖E z‖ = Real.exp (-ε * ((uu z) ^ 3).re) := fun z => by
      simp only [hE, Complex.norm_exp]; congr 1; simp
    have E2 : ∀ z : ℂ, |z.re| ≤ Xr → 0 ≤ z.im → ‖E z‖ ≤ Real.exp (2 * ε * Xr ^ 3) := fun z h1 h2 => by
      rw [En, uu_pow_three_re]
      refine Real.exp_le_exp.2 ?_
      have a1 : z.re ^ 2 ≤ Xr ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h1).1]) (abs_le.1 h1).2
      have a2 : 0 ≤ (1 + z.im - Xr) ^ 2 * (1 + z.im + 2 * Xr) := by positivity
      have a3 : (1 + z.im) * z.re ^ 2 ≤ (1 + z.im) * Xr ^ 2 := by gcongr
      nlinarith
    have nz : ∀ z : ℂ, T ≤ z.im → 0 ≤ z.im := fun z h => T1.trans h
    have hU : Bornology.IsBounded (Ioo (-Xr) Xr ×ℂ Ioo T Y) :=
      (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
    have TY : T < Y := by linarith
    have XX : -Xr < Xr := by linarith
    have cl : closure (Ioo (-Xr) Xr ×ℂ Ioo T Y) = Icc (-Xr) Xr ×ℂ Icc T Y := by
      rw [Complex.closure_reProdIm, closure_Ioo XX.ne, closure_Ioo TY.ne]
    have hEd : Differentiable ℂ E := fun z => ((differentiableAt_const _).mul ((differentiable_uu z).pow 3)).cexp
    have hd : DiffContOnCl ℂ (fun z => F1 z * E z) (Ioo (-Xr) Xr ×ℂ Ioo T Y) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [cl]
      refine (d1.mul hEd.differentiableOn).mono fun z hz => ?_
      have : T ≤ z.im := hz.2.1
      show T' < z.im
      linarith
    have rhs0 : 1 ≤ B3 * Real.exp (2 * ε * Xr ^ 3) := by
      have a : 1 ≤ Real.exp (2 * ε * Xr ^ 3) := Real.one_le_exp (by positivity)
      have b : 1 ≤ B3 := by simp only [hB3]; linarith [abs_nonneg B, abs_nonneg b2]
      nlinarith
    have bdry : ∀ z : ℂ, |z.re| ≤ Xr → T ≤ z.im → ‖F1 z‖ ≤ B3 → ‖F1 z * E z‖ ≤ B3 * Real.exp (2 * ε * Xr ^ 3) := fun z h1 h2 h3 => by
      rw [norm_mul]
      have := E2 z h1 (nz z h2)
      gcongr
    have fr : ∀ z ∈ frontier (Ioo (-Xr) Xr ×ℂ Ioo T Y), ‖F1 z * E z‖ ≤ B3 * Real.exp (2 * ε * Xr ^ 3) := by
      rw [Complex.frontier_reProdIm, frontier_Ioo XX, frontier_Ioo TY, closure_Ioo XX.ne, closure_Ioo TY.ne]
      rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have h1' : |z.re| ≤ Xr := abs_le.2 h1
        rcases h2 with h2 | h2
        · have h2' : z.im = T := h2
          refine bdry z h1' h2'.ge ?_
          have : ‖F1 z‖ ≤ b2 := hb2 z ⟨h1, h2⟩
          simp only [hB3]; linarith [abs_nonneg B, le_abs_self b2]
        · have h2' : z.im = Y := h2
          refine le_trans ?_ rhs0
          have y0 : 0 ≤ z.im := by linarith
          set v := 1 + z.im with hv
          have v1 : 1 ≤ v := by linarith
          have f1 : ‖F1 z‖ ≤ C * Real.exp (C * z.im ^ 2) := (n2 z y0).trans (hg z h1' (by linarith))
          have c1 : C * Real.exp (C * z.im ^ 2) ≤ Real.exp (2 * |C| * v ^ 2) := by
            have a1 : C ≤ Real.exp |C| := (le_abs_self C).trans (by linarith [Real.add_one_le_exp |C|])
            have a2 : Real.exp (C * z.im ^ 2) ≤ Real.exp (|C| * z.im ^ 2) := Real.exp_le_exp.2 (by
              gcongr; exact le_abs_self C)
            have a3 : |C| + |C| * z.im ^ 2 ≤ 2 * |C| * v ^ 2 := by
              have : 1 + z.im ^ 2 ≤ 2 * v ^ 2 := by nlinarith
              nlinarith [abs_nonneg C]
            calc C * Real.exp (C * z.im ^ 2) ≤ Real.exp |C| * Real.exp (|C| * z.im ^ 2) := by gcongr
              _ = Real.exp (|C| + |C| * z.im ^ 2) := (Real.exp_add _ _).symm
              _ ≤ _ := Real.exp_le_exp.2 a3
          have c2 : ‖E z‖ ≤ Real.exp (-ε * v ^ 3 + 3 * ε * Xr ^ 2 * v ^ 2) := by
            rw [En, uu_pow_three_re]
            refine Real.exp_le_exp.2 ?_
            have a1 : z.re ^ 2 ≤ Xr ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h1').1]) (abs_le.1 h1').2
            have a2 : v * z.re ^ 2 ≤ v ^ 2 * Xr ^ 2 := by
              have : v ≤ v ^ 2 := by nlinarith
              calc v * z.re ^ 2 ≤ v ^ 2 * z.re ^ 2 := by gcongr
                _ ≤ _ := by gcongr
            nlinarith
          rw [norm_mul]
          calc ‖F1 z‖ * ‖E z‖ ≤ Real.exp (2 * |C| * v ^ 2) * Real.exp (-ε * v ^ 3 + 3 * ε * Xr ^ 2 * v ^ 2) := by
                gcongr; exact f1.trans c1
            _ = Real.exp (v ^ 2 * (A - ε * v)) := by rw [← Real.exp_add]; congr 1; simp only [hA]; ring
            _ ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have : A ≤ ε * v := by
                have := (div_le_iff₀ ε0).1 Y2
                rw [h2'] at hv
                rw [hv]; nlinarith
              have v2 : 0 ≤ v ^ 2 := by positivity
              nlinarith
      · have h1' : |z.re| = Xr := by
          rcases h1 with h | h
          · have : z.re = -Xr := h
            rw [this, abs_neg, abs_of_pos X0]
          · have : z.re = Xr := h
            rw [this, abs_of_pos X0]
        refine bdry z h1'.le h2.1 ?_
        have y0 := nz z h2.1
        have a1 := (n1 z y0).trans (hb z h1' h2.1)
        have p0 : 0 < (1 + z.im) ^ N := by positivity
        have a2 : ‖F1 z‖ ≤ B := le_of_mul_le_mul_right a1 p0
        simp only [hB3]; linarith [abs_nonneg b2, le_abs_self B]
    have := Complex.norm_le_of_forall_mem_frontier_norm_le hU hd fr (z := s) (by
      rw [cl]; exact ⟨abs_le.1 hs, hs2, by linarith⟩)
    rwa [norm_mul, En] at this
  refine ⟨B3, fun s hs hs2 => ?_⟩
  have y0 : 0 ≤ s.im := T1.trans hs2
  have b1 : ‖F1 s‖ ≤ B3 := by
    have c1 : Tendsto (fun ε : ℝ => ‖F1 s‖ * Real.exp (-ε * ((uu s) ^ 3).re)) (𝓝[>] 0) (𝓝 (‖F1 s‖ * Real.exp (-0 * ((uu s) ^ 3).re))) :=
      ((by fun_prop : Continuous fun ε : ℝ => ‖F1 s‖ * Real.exp (-ε * ((uu s) ^ 3).re)).tendsto 0).mono_left nhdsWithin_le_nhds
    have c2 : Tendsto (fun ε : ℝ => B3 * Real.exp (2 * ε * Xr ^ 3)) (𝓝[>] 0) (𝓝 (B3 * Real.exp (2 * 0 * Xr ^ 3))) :=
      ((by fun_prop : Continuous fun ε : ℝ => B3 * Real.exp (2 * ε * Xr ^ 3)).tendsto 0).mono_left nhdsWithin_le_nhds
    have := le_of_tendsto_of_tendsto c1 c2 (eventually_mem_nhdsWithin.mono fun ε hε => main ε hε s hs hs2)
    simpa using this
  have u0 := uu_ne_zero_of_im_nonneg y0
  have e : ‖F s‖ = ‖F1 s‖ * ‖uu s‖ ^ N := by simp only [hF1, norm_div, norm_pow]; field_simp
  have b0 : 0 ≤ B3 := (norm_nonneg _).trans b1
  rw [e]
  have : ‖uu s‖ ≤ 1 + Xr + s.im := (norm_uu_le_one_add_abs_re_add_im y0).trans (by linarith)
  gcongr

theorem nz_of_inv {f : ℂ → ℂ} {a b T C : ℝ} (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0)
    (hb : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T ≤ |s.im| → ‖(f s)⁻¹‖ ≤ C * Real.exp (C * |s.im|)) :
    ∀ s : ℂ, a < s.re → s.re < b → T < |s.im| → f s ≠ 0 := by
  intro s h1 h2 h3 h0
  set M := |C| * Real.exp (|C| * (|s.im| + 1)) + 1 with hM
  have M0 : 0 < M := by positivity
  have c : ∀ᶠ t in 𝓝 s, ‖f t‖ < M⁻¹ := by
    have := (hf s).continuousAt.norm.tendsto
    rw [h0, norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have r1 : ∀ᶠ t in 𝓝 s, a < t.re ∧ t.re < b ∧ T < |t.im| ∧ |t.im| < |s.im| + 1 := by
    have c1 : ContinuousAt (fun t : ℂ => |t.im|) s := (Complex.continuous_im.abs).continuousAt
    exact ((Complex.continuous_re.continuousAt.tendsto.eventually (lt_mem_nhds h1)).and
      ((Complex.continuous_re.continuousAt.tendsto.eventually (gt_mem_nhds h2)).and
      ((c1.tendsto.eventually (lt_mem_nhds h3)).and (c1.tendsto.eventually (gt_mem_nhds (by linarith))))))
  have ne := (isMeromorphicNowhereLocallyZero_iff.1 (isMeromorphicNowhereLocallyZero_of_entire hf hz) s).2
  obtain ⟨t, ⟨c', r'⟩, n'⟩ := (((c.and r1).filter_mono nhdsWithin_le_nhds).and ne).exists
  have b1 := hb t r'.1.le r'.2.1.le r'.2.2.1.le
  have b2 : C * Real.exp (C * |t.im|) < M := by
    have e1 : Real.exp (C * |t.im|) ≤ Real.exp (|C| * (|s.im| + 1)) := Real.exp_le_exp.2 (by
      calc C * |t.im| ≤ |C| * |t.im| := by gcongr; exact le_abs_self C
        _ ≤ _ := by gcongr; exact r'.2.2.2.le)
    calc C * Real.exp (C * |t.im|) ≤ |C| * Real.exp (|C| * (|s.im| + 1)) := by
          gcongr; exact le_abs_self C
      _ < M := by simp only [hM]; linarith
  rw [norm_inv] at b1
  have p0 : 0 < ‖f t‖ := norm_pos_iff.2 n'
  have b3 : M < ‖f t‖⁻¹ := by rw [lt_inv_comm₀ M0 p0]; exact c'
  linarith

end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
section
open MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates BaseChangeAndInduction

theorem mul_exp_sq {u v : ℝ} {K1 K2 y : ℝ} (K10 : 0 ≤ K1) (K20 : 0 ≤ K2) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (hu : u ≤ K1 * Real.exp (K1 * y ^ 2)) (hv : v ≤ K2 * Real.exp (K2 * y ^ 2)) :
    u * v ≤ (K1 * K2 + K1 + K2) * Real.exp ((K1 * K2 + K1 + K2) * y ^ 2) := by
  have y2 := sq_nonneg y
  have e : Real.exp (K1 * y ^ 2) * Real.exp (K2 * y ^ 2) ≤ Real.exp ((K1 * K2 + K1 + K2) * y ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg (mul_nonneg K10 K20) y2]
  calc u * v ≤ (K1 * Real.exp (K1 * y ^ 2)) * (K2 * Real.exp (K2 * y ^ 2)) := by gcongr
    _ = (K1 * K2) * (Real.exp (K1 * y ^ 2) * Real.exp (K2 * y ^ 2)) := by ring
    _ ≤ (K1 * K2 + K1 + K2) * Real.exp ((K1 * K2 + K1 + K2) * y ^ 2) := by
      gcongr
      nlinarith

theorem continuation_polynomial_growth_in_strips {Z Zd aa bb G : ℂ → ℂ} {x α T : ℝ}
    (hG : IsEntireGluing x (fun s => Z s * aa s) (fun s => Zd (1 - s) * bb s) G)
    (Zb : ∀ a b : ℝ, x < a → ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Z s‖ ≤ C)
    (Zdb : ∀ a b : ℝ, x < a → ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Zd s‖ ≤ C)
    (as : Differentiable ℂ aa) (an : ∀ s : ℂ, α < s.re → aa s ≠ 0)
    (inv : ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → T ≤ |s.im| → ‖(aa s)⁻¹‖ ≤ C * Real.exp (C * |s.im|))
    (po : ∀ σ : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, s.re = σ → T ≤ |s.im| → ‖bb s / aa s‖ ≤ C * |s.im| ^ N) :
    DifferentiableOn ℂ (fun s => G s / aa s) {s | α < s.re} ∧
      ∀ a b : ℝ, α < a → ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G s / aa s‖ ≤ C * (1 + |s.im|) ^ N := by
  have d : DifferentiableOn ℂ (fun s => G s / aa s) {s | α < s.re} :=
    hG.1.differentiableOn.div as.differentiableOn fun s hs => an s hs
  refine ⟨d, fun a b aα => ?_⟩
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
  have az : aa ((α + 1 : ℝ) : ℂ) ≠ 0 := an _ (by simp)
  have ne : ∀ s : ℂ, T < |s.im| → aa s ≠ 0 := fun s hs => by
    obtain ⟨C, hC⟩ := inv (s.re - 1) (s.re + 1)
    exact nz_of_inv as az hC s (by linarith) (by linarith) hs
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
  have Kc : IsCompact (Icc a b ×ℂ Icc (-T2) T2) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨b3, hb3⟩ := Kc.exists_bound_of_continuousOn (f := F) (d.continuousOn.mono fun s hs => by
    have : a ≤ s.re := hs.1.1
    show α < s.re
    linarith)
  refine ⟨(|B1| + |B2|) * (1 + Xr) ^ N + |b3|, N, fun s h1 h2 => ?_⟩
  have hr : |s.re| ≤ Xr := (abs_le_max_abs_abs h1 h2).trans (by
    have : max |a| |b| ≤ Xr - 2 := max_le xa xb
    linarith)
  have y0 := abs_nonneg s.im
  have o1 : 1 ≤ (1 + |s.im|) ^ N := one_le_pow₀ (by linarith)
  have o3 : 0 ≤ (1 + Xr) ^ N := by positivity
  have fin : ∀ B' : ℝ, |B'| ≤ |B1| + |B2| → ‖F s‖ ≤ B' * (1 + Xr + |s.im|) ^ N →
      ‖F s‖ ≤ ((|B1| + |B2|) * (1 + Xr) ^ N + |b3|) * (1 + |s.im|) ^ N := fun B' hB h => by
    have a1 : (1 + Xr + |s.im|) ^ N ≤ (1 + Xr) ^ N * (1 + |s.im|) ^ N := by
      rw [← mul_pow]; gcongr; nlinarith
    calc ‖F s‖ ≤ |B'| * (1 + Xr + |s.im|) ^ N := h.trans (by gcongr; exact le_abs_self B')
      _ ≤ (|B1| + |B2|) * ((1 + Xr) ^ N * (1 + |s.im|) ^ N) := by gcongr
      _ = ((|B1| + |B2|) * (1 + Xr) ^ N) * (1 + |s.im|) ^ N := by ring
      _ ≤ _ := by gcongr; linarith [abs_nonneg b3]
  rcases le_or_gt |s.im| T2 with h | h
  · have := hb3 s ⟨⟨h1, h2⟩, abs_le.1 h⟩
    have a1 : ‖F s‖ ≤ |b3| := this.trans (le_abs_self _)
    have a2 : 0 ≤ (|B1| + |B2|) * (1 + Xr) ^ N := by positivity
    have a3 := abs_nonneg b3
    nlinarith
  · rcases le_or_gt 0 s.im with h0 | h0
    · rw [abs_of_nonneg h0] at h
      have := P1 s hr h.le
      rw [← abs_of_nonneg h0] at this
      exact fin B1 (by linarith [abs_nonneg B2]) this
    · rw [abs_of_neg h0] at h
      have := P2 (-s) (by simpa using hr) (by simpa using h.le)
      simp only [neg_neg, Complex.neg_im] at this
      rw [← abs_of_neg h0] at this
      exact fin B2 (by linarith [abs_nonneg B1]) this
end UnitaryWhittaker.ArchimedeanZetaAssembly
end
end
