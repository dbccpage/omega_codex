import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.LocalMellinTransforms
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.Statement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.GammaBounds
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.UnipotentCoordinates
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.LaplaceInversion
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.ArchimedeanWhittakerUnfolding
section
open Complex Filter Topology Set
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation

abbrev U (σ : ℝ) : Set ℂ := {s | σ < s.re}

theorem U_open (σ : ℝ) : IsOpen (U σ) := isOpen_lt continuous_const continuous_re
theorem U_pre (σ : ℝ) : IsPreconnected (U σ) := (convex_halfSpace_re_gt σ).isPreconnected
theorem shift_mem {σ : ℝ} {s : ℂ} (t : ℝ) (h : s ∈ U σ) : s + t * I ∈ U σ := by simpa [U] using h
theorem shift_d {σ : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (U σ)) (t : ℝ) :
    DifferentiableOn ℂ (fun s => f (s + t * I)) (U σ) :=
  hf.comp (differentiableOn_id.add_const _) (fun _ hs => shift_mem t hs)

theorem ev_ne {σ : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (U σ)) (hn : ∃ s ∈ U σ, f s ≠ 0)
    {p : ℂ} (hp : p ∈ U σ) : ∀ᶠ s in 𝓝[≠] p, f s ≠ 0 := by
  have ha := hf.analyticOnNhd (U_open σ)
  rcases (ha p hp).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨s, hs, h0⟩ := hn
    exact absurd (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U_pre σ) hp h hs) h0
  · exact h

theorem eq_half {σ R : ℝ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (U σ)) (hg : DifferentiableOn ℂ g (U σ))
    (h : ∀ s : ℂ, R ≤ s.re → f s = g s) : ∀ s ∈ U σ, f s = g s := by
  have hp : (((max R σ + 1 : ℝ)) : ℂ) ∈ U σ := by
    simp only [U, mem_ofPred_eq, ofReal_re]; linarith [le_max_right R σ]
  have hev : f =ᶠ[𝓝 (((max R σ + 1 : ℝ)) : ℂ)] g := by
    have : {s : ℂ | R < s.re} ∈ 𝓝 (((max R σ + 1 : ℝ)) : ℂ) :=
      (U_open R).mem_nhds (by simp only [mem_ofPred_eq, ofReal_re]; linarith [le_max_left R σ])
    filter_upwards [this] with s hs using h s (le_of_lt hs)
  exact (hf.analyticOnNhd (U_open σ)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (U_open σ)) (U_pre σ) hp hev

theorem eq_const_mul_exp_mul_of_wronskian {σ : ℝ} {a b : ℂ → ℂ} {α : ℂ} (ha : DifferentiableOn ℂ a (U σ)) (hb : DifferentiableOn ℂ b (U σ))
    {p : ℂ} (hp : p ∈ U σ) (hap : a p ≠ 0) (hbp : b p ≠ 0)
    (hw : ∀ s ∈ U σ, deriv a s * b s - a s * deriv b s - α * a s * b s = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, σ < s.re → a s = c * cexp (α * s) * b s := by
  set g : ℂ → ℂ := fun s => a s * cexp (-α * s) with hg
  have hE : Differentiable ℂ (fun s : ℂ => cexp (-α * s)) := by fun_prop
  have gd : DifferentiableOn ℂ g (U σ) := ha.mul hE.differentiableOn
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball p ε ⊆ U σ ∩ {s | b s ≠ 0} := by
    have h1 : ContinuousAt b p := (hb.differentiableAt ((U_open σ).mem_nhds hp)).continuousAt
    have h2 : ∀ᶠ s in 𝓝 p, b s ≠ 0 := h1.eventually_ne hbp
    exact Metric.mem_nhds_iff.1 (inter_mem ((U_open σ).mem_nhds hp) h2)
  have hder : ∀ s ∈ Metric.ball p ε, HasDerivAt (fun s => g s / b s) 0 s := by
    intro s hs
    obtain ⟨hU, hb0⟩ := hball hs
    have h1 : HasDerivAt a (deriv a s) s := (ha.differentiableAt ((U_open σ).mem_nhds hU)).hasDerivAt
    have h2 : HasDerivAt b (deriv b s) s := (hb.differentiableAt ((U_open σ).mem_nhds hU)).hasDerivAt
    have h3 : HasDerivAt (fun s : ℂ => cexp (-α * s)) (cexp (-α * s) * (-α)) s := by
      have : HasDerivAt (fun s : ℂ => -α * s) (-α) s := by simpa using (hasDerivAt_id s).const_mul (-α)
      exact this.cexp
    have h4 := (h1.mul h3).div h2 hb0
    have h5 := hw s hU
    have : (deriv a s * cexp (-α * s) + a s * (cexp (-α * s) * -α)) * b s - a s * cexp (-α * s) * deriv b s = 0 := by
      linear_combination cexp (-α * s) * h5
    exact h4.congr_deriv (by simp only [Pi.mul_apply]; rw [this, zero_div])
  have hconst : ∀ s ∈ Metric.ball p ε, g s / b s = g p / b p := by
    intro s hs
    refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball p ε).isPreconnected
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hder z hz).deriv) hs
      (Metric.mem_ball_self hε)
  set c := g p / b p with hc
  have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero hap (exp_ne_zero _)) hbp
  have hglob : EqOn g (fun s => c * b s) (U σ) := by
    have hev : g =ᶠ[𝓝 p] fun s => c * b s := by
      filter_upwards [Metric.ball_mem_nhds p hε] with s hs
      have := hconst s hs
      have hb0 : b s ≠ 0 := (hball hs).2
      rw [div_eq_iff hb0] at this
      exact this
    exact (gd.analyticOnNhd (U_open σ)).eqOn_of_preconnected_of_eventuallyEq
      ((hb.const_mul c).analyticOnNhd (U_open σ)) (U_pre σ) hp hev
  refine ⟨c, hc0, fun s hs => ?_⟩
  have := hglob hs
  simp only [hg] at this
  have e : cexp (-α * s) * cexp (α * s) = 1 := by rw [← Complex.exp_add]; simp
  calc a s = a s * cexp (-α * s) * cexp (α * s) := by rw [mul_assoc, e, mul_one]
    _ = c * cexp (α * s) * b s := by rw [this]; ring

theorem wronskian_equation_of_vertical_line {σ : ℝ} {a b A B : ℂ → ℂ} (ha : DifferentiableOn ℂ a (U σ)) (hb : DifferentiableOn ℂ b (U σ))
    {p : ℂ} (hp : p ∈ U σ) (hA : DifferentiableAt ℂ A p) (hB : DifferentiableAt ℂ B p) (hAp : A p ≠ 0) (hBp : B p ≠ 0)
    (h : ∀ τ : ℝ, ∀ s ∈ U σ, a (s + τ * I) * A s * (b (p + τ * I) * B p) = a (p + τ * I) * A p * (b (s + τ * I) * B s)) :
    ∀ s ∈ U σ, deriv a s * b s - a s * deriv b s
      - ((A p * deriv B p - deriv A p * B p) / (A p * B p)) * a s * b s = 0 := by
  set α := (A p * deriv B p - deriv A p * B p) / (A p * B p) with hα
  set W : ℂ → ℂ := fun s => deriv a s * b s - a s * deriv b s - α * a s * b s with hW
  have da := ha.deriv (U_open σ)
  have db := hb.deriv (U_open σ)
  have dW : DifferentiableOn ℂ W (U σ) := ((da.mul hb).sub (ha.mul db)).sub ((ha.const_mul α).mul hb)
  have line : ∀ τ : ℝ, W (p + τ * I) = 0 := by
    intro τ
    set w := p + (τ : ℂ) * I with hw
    have hwU : w ∈ U σ := shift_mem τ hp
    have h1 : HasDerivAt a (deriv a w) w := (ha.differentiableAt ((U_open σ).mem_nhds hwU)).hasDerivAt
    have h2 : HasDerivAt b (deriv b w) w := (hb.differentiableAt ((U_open σ).mem_nhds hwU)).hasDerivAt
    have sh : HasDerivAt (fun s : ℂ => s + (τ : ℂ) * I) 1 p := (hasDerivAt_id p).add_const _
    have h1' : HasDerivAt (fun s : ℂ => a (s + τ * I)) (deriv a w) p := by
      have := HasDerivAt.comp p (h₂ := a) h1 sh
      rw [mul_one] at this; exact this
    have h2' : HasDerivAt (fun s : ℂ => b (s + τ * I)) (deriv b w) p := by
      have := HasDerivAt.comp p (h₂ := b) h2 sh
      rw [mul_one] at this; exact this
    have L := (h1'.mul hA.hasDerivAt).mul_const (b w * B p)
    have R := (h2'.mul hB.hasDerivAt).const_mul (a w * A p)
    have ev : (fun s => a (s + τ * I) * A s * (b w * B p)) =ᶠ[𝓝 p] fun s => a w * A p * (b (s + τ * I) * B s) := by
      filter_upwards [(U_open σ).mem_nhds hp] with s hs using h τ s hs
    have key := (L.congr_of_eventuallyEq ev.symm).unique R
    simp only [hW, hα]
    field_simp
    linear_combination key
  have hfr : ∃ᶠ z in 𝓝[≠] p, W z = 0 := by
    have ht : Tendsto (fun τ : ℝ => p + (τ : ℂ) * I) (𝓝[≠] (0 : ℝ)) (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous fun τ : ℝ => p + (τ : ℂ) * I := by fun_prop
        have := this.tendsto 0
        simp only [ofReal_zero, zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, mul_eq_zero, ofReal_eq_zero, I_ne_zero, or_false]
        exact hτ
    exact ht.frequently (Frequently.of_forall line)
  exact fun s hs => (dW.analyticOnNhd (U_open σ)).eqOn_zero_of_preconnected_of_frequently_eq_zero (U_pre σ) hp hfr hs

end RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation
end
end
section
open Complex Filter Topology Set
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation

theorem split {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℂ → ℂ) (v : ι) (τ : ℝ) (s : ℂ) :
    ∏ u, f u (s + ((Function.update (0 : ι → ℝ) v τ u : ℝ) : ℂ) * I) =
      f v (s + τ * I) * ∏ u ∈ Finset.univ.erase v, f u s := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  simp

theorem sep_core {ι : Type} [Fintype ι] (a b : ι → ℂ → ℂ) (σ : ℝ) (T : Set (ι → ℝ)) (hT : Dense T)
    (ha : ∀ v, DifferentiableOn ℂ (a v) (U σ)) (hb : ∀ v, DifferentiableOn ℂ (b v) (U σ))
    (hb0 : ∀ v, ∃ s ∈ U σ, b v s ≠ 0)
    (h : ∀ t ∈ T, ∃ c : ℂ, c ≠ 0 ∧ ∃ R : ℝ, ∀ s : ℂ, R ≤ s.re →
      ∏ v, a v (s + t v * I) = c * ∏ v, b v (s + t v * I)) (v : ι) :
    ∃ c α : ℂ, c ≠ 0 ∧ ∀ s : ℂ, σ < s.re → a v s = c * cexp (α * s) * b v s := by
  classical
  set F : (ι → ℝ) → ℂ → ℂ := fun t s => ∏ u, a u (s + t u * I) with hF
  set G : (ι → ℝ) → ℂ → ℂ := fun t s => ∏ u, b u (s + t u * I) with hG
  have Fd : ∀ t, DifferentiableOn ℂ (F t) (U σ) := fun t =>
    DifferentiableOn.fun_finsetProd fun u _ => shift_d (ha u) (t u)
  have Gd : ∀ t, DifferentiableOn ℂ (G t) (U σ) := fun t =>
    DifferentiableOn.fun_finsetProd fun u _ => shift_d (hb u) (t u)
  have ext : ∀ t ∈ T, ∃ c : ℂ, c ≠ 0 ∧ ∀ s ∈ U σ, F t s = c * G t s := by
    intro t ht
    obtain ⟨c, hc, R, hR⟩ := h t ht
    exact ⟨c, hc, eq_half (Fd t) ((Gd t).const_mul c) hR⟩
  have cont : ∀ (f : ι → ℂ → ℂ), (∀ u, DifferentiableOn ℂ (f u) (U σ)) → ∀ s ∈ U σ,
      Continuous fun t : ι → ℝ => ∏ u, f u (s + t u * I) := by
    intro f hf s hs
    refine continuous_finsetProd _ fun u _ => ?_
    exact (hf u).continuousOn.comp_continuous (by fun_prop) fun t => shift_mem (t u) hs
  have cross : ∀ t, ∀ s ∈ U σ, ∀ s₁ ∈ U σ, F t s * G t s₁ = F t s₁ * G t s := by
    intro t s hs s₁ hs₁
    have e := Continuous.ext_on hT (f := fun t => F t s * G t s₁) (g := fun t => F t s₁ * G t s)
      ((cont a ha s hs).mul (cont b hb s₁ hs₁)) ((cont a ha s₁ hs₁).mul (cont b hb s hs)) (fun t ht => by
        obtain ⟨c, _, hc⟩ := ext t ht
        simp only [hc s hs, hc s₁ hs₁]; ring)
    exact congrFun e t
  have hp₀ : (((σ + 1 : ℝ)) : ℂ) ∈ U σ := by simp [U]
  have hUev : ∀ᶠ s in 𝓝[≠] (((σ + 1 : ℝ)) : ℂ), s ∈ U σ :=
    nhdsWithin_le_nhds ((U_open σ).mem_nhds hp₀)
  have a0 : ∀ u, ∃ s ∈ U σ, a u s ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := hT.nonempty
    obtain ⟨c, hc, hFG⟩ := ext t₀ ht₀
    have e1 : ∀ᶠ s in 𝓝[≠] (((σ + 1 : ℝ)) : ℂ), ∀ u, b u (s + t₀ u * I) ≠ 0 := by
      refine eventually_all.2 fun u => ev_ne (shift_d (hb u) (t₀ u)) ?_ hp₀
      obtain ⟨s, hs, h0⟩ := hb0 u
      refine ⟨s - t₀ u * I, by simpa [U] using hs, ?_⟩
      simpa using h0
    obtain ⟨q, hq, hqU⟩ := (e1.and hUev).exists
    have hne : F t₀ q ≠ 0 := by
      rw [hFG q hqU]
      exact mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun u _ => hq u)
    intro u
    exact ⟨_, shift_mem (t₀ u) hqU, Finset.prod_ne_zero_iff.1 hne u (Finset.mem_univ u)⟩
  have e2 : ∀ᶠ s in 𝓝[≠] (((σ + 1 : ℝ)) : ℂ), ∀ u, a u s ≠ 0 :=
    eventually_all.2 fun u => ev_ne (ha u) (a0 u) hp₀
  have e3 : ∀ᶠ s in 𝓝[≠] (((σ + 1 : ℝ)) : ℂ), ∀ u, b u s ≠ 0 :=
    eventually_all.2 fun u => ev_ne (hb u) (hb0 u) hp₀
  obtain ⟨p, ⟨hpa, hpb⟩, hpU⟩ := ((e2.and e3).and hUev).exists
  set A : ℂ → ℂ := fun s => ∏ u ∈ Finset.univ.erase v, a u s with hA
  set B : ℂ → ℂ := fun s => ∏ u ∈ Finset.univ.erase v, b u s with hB
  have Ad : DifferentiableAt ℂ A p :=
    DifferentiableAt.fun_finsetProd fun u _ => (ha u).differentiableAt ((U_open σ).mem_nhds hpU)
  have Bd : DifferentiableAt ℂ B p :=
    DifferentiableAt.fun_finsetProd fun u _ => (hb u).differentiableAt ((U_open σ).mem_nhds hpU)
  have Ap : A p ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => hpa u
  have Bp : B p ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => hpb u
  have wr := wronskian_equation_of_vertical_line (ha v) (hb v) hpU Ad Bd Ap Bp (fun τ s hs => by
    have := cross (Function.update 0 v τ) s hs p hpU
    simp only [hF, hG, split] at this
    exact this)
  obtain ⟨c, hc, hs⟩ := eq_const_mul_exp_mul_of_wronskian (ha v) (hb v) hpU (hpa v) (hpb v) wr
  exact ⟨c, _, hc, hs⟩

end RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis
open scoped Classical ComplexOrder Matrix.Norms.Operator
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂
open SymplecticTransfer (UniT)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR emb)
def aT {N : ℕ} (h : 1 ≤ N) (t : ℂˣ) : GL (Fin N) ℂ := emb h (sc t)
def HasExponentialStripGrowth (a₀ : ℝ) (D : ℂ → ℂ) : Prop := ∀ a b : ℝ, a₀ < a → ∃ C c : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖D s‖ ≤ C * Real.exp (c * |s.im|)
def PoleAt (x : ℂ) (M : ℂ → ℂ) : Prop := ∀ L : ℝ, -L < x.re → ∃ (p : Polynomial ℂ) (G : ℂ → ℂ),
  DifferentiableOn ℂ G {s | -L < s.re} ∧ HasExponentialStripGrowth (-L) G ∧ G x ≠ 0 ∧ ∀ᶠ s in lR, M s * p.eval s * (s - x) = G s
structure CutoffCoordinates {m : ℕ} (hm : 1 ≤ m) (Ω : Set (GL (Fin m) ℂ)) (Φ : GL (Fin m) ℂ → ℝ) (pp : GL (Fin m) ℂ → GL (Fin m) ℂ) : Prop where
  cont : Continuous Φ
  nn : ∀ h, 0 ≤ Φ h
  one : Φ 1 ≠ 0
  meas : Measurable pp
  inv : ∀ u, UniT u → ∀ t h, Φ (u * aT hm t * h) = Φ h ∧ (Φ h ≠ 0 → pp (u * aT hm t * h) = pp h)
  dec : ∀ h, Φ h ≠ 0 → pp h ∈ Ω ∧ ∃ u, UniT u ∧ h = u * aT hm (GeneralLinearGroup.det h) * pp h
def unipotentSaturation {m : ℕ} (C : Set (GL (Fin m) ℂ)) : Set (GL (Fin m) ℂ) := {g | ∃ u, UniT u ∧ ∃ ρ ∈ C, g = u * ρ}
structure IsUnipotentQuotientMeasure {m : ℕ} (hm : 1 ≤ m) (ν : Measure (GL (Fin m) ℂ)) : Prop where
  sig : SigmaFinite ν
  sec : ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K], IsSec (Measure.map (jA (K := K)) (Measure.pi fun _ => ν))
  fin : ∀ C, IsCompact C → ν (unipotentSaturation C) < ⊤
  pos : ∀ O, IsOpen O → O.Nonempty → 0 < ν (unipotentSaturation O)
  push : ∀ Ω Φ pp, IsCompact Ω → CutoffCoordinates hm Ω Φ pp → ∃ (μ : Measure (GL (Fin m) ℂ)) (c : ℝ), IsProbabilityMeasure μ ∧ μ Ωᶜ = 0 ∧
    0 < c ∧ ∀ G : ℂˣ × GL (Fin m) ℂ → ℂ, Measurable G → ∫ h, (Φ h : ℂ) * G (GeneralLinearGroup.det h, pp h) ∂ν =
      c * ∫ z, (LC z.1 : ℂ) ^ (1 - m : ℂ) * G z ∂(ηC.prod μ)
def eps (m : ℕ) : GL (Fin m) ℂ := toGL (diagonal fun i => (-1 : ℂ) ^ i.val)
def Sep : Prop := ∀ (ι : Type) [Fintype ι] (a b : ι → ℂ → ℂ) (σ : ℝ) (T : Set (ι → ℝ)), Dense T →
  (∀ v, DifferentiableOn ℂ (a v) {s | σ < s.re} ∧ DifferentiableOn ℂ (b v) {s | σ < s.re} ∧ ∃ s : ℂ, σ < s.re ∧ b v s ≠ 0) →
  (∀ t ∈ T, ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ s in lR, ∏ v, a v (s + t v * Complex.I) = c * ∏ v, b v (s + t v * Complex.I)) →
  ∀ v, ∃ c α : ℂ, c ≠ 0 ∧ ∀ s : ℂ, σ < s.re → a v s = c * Complex.exp (α * s) * b v s
def GammaFactorStripGrowthStatement : Prop := ∀ (n : ℕ) (l : Fin n → ℤ) (z : Fin n → ℂ) (D M : ℂ → ℂ) (x e : ℂ), Differentiable ℂ D → (∀ a, HasExponentialStripGrowth a D) → D x ≠ 0 →
  0 < meromorphicOrderAt (fun s => ∏ i, BaseChangeAndInduction.gC (l i) (z i) s) x →
  (∀ᶠ s in lR, M (s - e) * ∏ i, iC (l i) (s + z i) = D s * ∏ i, iC (l i) (1 - s - z i)) → PoleAt (x - e) M
def MellinPoleBound : Prop := ∀ (ω : ℂˣ → ℂ) (x : ℂ) (L : ℝ), Continuous ω → (∀ N : ℕ, ∃ C, ∀ t, ‖ω t‖ ≤ C * (1 + ‖t.val‖) ^ (-(N : ℝ))) →
  PoleAt x (MellinIntegral ηC LC ω) → -x.re ≤ L → ∃ (η : ℂˣ → ℂ) (C : ℝ), Continuous η ∧ (∀ σ : ℝ, Integrable (fun t => ‖η t‖ * LC t ^ σ) ηC) ∧
    ∀ t, ‖∫ r, η r * ω (t * r) ∂ηC - (LC t : ℂ) ^ (-x)‖ ≤ C * LC t ^ L
def ExistsUnipotentQuotientMeasure : Prop := ∀ (m : ℕ) (hm : 1 ≤ m), ∃ ν, IsUnipotentQuotientMeasure hm ν
def LocalWhittakerIntegralProperty : Prop := ∀ (m : ℕ) (hm : 1 ≤ m) ν, IsUnipotentQuotientMeasure hm ν → ∀ (W : LF m) (z : ℂ), Continuous W → W 1 = 1 →
  (∀ u, UniT u → ∀ g, W (u * g) = c1 false u * W g) → ∃ Ω ∈ 𝓝 (1 : GL (Fin m) ℂ), ∀ f : LF m, Continuous f → f 1 = 1 →
    (∀ u, UniT u → ∀ h, f (u * h) = c1 true u * f h) → (∀ h, f h ≠ 0 → ∃ u, UniT u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) →
    let M := MellinIntegral ν (fun h => LC (GeneralLinearGroup.det h)) fun h => f h * W h
    Differentiable ℂ M ∧ M z ≠ 0
def WhittakerLocalization : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n m : ℕ) (hm : 1 ≤ m) (h : m < n)
  (ρ : Cusp K (Fin n)) w W0 v, Base ρ w W0 → ∀ Ω ∈ 𝓝 (1 : GL (Fin m) ℂ), ∃ Φ pp, CutoffCoordinates hm Ω Φ pp ∧
    ∀ F, IsAdmissibleOperatorImage ρ w v F → ∃ F', IsAdmissibleOperatorImage ρ w v F' ∧ ∀ g, F' (emb h.le g) = (Φ g : ℂ) * F (emb h.le (g * (pp g)⁻¹))
def Flip : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (m : ℕ) (π : Cusp K (Fin m)) (W : CP K → LF m),
  SmoothWhittakerFactorisation true π (pr W) → SmoothWhittakerFactorisation false π (pr fun v g => W v (eps m * g * eps m))
def CuspidalTorusAveraging : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) (h : 1 ≤ n) (π : Cusp K (Fin n)) v (η : ℂˣ → ℂ),
  Continuous η → (∀ σ : ℝ, Integrable (fun t => ‖η t‖ * LC t ^ σ) ηC) → AdmOp π v fun F g => ∫ r, η r * F (g * aT h r) ∂ηC
def CuspidalMeasureAveraging : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) (π : Cusp K (Fin n)) v
  (μ : Measure (GL (Fin n) ℂ)) C, IsProbabilityMeasure μ → IsCompact C → μ Cᶜ = 0 → AdmOp π v fun F g => ∫ p, F (g * p) ∂μ
def Dec : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) (h : 1 < n) (π : Cusp K (Fin n)) w W0 v F,
  Base π w W0 → IsAdmissibleOperatorImage π w v F → ∀ C, IsCompact C → ∀ N : ℕ, ∃ B, ∀ t, ∀ p ∈ C, ‖F (aT h.le t * p)‖ ≤ B * (1 + ‖t.val‖) ^ (-(N : ℝ))
def Closed : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) (h : 1 < n) (π : Cusp K (Fin n)) w W0 v F
  (y : ℂ), π.Unitary → Base π w W0 → IsAdmissibleOperatorImage π w v F → (∀ Ω ∈ 𝓝 (1 : GL (Fin n) ℂ), ∃ (μ : Measure (GL (Fin n) ℂ)) (C : Set _),
    IsProbabilityMeasure μ ∧ IsCompact C ∧ C ⊆ Ω ∧ μ Cᶜ = 0 ∧ Hol y (MellinIntegral ηC LC fun t => ∫ p, F (aT h.le t * p) ∂μ)) →
  Hol y (MellinIntegral ηC LC (om h.le F))
def ComplexPlaceLocalFunctionalEquation : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (h : 1 < n) (π : Cusp k (Fin n)) e u l z w W0 v
  (x : ℂ), π.Unitary → Ind π e u l z → Base π w W0 → ∃ F, IsAdmissibleOperatorImage π w v F ∧ ∃ D, Differentiable ℂ D ∧ (∀ a, HasExponentialStripGrowth a D) ∧ D x ≠ 0 ∧
    ∀ᶠ s in lR, MellinIntegral ηC LC (om h.le F) (s - ((n : ℂ) - 1) / 2) * ∏ i, iC (l v i) (s + z v i) = D s * ∏ i, iC (l v i) (1 - s - z v i)
def PoleG2 : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n m : ℕ) (ρ : Cusp k (Fin n)) (π : Cusp k (Fin m))
  e u l z e' u' l' z' (w : CP k) (x y : ℂ) P Pd ε f, 1 < m → m < n → ρ.Unitary → π.Unitary → Ind ρ e u l z → Ind π e' u' l' z' →
  0 < meromorphicOrderAt (fun s => ∏ i, BaseChangeAndInduction.gC (l w i) (z w i) s) x →
  0 < meromorphicOrderAt (fun s => ∏ j, BaseChangeAndInduction.gC (l' w j) (z' w j) s) y →
  AreFiniteLocalFactors ρ π P Pd ε → Differentiable ℂ f → HasEulerProductFarRight P 1 f → f (x + y) = 0
def T1 : Prop := Sep → Dec → ArchimedeanWhittakerTheory.HeckeInfinityTypesDense → ArchimedeanWhittakerTheory.HeckeCharacterCuspInduced → ComplexPlaceLocalFunctionalEquation
def T2 : Prop := Sep ∧ GammaFactorStripGrowthStatement
def T3 : Prop := MellinPoleBound
def T4 : Prop := ExistsUnipotentQuotientMeasure ∧ LocalWhittakerIntegralProperty
def AlternatingSignMatrixProperties : Prop := ∀ m : ℕ, eps m * eps m = 1 ∧ (∀ (h : 1 ≤ m) t, eps m * aT h t = aT h t * eps m) ∧
  ∀ u, UniT u → UniT (eps m * u * eps m) ∧ c1 true (eps m * u * eps m) = c1 false u
def T5 : Prop := WhittakerLocalization
def T6 : Prop := CuspidalTorusAveraging ∧ CuspidalMeasureAveraging ∧ Dec ∧ AlternatingSignMatrixProperties ∧ Flip
def T7 : Prop := CuspidalMeasureAveraging → Dec → ArchimedeanWhittakerTheory.HeckeCharacterCuspInduced → Closed
def Asm : Prop := ComplexPlaceLocalFunctionalEquation → GammaFactorStripGrowthStatement → MellinPoleBound → ExistsUnipotentQuotientMeasure → LocalWhittakerIntegralProperty → WhittakerLocalization → AlternatingSignMatrixProperties → Flip → CuspidalTorusAveraging → CuspidalMeasureAveraging → Dec → Closed → PoleG2
end RankinSelbergTheory.PoleAnalysis
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis
open scoped Classical ComplexConjugate ComplexOrder ENNReal NNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct ArchimedeanUnfolding₂
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (UniT supA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR emb)
open Function (update)
def Sk (k : ℤ) : Set ℂˣ := {t | (k : ℝ) ≤ Real.log (LC t) ∧ Real.log (LC t) ≤ k + 1}
theorem complexModulus_mul (a b : ℂˣ) : LC (a * b) = LC a * LC b := by simp [LC, mul_pow]
theorem continuous_log_complexNormSq : Continuous fun t => Real.log (LC t) := continuous_LC.log fun t => (zero_lt_LC t).ne'
theorem Sk_cpt (k) : IsCompact (Sk k) := by
  have : IsCompact {z : ℂ | Real.exp k ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ Real.exp (k + 1)} :=
    Metric.isCompact_of_isClosed_isBounded ((isClosed_le (f := fun _ => Real.exp k) (g := fun z : ℂ => ‖z‖ ^ 2) (by fun_prop)
      (by fun_prop)).inter (isClosed_le (g := fun _ => Real.exp (k + 1)) (f := fun z : ℂ => ‖z‖ ^ 2) (by fun_prop) (by fun_prop)))
      ((Metric.isBounded_closedBall (x := 0) (r := Real.exp (k + 1) + 1)).subset fun z hz =>
        mem_closedBall_zero_iff.2 (by nlinarith [hz.2, sq_nonneg (‖z‖ - 1)]))
  convert Units.isEmbedding_val₀.isInducing.isCompact_preimage' this fun z hz =>
    ⟨Units.mk0 z fun e => by have := hz.1; simp [e] at this; linarith [Real.exp_pos (k : ℝ)], rfl⟩ using 1
  ext t
  exact and_congr (Real.le_log_iff_exp_le (zero_lt_LC t)) (Real.log_le_iff_le_exp (zero_lt_LC t))
theorem Sk_meas (k) : ηC (Sk k) = ηC (Sk 0) := by
  let r : ℂˣ := Units.mk0 (Real.exp (-(k / 2)) : ℝ) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  have e : Real.log (LC r) = -k := by
    simp only [LC, r, Units.val_mk0, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.log_pow, Real.log_exp]; push_cast; ring
  rw [← measure_preimage_mul ηC r (Sk 0)]
  congr 1; ext t
  simp only [Sk, mem_preimage, mem_ofPred_eq, complexModulus_mul, Real.log_mul (zero_lt_LC _).ne' (zero_lt_LC _).ne', e]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> push_cast at * <;> linarith
theorem int_exp {a : ℝ} (ha : 0 < a) : Integrable (fun t => Real.exp (-(a * |Real.log (LC t)|))) ηC := by
  have c : Continuous fun t => Real.exp (-(a * |Real.log (LC t)|)) := by have := continuous_log_complexNormSq; fun_prop
  rw [← integrableOn_univ, show (univ : Set ℂˣ) = ⋃ k, Sk k from (iUnion_eq_univ_iff.2 fun t =>
    Exists.intro ⌊Real.log (LC t)⌋ (And.intro (Int.floor_le _) (Int.lt_floor_add_one _).le)).symm]
  refine integrableOn_iUnion_of_summable_integral_norm (fun k => c.continuousOn.integrableOn_compact (Sk_cpt k)) ?_
  have g : Summable fun n : ℕ => Real.exp (n * -a) := Real.summable_exp_nat_mul_iff.2 (by linarith)
  have s : Summable fun k : ℤ => Real.exp (|(k : ℝ)| * -a) := Summable.of_nat_of_neg (by simpa using g) (by simpa using g)
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
    ((s.mul_left (Real.exp a)).mul_right (ηC.real (Sk 0)))
  rw [Measure.real, ← Sk_meas k, ← Measure.real]
  refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const (μ := ηC) (Sk_cpt k).measure_lt_top
    (C := Real.exp a * Real.exp (|(k : ℝ)| * -a)) fun t ht => ?_)
  rw [norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  have : |(k : ℝ)| ≤ |Real.log (LC t)| + 1 := by
    have := ht.1; have := ht.2
    rw [abs_le]; constructor <;> linarith [le_abs_self (Real.log (LC t)), neg_abs_le (Real.log (LC t))]
  exact Real.exp_le_exp.2 (by nlinarith)
theorem integrable_decay_mul_complexModulus_rpow {σ : ℝ} {N : ℕ} (h : 0 < σ) (hN : 4 * σ ≤ N) :
    Integrable (fun t : ℂˣ => (1 + ‖t.val‖) ^ (-(N : ℝ)) * LC t ^ σ) ηC := by
  have p : ∀ t : ℂˣ, 0 < 1 + ‖t.val‖ := fun t => by positivity
  refine (int_exp h).mono' (Continuous.aestronglyMeasurable (((by fun_prop : Continuous fun t : ℂˣ => 1 + ‖t.val‖).rpow_const
    fun t => .inl (p t).ne').mul (continuous_LC.rpow_const fun t => .inl (zero_lt_LC t).ne'))) (.of_forall fun t => ?_)
  have q := norm_pos_iff.2 t.ne_zero
  rw [Real.norm_of_nonneg (mul_pos (Real.rpow_pos_of_pos (p t) _) (Real.rpow_pos_of_pos (zero_lt_LC t) _)).le,
    Real.rpow_def_of_pos (p t), Real.rpow_def_of_pos (zero_lt_LC t), ← Real.exp_add]
  have a : 0 ≤ Real.log (1 + ‖t.val‖) := Real.log_nonneg (by linarith)
  have b : Real.log (LC t) ≤ 2 * Real.log (1 + ‖t.val‖) := by
    rw [LC, Real.log_pow]; push_cast; linarith [Real.log_le_log q (show _ ≤ 1 + ‖t.val‖ by linarith)]
  refine Real.exp_le_exp.2 ?_
  rcases abs_cases (Real.log (LC t)) with c | c <;> rw [c.1] <;> nlinarith
def HasRapidDecay (ω : ℂˣ → ℂ) : Prop := ∀ N : ℕ, ∃ C, ∀ t, ‖ω t‖ ≤ C * (1 + ‖t.val‖) ^ (-(N : ℝ))
theorem HasRapidDecay.mi {ω} (h : HasRapidDecay ω) (m : Measurable ω) {s : ℂ} (hs : 0 < s.re) : MellinIntegrable ηC LC ω s := by
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * s.re)
  obtain ⟨C, b⟩ := h N
  refine ((integrable_decay_mul_complexModulus_rpow hs hN).const_mul C).mono' (m.mul (continuous_ofReal_cpow_of_pos continuous_LC zero_lt_LC s).measurable).aestronglyMeasurable
    (.of_forall fun t => ?_)
  rw [norm_mul, norm_ofReal_cpow_eq_rpow_re_of_pos zero_lt_LC, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b t) (Real.rpow_pos_of_pos (zero_lt_LC t) _).le
theorem hol_rem {A V : ℂˣ → ℂ} {x y : ℂ} {C L : ℝ} (mA : Measurable A) (mV : Measurable V) (d : HasRapidDecay V)
    (b : ∀ t, ‖A t - (LC t : ℂ) ^ (-x)‖ ≤ C * LC t ^ L) (hL : 1 - (y + x).re ≤ L)
    (H : Hol (y + x) (MellinIntegral ηC LC fun t => A t * V t)) : Hol y (MellinIntegral ηC LC V) := by
  have mE : Measurable fun t => (A t - (LC t : ℂ) ^ (-x)) * V t := (mA.sub (continuous_ofReal_cpow_of_pos continuous_LC zero_lt_LC _).measurable).mul mV
  have iE : ∀ s : ℂ, (y + x).re - 1 < s.re → MellinIntegrable ηC LC (fun t => (A t - (LC t : ℂ) ^ (-x)) * V t) s := fun s hs => by
    refine ((d.mi mV (s := s + L) (by simp only [Complex.add_re, Complex.ofReal_re] at *; linarith)).norm.const_mul C).mono'
      (mE.mul (continuous_ofReal_cpow_of_pos continuous_LC zero_lt_LC s).measurable).aestronglyMeasurable (.of_forall fun t => ?_)
    simp only [norm_mul, norm_ofReal_cpow_eq_rpow_re_of_pos zero_lt_LC, Complex.add_re, Complex.ofReal_re, Real.rpow_add (zero_lt_LC t)]
    calc _ ≤ C * LC t ^ L * ‖V t‖ * LC t ^ s.re := by gcongr; exacts [(Real.rpow_pos_of_pos (zero_lt_LC t) _).le, b t]
      _ = _ := by ring
  have E := differentiableOn_mellin_halfPlane continuous_LC zero_lt_LC mE (a := (y + x).re - 1) fun σ hσ => iE σ hσ
  refine ((H.add ((hol_const (-1)).mul (hol_of E))).shift x).congr (ev_lR.2 ⟨max 0 y.re, fun s hs => ?_⟩)
  have i1 := iE (s + x) (by simp only [Complex.add_re]; linarith [le_max_right 0 y.re])
  have i2 := d.mi mV (s := s) ((le_max_left _ _).trans_lt hs)
  have e : ∀ t, A t * V t * (LC t : ℂ) ^ (s + x) =
      (A t - (LC t : ℂ) ^ (-x)) * V t * (LC t : ℂ) ^ (s + x) + V t * (LC t : ℂ) ^ s := fun t => by
    have n0 : (LC t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zero_lt_LC t).ne'
    have : (LC t : ℂ) ^ s = (LC t : ℂ) ^ (-x) * (LC t : ℂ) ^ (s + x) := by rw [← Complex.cpow_add _ _ n0]; congr 1; ring
    rw [this]; ring
  simp only [MellinIntegral, e]
  rw [integral_add i1 i2]; ring
theorem not_hol {x : ℂ} {M : ℂ → ℂ} (p : PoleAt x M) : ¬ Hol x M := by
  rintro ⟨a, b, da, db, b0, e⟩
  obtain ⟨P, G, dG, -, G0, f⟩ := p (1 - x.re) (by linarith)
  rw [neg_sub] at dG
  have U : IsOpen {s : ℂ | x.re - 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨y, hy⟩ := ev_lR.1 (e.and f)
  have k := ((dG.mul db).analyticOnNhd U).eqOn_of_preconnected_of_eventuallyEq
    (((da.mul P.differentiable.differentiableOn).mul (differentiableOn_id.sub_const x)).analyticOnNhd U)
    (convex_halfSpace_re_gt _).isPreconnected
    (z₀ := (max y x.re + 1 : ℝ)) (by simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith [le_max_right y x.re]) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show y < Complex.re ((max y x.re + 1 : ℝ) : ℂ) by simp only [Complex.ofReal_re]; linarith [le_max_left y x.re])] with s hs
      simp only [Pi.mul_apply, ← (hy s hs).2, ← (hy s hs).1, id]; ring)
  have := k (show x ∈ _ from sub_one_lt x.re)
  simp [G0, b0] at this
end RankinSelbergTheory.PoleAnalysis
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters
open scoped Classical ComplexOrder Matrix.Norms.Operator
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂ A1
open SymplecticTransfer (UniT)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR emb)
open Function (update)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
  {ν : Measure Y} [SFinite ν] {η : Y → ℂ} {γ : Y → GL (Fin n) ℂ}
def DD (v : CP K) (x : GL (Fin n) ℂ) : ℝ := max 1 (‖rI (jC v x : G K n).1⁻¹‖ * ‖rI (jC v x : G K n).1‖)
theorem continuous_placeHeight (v : CP K) : Continuous (DD (n := n) v) := by
  have r : Continuous (rI (K := K) (n := n)) := isEmbedding_rI.continuous
  have c : Continuous fun x : GL (Fin n) ℂ => (jC v x : G K n).1 := continuous_fst.comp continuous_jC
  exact continuous_const.max ((r.comp c.inv).norm.mul (r.comp c).norm)
def av (ν : Measure Y) (η : Y → ℂ) (γ : Y → GL (Fin n) ℂ) (F : LF n) (g : GL (Fin n) ℂ) : ℂ := ∫ y, η y * F (g * γ y) ∂ν
theorem lift_opAt_weightedAverage (v : CP K) (φ : G K n → ℂ) :
    lift (opAt v (av ν η γ)) φ = fun g => ∫ y, η y * φ (g * jC v (γ y)) ∂ν := by
  funext g
  simp only [lift, opAt, av]
  congr 1; funext y; congr 2
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [jC]
  · funext u
    by_cases e : u = v
    · subst e; simp [jC]
    · simp [jC, e]
  · simp [jC]
theorem family_weightedAverage (v : CP K) (hη : Continuous η) (hγ : Continuous γ) (hb : ∀ k : ℕ, Integrable (fun y => ‖η y‖ * DD (K := K) v (γ y) ^ k) ν)
    {φ : G K n → ℂ} (h : IsSmoothBoundedCuspidal φ) : RankinSelbergTheory.A1.Fam ν fun y => fun g : G K n => η y * φ (g * jC v (γ y)) := by
  obtain ⟨U, hU, hf⟩ := h.lev
  have jc : Continuous fun y => (jC v (γ y) : G K n) := continuous_jC.comp hγ
  refine ⟨?_, fun y => isBoundedCuspidal_rightTranslate h.toCu _ _, fun y => smoothFunction_const_mul (smoothFunction_rightTranslate h.sm _) _, ⟨U, hU, fun y => fix_archimedean_rightTranslate hf _ (jC v (γ y) : G K n).1⟩, fun k => ?_⟩
  · exact (hη.comp continuous_fst).mul (h.cont.comp (continuous_snd.mul (jc.comp continuous_fst)))
  · obtain ⟨B, hB⟩ := h.bd k
    refine ⟨_, (hb k).const_mul B, fun y => ?_⟩
    have := sem_const_mul (smoothFunction_rightTranslate h.sm (jC v (γ y))) (sem_rt_mul_pow h.sm hB (jC v (γ y) : G K n) (D := DD (K := K) v (γ y)) (le_max_left _ _) (le_max_right _ _)) (η y)
    have e : B * (‖η y‖ * DD (K := K) v (γ y) ^ k) = ‖η y‖ * (B * DD (K := K) v (γ y) ^ k) := by ring
    rw [e]; exact this
theorem goodOp_weightedAverage (v : CP K) (hη : Continuous η) (hγ : Continuous γ) (hb : ∀ k : ℕ, Integrable (fun y => ‖η y‖ * DD (K := K) v (γ y) ^ k) ν) :
    GoodOp (opAt (K := K) v (av ν η γ)) where
  hom c F := by
    funext g
    simp only [opAt, av, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]; congr 1; funext y; ring
  sc φ h := by rw [lift_opAt_weightedAverage]; exact (family_weightedAverage v hη hγ hb h).sc
  mem π hu φ hφ h := by rw [lift_opAt_weightedAverage]; exact (family_weightedAverage v hη hγ hb h).mem π fun k => rightTranslate_mem_cusp π hφ _ _
  wk χ k φ hχ h := by
    rw [lift_opAt_weightedAverage, lift_opAt_weightedAverage]; funext g
    have e := (family_weightedAverage v hη hγ hb h).wk hχ k g
    simp only [partialWhittakerCoefficient_mul_rightTranslate] at e
    exact e
end RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters
open scoped Classical ComplexOrder Matrix.Norms.Operator
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂
open SymplecticTransfer (UniT supA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR emb)
section gen
variable {A : Type} [CommRing A] {m : ℕ}
def dg (A : Type) [CommRing A] (m : ℕ) (i : Fin m) : A := (-1) ^ i.val
theorem dg_mul_self_eq_one (i : Fin m) : dg A m i * dg A m i = 1 := by simp [dg, ← mul_pow]
def eG (A : Type) [CommRing A] (m : ℕ) : GL (Fin m) A :=
  ⟨diagonal (dg A m), diagonal (dg A m), by simp [dg_mul_self_eq_one, diagonal_mul_diagonal, ← diagonal_one], by simp [dg_mul_self_eq_one, diagonal_mul_diagonal, ← diagonal_one]⟩
theorem alternatingSignMatrix_val : (eG A m).val = diagonal (dg A m) := rfl
theorem eG_mul_self_eq_one : eG A m * eG A m = 1 := Units.ext (by
  rw [Units.val_mul, alternatingSignMatrix_val, diagonal_mul_diagonal, Units.val_one, ← diagonal_one]
  congr 1; funext i; exact dg_mul_self_eq_one i)
theorem alternatingSignMatrix_inv : (eG A m)⁻¹ = eG A m := inv_eq_of_mul_eq_one_left eG_mul_self_eq_one
theorem conj_apply (u : GL (Fin m) A) (i j) : (eG A m * u * eG A m).val i j = dg A m i * u.val i j * dg A m j := by
  rw [Units.val_mul, Units.val_mul, alternatingSignMatrix_val, mul_diagonal, diagonal_mul]
theorem conj_uni {u : GL (Fin m) A} (h : UniT u) : UniT (eG A m * u * eG A m) := fun i j l => by
  rw [conj_apply, h i j l]
  by_cases e : i = j
  · subst e; simp [dg_mul_self_eq_one]
  · simp [one_apply, e]
theorem dg_mul_dg_of_covBy {i j : Fin m} (h : i ⋖ j) : dg A m i * dg A m j = -1 := by
  have e : i.val + 1 = j.val := by
    have := Fin.covBy_iff.1 h
    exact Nat.covBy_iff_add_one_eq.1 this
  simp [dg, ← e, pow_succ, ← mul_pow]
theorem superdiagonalSum_conj_alternatingSign (u : GL (Fin m) A) : supA (eG A m * u * eG A m).val = - supA u.val := by
  simp only [supA, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [conj_apply]; linear_combination u.val i j * dg_mul_dg_of_covBy (A := A) h
  · simp
end gen
theorem eps_eq (m : ℕ) : eps m = eG ℂ m := RootExchange₂.toGL_eq' rfl
theorem aT_val {N : ℕ} (h : 1 ≤ N) (t : ℂˣ) (i j : Fin N) (e : i ≠ j) : (aT h t).val i j = 0 := by
  rw [aT, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  split_ifs with c
  · have := c.1; have := c.2
    exact absurd (Fin.ext (by omega)) e
  · simp [one_apply, e]
theorem epsP : AlternatingSignMatrixProperties := fun m => by
  rw [eps_eq]
  refine ⟨eG_mul_self_eq_one, fun h t => Units.ext (Matrix.ext fun i j => ?_), fun u hu => ⟨conj_uni hu, ?_⟩⟩
  · rw [Units.val_mul, Units.val_mul, alternatingSignMatrix_val, diagonal_mul, mul_diagonal]
    by_cases e : i = j
    · subst e; ring
    · simp [aT_val h t i j e]
  · simp only [c1, if_true, superdiagonalSum_conj_alternatingSign, Bool.false_eq_true, if_false]
    congr 1
    simp
end RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters
open scoped Classical ComplexOrder Matrix.Norms.Operator
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂
open SymplecticTransfer (UniT)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR emb)
open Function (update)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
theorem one_nrm {A : Type} [RCLike A] : ‖(1 : Matrix (Fin n) (Fin n) A)‖ ≤ 1 := by
  rw [← diagonal_one, linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
theorem norm_rI_jC_le (v : CP K) (x : GL (Fin n) ℂ) : ‖rI (jC v x : G K n).1‖ ≤ 1 + ‖x.val‖ := by
  have h0 := norm_nonneg x.val
  refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_)
  · have : (rI (jC v x : G K n).1).1 w = 1 := by simp [rI, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, jC]
    rw [this]; exact one_nrm.trans (by linarith)
  · by_cases e : w = v
    · subst e
      have : (rI (jC w x : G K n).1).2 w = x.val := by simp [rI, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, jC]
      rw [this]; linarith
    · have : (rI (jC v x : G K n).1).2 w = 1 := by simp [rI, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, jC, e]
      rw [this]; exact one_nrm.trans (by linarith)
theorem placeHeight_le (v : CP K) (x : GL (Fin n) ℂ) : DD (K := K) v x ≤ (1 + ‖x⁻¹.val‖) * (1 + ‖x.val‖) := by
  have h0 := norm_nonneg x.val
  have h1 := norm_nonneg x⁻¹.val
  have a := norm_rI_jC_le (K := K) v x
  have b := norm_rI_jC_le (K := K) v x⁻¹
  have e : (jC v x⁻¹ : G K n).1 = (jC v x : G K n).1⁻¹ := by rw [map_inv]; rfl
  rw [e] at b
  refine max_le ?_ (mul_le_mul b a (norm_nonneg _) (by positivity))
  nlinarith
theorem aT_inv {N : ℕ} (h : 1 ≤ N) (t : ℂˣ) : (aT h t)⁻¹ = aT h t⁻¹ := by
  rw [aT, aT, ← map_inv]; congr 1
theorem aT_cont {N : ℕ} (h : 1 ≤ N) : Continuous (aT h) := by
  have c : Continuous fun g : Matrix (Fin 1) (Fin 1) ℂ => LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix N g := by unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix; fun_prop
  exact gl_emb.continuous_iff.2 (c.comp (Units.continuous_val.comp sc_cont))
theorem aT_nrm {N : ℕ} (h : 1 ≤ N) (t : ℂˣ) : ‖(aT h t).val‖ ≤ 1 + ‖t.val‖ := by
  have h0 := norm_nonneg t.val
  have e : (aT h t).val = diagonal fun i => (aT h t).val i i := Matrix.ext fun i j => by
    by_cases c : i = j
    · subst c; simp
    · simp [aT_val h t i j c, c]
  rw [e, linfty_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [aT, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  split_ifs with c
  · simp [sc]
  · simp
theorem DD_aT_formula (v : CP K) (h : 1 ≤ n) (t : ℂˣ) : DD (K := K) v (aT h t) ≤ 8 * (LC t + LC t⁻¹) := by
  have a0 : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  have ai : ‖(t⁻¹).val‖ = ‖t.val‖⁻¹ := by simp
  have x1 := aT_nrm h t
  have x2 := aT_nrm h t⁻¹
  rw [← aT_inv] at x2
  have l1 : LC t = ‖t.val‖ ^ 2 := rfl
  have l2 : LC t⁻¹ = (‖t.val‖⁻¹) ^ 2 := by rw [LC, ai]
  refine (placeHeight_le v _).trans ?_
  rw [ai] at x2
  set a := ‖t.val‖
  have hi : a * a⁻¹ = 1 := mul_inv_cancel₀ a0.ne'
  have i0 : 0 < a⁻¹ := inv_pos.2 a0
  have s1 : (1 + ‖(aT h t)⁻¹.val‖) * (1 + ‖(aT h t).val‖) ≤ (2 + a⁻¹) * (2 + a) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  refine s1.trans ?_
  rw [l1, l2]
  have e2 : (2 + a⁻¹) * (2 + a) = 5 + 2 * a + 2 * a⁻¹ := by linear_combination hi
  rw [e2]
  nlinarith [sq_nonneg (a - 1), sq_nonneg (a⁻¹ - 1), sq_nonneg (a - a⁻¹)]
theorem cuspidalMeasureAveraging₂ : CuspidalMeasureAveraging := fun K _ _ _ n π v μ C hμ hC hz => by
  have e : (fun (F : LF n) g => ∫ p, F (g * p) ∂μ) = av μ (fun _ => 1) id := by
    funext F g; simp [av]
  rw [e]
  refine adm_good (goodOp_weightedAverage v continuous_const continuous_id fun k => ?_)
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn (continuous_placeHeight (K := K) (n := n) v).continuousOn
  have c : Continuous fun y : GL (Fin n) ℂ => ‖(1 : ℂ)‖ * DD (K := K) v (id y) ^ k := continuous_const.mul ((continuous_placeHeight v).pow k)
  refine Integrable.of_bound c.aestronglyMeasurable (|D| ^ k) ?_
  have : ∀ᵐ y ∂μ, y ∈ C := by rw [ae_iff]; exact hz
  filter_upwards [this] with y hy
  have d1 : 1 ≤ DD (K := K) v y := le_max_left _ _
  have d2 := hD y hy
  rw [Real.norm_of_nonneg (by linarith)] at d2
  simp only [norm_one, one_mul, id, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by linarith) (d2.trans (le_abs_self _)) k
theorem cuspidalTorusAveraging₂ : CuspidalTorusAveraging := fun K _ _ _ n h π v η hη hi => by
  have e : (fun (F : LF n) g => ∫ r, η r * F (g * aT h r) ∂ηC) = av ηC η (aT h) := rfl
  rw [e]
  refine adm_good (goodOp_weightedAverage v hη (aT_cont h) fun k => ?_)
  have c : Continuous fun y : ℂˣ => ‖η y‖ * DD (K := K) v (aT h y) ^ k := hη.norm.mul (((continuous_placeHeight v).comp (aT_cont h)).pow k)
  refine ((((hi k).add (hi (-k))).const_mul (16 ^ k))).mono' c.aestronglyMeasurable (.of_forall fun t => ?_)
  have l0 := zero_lt_LC t
  have l1 : LC t⁻¹ = (LC t)⁻¹ := by simp [LC]
  have d1 : 1 ≤ DD (K := K) v (aT h t) := le_max_left _ _
  rw [norm_mul, norm_norm, norm_pow, Real.norm_of_nonneg (by linarith)]
  have b := DD_aT_formula (K := K) v h t
  rw [l1] at b
  have i0 : 0 < (LC t)⁻¹ := inv_pos.2 l0
  have m : DD (K := K) v (aT h t) ≤ 16 * max (LC t) (LC t)⁻¹ := by
    have := le_max_left (LC t) (LC t)⁻¹
    have := le_max_right (LC t) (LC t)⁻¹
    linarith
  have p : DD (K := K) v (aT h t) ^ k ≤ 16 ^ k * (LC t ^ (k : ℝ) + LC t ^ (-(k : ℝ))) := by
    refine (pow_le_pow_left₀ (by linarith) m k).trans ?_
    rw [mul_pow, Real.rpow_natCast, Real.rpow_neg l0.le, Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total (LC t) (LC t)⁻¹ with q | q
    · rw [max_eq_right q, inv_pow]; have : 0 ≤ LC t ^ k := by positivity
      linarith
    · rw [max_eq_left q]; have : 0 ≤ (LC t ^ k)⁻¹ := by positivity
      linarith
  have := mul_le_mul_of_nonneg_left p (norm_nonneg (η t))
  simp only [Pi.add_apply, Int.cast_neg, Int.cast_natCast] at *
  linarith [this]
end RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleEstimates
open scoped Classical ComplexOrder Matrix.Norms.Operator
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂ A1
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open Function (update)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} {φ : G K n → ℂ}
theorem sc_sub (v : CP K) (h : IsSmoothBoundedCuspidal φ) (p : GL (Fin n) ℂ) : IsSmoothBoundedCuspidal fun g => φ (g * jC v p) - φ g := by
  have a := ConjugateAdditiveCharacters.family_weightedAverage (Y := Bool) (ν := Measure.count) v (η := fun b => if b then 1 else -1) (γ := fun b => if b then p else 1)
    continuous_of_discreteTopology continuous_of_discreteTopology (fun k => Integrable.of_finite) h
  convert a.sc using 2 with g
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real, sub_eq_add_neg]
theorem sem_sub₂ {a b : G K n → ℂ} (ha : Sm a) (hb : Sm b) {k A B} (h : RightDerivativesBounded₂ k A a) (h' : RightDerivativesBounded₂ k B b) :
    RightDerivativesBounded₂ k (A + B) fun g => a g - b g := fun i hi g => by
  have f1 : ContDiffAt ℝ (i : ℕ) (lc a g) 1 := (at_of isOpen_range_rI (ha g) one_mem_range_matrixRealisation).of_le (le_inf i)
  have f2 : ContDiffAt ℝ (i : ℕ) (lc b g) 1 := (at_of isOpen_range_rI (hb g) one_mem_range_matrixRealisation).of_le (le_inf i)
  rw [show lc (fun g => a g - b g) g = lc a g - lc b g from rfl, iteratedFDeriv_sub_apply f1 f2]
  exact (norm_sub_le _ _).trans (add_le_add (h i hi g) (h' i hi g))
theorem hbC (v : CP K) {m : Measure (GL (Fin n) ℂ)} [IsFiniteMeasure m] {C} (hC : IsCompact C) (hz : m Cᶜ = 0) (k : ℕ) :
    Integrable (fun y => ‖(1 : ℂ)‖ * ConjugateAdditiveCharacters.DD (K := K) v (id y) ^ k) m := by
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn (ConjugateAdditiveCharacters.continuous_placeHeight (K := K) (n := n) v).continuousOn
  have c : Continuous fun y : GL (Fin n) ℂ => ‖(1 : ℂ)‖ * ConjugateAdditiveCharacters.DD (K := K) v (id y) ^ k := continuous_const.mul ((ConjugateAdditiveCharacters.continuous_placeHeight v).pow k)
  refine Integrable.of_bound c.aestronglyMeasurable (|D| ^ k) ?_
  have : ∀ᵐ y ∂m, y ∈ C := by rw [ae_iff]; exact hz
  filter_upwards [this] with y hy
  have d1 : 1 ≤ ConjugateAdditiveCharacters.DD (K := K) v y := le_max_left _ _
  have d2 := hD y hy
  rw [Real.norm_of_nonneg (by linarith)] at d2
  simp only [norm_one, one_mul, id, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by linarith) (d2.trans (le_abs_self _)) k
theorem fam_tr (v : CP K) (h : IsSmoothBoundedCuspidal φ) {m : Measure (GL (Fin n) ℂ)} [IsFiniteMeasure m] {C} (hC : IsCompact C) (hz : m Cᶜ = 0) :
    A1.Fam m fun p g => φ (g * jC v p) := by
  simpa only [one_mul, id] using ConjugateAdditiveCharacters.family_weightedAverage (ν := m) v (η := fun _ => (1 : ℂ)) (γ := id) continuous_const continuous_id (hbC v hC hz) h
theorem fix_tr {U} (v : CP K) (h : Fix U φ) (p : GL (Fin n) ℂ) : Fix U fun g => φ (g * jC v p) := by
  have a : Fix U fun g => 1 * φ (g * jC v p) := fix_archimedean_rightTranslate h 1 (jC v p : G K n).1
  simpa only [one_mul] using a
theorem fam_dif (v : CP K) (h : IsSmoothBoundedCuspidal φ) {m : Measure (GL (Fin n) ℂ)} [IsFiniteMeasure m] {C} (hC : IsCompact C) (hz : m Cᶜ = 0) :
    A1.Fam m fun p g => φ (g * jC v p) - φ g := by
  obtain ⟨U, hU, hf⟩ := h.lev
  have a := fam_tr v h hC hz
  refine ⟨(h.cont.comp (continuous_snd.mul (continuous_jC.comp continuous_fst))).sub (h.cont.comp continuous_snd),
    fun p => (sc_sub v h p).toCu, fun p => (sc_sub v h p).sm, ⟨U, hU, fun p u hu g => ?_⟩, fun k => ?_⟩
  · simp only [fix_tr v hf p u hu g, hf u hu g]
  · obtain ⟨b, hb, e⟩ := a.bd k
    obtain ⟨B, hB⟩ := h.bd k
    exact ⟨fun p => b p + B, hb.add (integrable_const B), fun p => sem_sub₂ (a.sm p) h.sm (e p) hB⟩
theorem sem_integral₂ {m : Measure (GL (Fin n) ℂ)} [IsProbabilityMeasure m] {Φ : GL (Fin n) ℂ → G K n → ℂ} (F : A1.Fam m Φ) {C}
    (hz : m Cᶜ = 0) {k ε} (hε : ∀ p ∈ C, RightDerivativesBounded₂ k ε (Φ p)) : RightDerivativesBounded₂ k ε fun g => ∫ p, Φ p g ∂m := by
  obtain ⟨b₀, -, hb⟩ := F.bd k
  have ae : ∀ᵐ p ∂m, p ∈ C := by rw [ae_iff]; exact hz
  let b : GL (Fin n) ℂ → ℝ := fun p => if p ∈ C then ε else b₀ p
  have e : b =ᵐ[m] fun _ => ε := ae.mono fun p hp => by simp [b, hp]
  have := F.sem (b := b) ((integrable_const ε).congr e.symm) fun p => by
    by_cases hp : p ∈ C
    · simpa [b, hp] using hε p hp
    · simpa [b, hp] using hb p
  rwa [integral_congr_ae e, integral_const, probReal_univ, one_smul] at this
theorem near (v : CP K) (h : IsSmoothBoundedCuspidal φ) {U} (hU : Fix U φ) {m : Measure (GL (Fin n) ℂ)} [IsProbabilityMeasure m] {C} (hC : IsCompact C)
    (hz : m Cᶜ = 0) {k ε} (hε : ∀ p ∈ C, RightDerivativesBounded₂ k ε fun g => φ (g * jC v p) - φ g) :
    IsSmoothBoundedCuspidal (fun g => ∫ p, φ (g * jC v p) ∂m) ∧ Fix U (fun g => ∫ p, φ (g * jC v p) ∂m) ∧
    IsSmoothBoundedCuspidal (fun g => (∫ p, φ (g * jC v p) ∂m) - φ g) ∧ Fix U (fun g => (∫ p, φ (g * jC v p) ∂m) - φ g) ∧
    RightDerivativesBounded₂ k ε fun g => (∫ p, φ (g * jC v p) ∂m) - φ g := by
  have a := fam_tr v h hC hz
  have d := fam_dif v h hC hz
  have e : (fun g => ∫ p, (φ (g * jC v p) - φ g) ∂m) = fun g => (∫ p, φ (g * jC v p) ∂m) - φ g := funext fun g => by
    obtain ⟨B, hB⟩ := h.bd 0
    have i : Integrable (fun p => φ (g * jC v p)) m := Integrable.of_bound
      (h.cont.comp ((continuous_const (y := g)).mul continuous_jC)).aestronglyMeasurable B (.of_forall fun p => RightDerivativesBounded.norm hB _)
    rw [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]
  have f : ∀ p, Fix U fun g => φ (g * jC v p) - φ g := fun p u hu g => by
    simp only [fix_tr v hU p u hu g, hU u hu g]
  exact ⟨a.sc, a.fix (fix_tr v hU), e ▸ d.sc, e ▸ d.fix f, e ▸ sem_integral₂ d hz hε⟩
theorem globalRankinSelbergIntegral_sub_left {N n : ℕ} (hl : n ≤ N) {χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) (μ : Measure (G K n)) (D) {a b : G K N → ℂ}
    (ca : Continuous a) (cb : Continuous b) (φ' : G K n → ℂ) (s : ℂ)
    (ia : IntegrableOn (fun h => PartialWhittakerCoefficient χ (n + 1) a (em hl h) * φ' h * (ad h : ℂ) ^ (s - ((N : ℂ) - n) / 2)) D μ)
    (ib : IntegrableOn (fun h => PartialWhittakerCoefficient χ (n + 1) b (em hl h) * φ' h * (ad h : ℂ) ^ (s - ((N : ℂ) - n) / 2)) D μ) :
    GlobalRankinSelbergIntegral₂ hl χ μ D (fun g => a g - b g) φ' s = GlobalRankinSelbergIntegral₂ hl χ μ D a φ' s - GlobalRankinSelbergIntegral₂ hl χ μ D b φ' s := by
  have e : ∀ g, PartialWhittakerCoefficient χ (n + 1) (fun g => a g - b g) g = PartialWhittakerCoefficient χ (n + 1) a g - PartialWhittakerCoefficient χ (n + 1) b g := fun g => by
    simp only [PartialWhittakerCoefficient, sub_mul]
    exact integral_sub ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV _).integrableOn (continuous_whittakerIntegrand₂ hχ ca _ g)) ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV _).integrableOn (continuous_whittakerIntegrand₂ hχ cb _ g))
  simp only [GlobalRankinSelbergIntegral₂, e, sub_mul]
  exact integral_sub ia ib
theorem pW_update_mul_jC {N : ℕ} (W : CP K → LF N) (F : LF N) (A) (v : CP K) (g : G K N) (p) :
    pW (pr (update W v F)) A (g * jC v p) = F (g.1.2 v * p) * Cst v W A g := by
  rw [pW, pr_update, Cst, mul_assoc]
  congr 2
  · simp [jC]
  · exact Finset.prod_congr rfl fun u hu => by simp [jC, Finset.ne_of_mem_erase hu]
  · simp [jC]
theorem pW_update_eq_mul_Cst {N : ℕ} (W : CP K → LF N) (F : LF N) (A) (v : CP K) (g : G K N) :
    pW (pr (update W v F)) A g = F (g.1.2 v) * Cst v W A g := by
  rw [pW, pr_update, Cst, mul_assoc]
theorem partialWhittakerCoefficient_average {b} (v : CP K) (h : IsSmoothBoundedCuspidal φ) {W : CP K → LF n} {F : LF n} {A} (e : PartialWhittakerCoefficient (χb K b) 1 φ = pW (pr (update W v F)) A)
    {m : Measure (GL (Fin n) ℂ)} [IsFiniteMeasure m] {C} (hC : IsCompact C) (hz : m Cᶜ = 0) :
    PartialWhittakerCoefficient (χb K b) 1 (fun g => ∫ p, φ (g * jC v p) ∂m) = pW (pr (update W v fun x => ∫ p, F (x * p) ∂m)) A := funext fun g => by
  have := (fam_tr v h hC hz).wk (L2.ps_χb b) 1 g
  rw [this, pW_update_eq_mul_Cst, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have := partialWhittakerCoefficient_mul_rightTranslate (χb K b) 1 φ 1 (jC v p) g
  simp only [one_mul] at this
  simp only [this, e, pW_update_mul_jC]
end RankinSelbergTheory.PoleAnalysis.PoleEstimates
end
end
section
open Complex Filter Topology Set
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR)

theorem EB_of_expStrips {f : ℂ → ℂ} (h : LocalFactorsTheory.ExpStrips f) (a₀ : ℝ) : HasExponentialStripGrowth a₀ f := fun a b _ => by
  obtain ⟨K, C, _, _, h⟩ := h a b
  exact ⟨K, C, h⟩

theorem EB_exists_nonneg_exp_bound {a₀ : ℝ} {f : ℂ → ℂ} (h : HasExponentialStripGrowth a₀ f) (a b : ℝ) (ha : a₀ < a) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * Real.exp (c * |s.im|) := by
  obtain ⟨C, c, hC⟩ := h a b ha
  refine ⟨|C|, |c|, abs_nonneg _, abs_nonneg _, fun s h1 h2 => (hC s h1 h2).trans ?_⟩
  have : Real.exp (c * |s.im|) ≤ Real.exp (|c| * |s.im|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _))
  calc C * Real.exp (c * |s.im|) ≤ |C| * Real.exp (c * |s.im|) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left this (abs_nonneg _)

theorem EB_mul_of_EB {a₀ : ℝ} {f g : ℂ → ℂ} (hf : HasExponentialStripGrowth a₀ f) (hg : HasExponentialStripGrowth a₀ g) : HasExponentialStripGrowth a₀ fun s => f s * g s := fun a b ha => by
  obtain ⟨K, C, hK, hC, h⟩ := EB_exists_nonneg_exp_bound hf a b ha
  obtain ⟨K', C', hK', hC', h'⟩ := EB_exists_nonneg_exp_bound hg a b ha
  refine ⟨K * K', C + C', fun s h1 h2 => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h s h1 h2) (h' s h1 h2) (norm_nonneg _) (by positivity)

theorem EB_const_fun (a₀ : ℝ) (c : ℂ) : HasExponentialStripGrowth a₀ fun _ => c := fun a b _ => ⟨‖c‖, 0, fun s _ _ => by simp⟩

theorem EB_finset_prod {ι : Type} (S : Finset ι) {a₀ : ℝ} {f : ι → ℂ → ℂ} (hf : ∀ i, HasExponentialStripGrowth a₀ (f i)) :
    HasExponentialStripGrowth a₀ fun s => ∏ i ∈ S, f i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using EB_const_fun a₀ 1
  | insert i S hi ih => simpa only [Finset.prod_insert hi] using EB_mul_of_EB (hf i) ih

theorem expStrips_inv_gammaComplex : LocalFactorsTheory.ExpStrips fun s => (Gammaℂ s)⁻¹ := by
  have h2 : LocalFactorsTheory.ExpStrips fun _ : ℂ => (2 : ℂ)⁻¹ := LocalFactorsTheory.BddStrips.exp fun a b => ⟨‖(2 : ℂ)⁻¹‖, fun _ _ _ => le_rfl⟩
  have hq : (0 : ℝ) < 2 * Real.pi := by positivity
  have := h2.mul ((LocalFactorsTheory.cpow_bdd hq).exp.mul LocalFactorsTheory.expStrips_inv_Gamma)
  convert this using 2 with s
  rw [Gammaℂ_def, mul_inv, mul_inv, cpow_neg, inv_inv]
  push_cast
  ring

theorem refl_exp {f : ℂ → ℂ} (hf : LocalFactorsTheory.ExpStrips f) (d : ℂ) : LocalFactorsTheory.ExpStrips fun s => f (d - s) := fun a b => by
  obtain ⟨K, C, hK, hC, h⟩ := hf (d.re - b) (d.re - a)
  refine ⟨K * Real.exp (C * |d.im|), C, by positivity, hC, fun s h1 h2 => ?_⟩
  refine (h (d - s) (by simp; linarith) (by simp; linarith)).trans ?_
  rw [mul_assoc, ← Real.exp_add, sub_im]
  have := abs_add_le d.im (-s.im)
  rw [abs_neg, ← sub_eq_add_neg] at this
  gcongr
  nlinarith

theorem hasExponentialStripGrowth_gammaComplex (L : ℝ) (β : ℂ) (hβ : L ≤ β.re) : HasExponentialStripGrowth (-L) fun s => Gammaℂ (s + β) := by
  intro a b ha
  have hpos : ∀ x ∈ Icc (a + β.re) (b + β.re), 0 < x := fun x hx => by linarith [hx.1]
  have hc : ContinuousOn Real.Gamma (Icc (a + β.re) (b + β.re)) := fun x hx =>
    (Real.differentiableAt_Gamma fun m hm => by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith [hpos x hx]).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨2 * |M|, 0, fun s h1 h2 => ?_⟩
  have hw : (s + β).re ∈ Icc (a + β.re) (b + β.re) := by
    simp only [add_re]; exact ⟨by linarith, by linarith⟩
  have hw0 := hpos _ hw
  have e1 : ‖((2 : ℂ) * Real.pi) ^ (-(s + β))‖ ≤ 1 := by
    have : ((2 : ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity)]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.pi_gt_three]) ?_
    simp only [neg_re]; linarith
  have e2 : ‖Gamma (s + β)‖ ≤ |M| :=
    (LocalFactorsTheory.norm_Gamma_le hw0).trans ((le_abs_self _).trans ((hM _ hw).trans (le_abs_self _)))
  show ‖Gammaℂ (s + β)‖ ≤ _
  rw [Gammaℂ_def, norm_mul, norm_mul]
  simp only [zero_mul, Real.exp_zero, mul_one, Complex.norm_ofNat]
  calc 2 * ‖((2 : ℂ) * Real.pi) ^ (-(s + β))‖ * ‖Gamma (s + β)‖ ≤ 2 * 1 * |M| := by gcongr
    _ = 2 * |M| := by ring

theorem divide {L : ℝ} {H g : ℂ → ℂ} {x : ℂ} (k : ℕ) (hx : x ∈ U (-L)) (hH : DifferentiableOn ℂ H (U (-L)))
    (hE : HasExponentialStripGrowth (-L) H) (hg : AnalyticAt ℂ g x) (hg0 : g x ≠ 0) (hev : ∀ᶠ s in 𝓝 x, H s = (s - x) ^ k • g s) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (U (-L)) ∧ HasExponentialStripGrowth (-L) G ∧ G x ≠ 0 ∧ ∀ s, s ≠ x → H s = (s - x) ^ k * G s := by
  set G : ℂ → ℂ := Function.update (fun s => H s / (s - x) ^ k) x (g x) with hG
  have Gne : ∀ s, s ≠ x → G s = H s / (s - x) ^ k := fun s hs => by rw [hG, Function.update_of_ne hs]
  have ev : G =ᶠ[𝓝 x] g := by
    filter_upwards [hev] with s hs
    by_cases h : s = x
    · subst h; simp [hG]
    · rw [Gne s h, hs, smul_eq_mul]
      field_simp [sub_ne_zero.2 h]
  have Gd : DifferentiableOn ℂ G (U (-L)) := by
    intro s hs
    by_cases h : s = x
    · subst h
      exact (hg.differentiableAt.congr_of_eventuallyEq ev).differentiableWithinAt
    · have e : G =ᶠ[𝓝 s] fun s => H s / (s - x) ^ k := by
        filter_upwards [isOpen_ne.mem_nhds h] with y hy using Gne y hy
      have : DifferentiableAt ℂ (fun s => H s / (s - x) ^ k) s :=
        (hH.differentiableAt ((U_open _).mem_nhds hs)).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 h))
      exact (this.congr_of_eventuallyEq e).differentiableWithinAt
  refine ⟨G, Gd, ?_, by rw [ev.self_of_nhds]; exact hg0, fun s hs => ?_⟩
  · intro a b ha
    obtain ⟨C, c, hC, hc, h⟩ := EB_exists_nonneg_exp_bound hE a b ha
    set T := |x.im| + 1 with hT
    have hsub : Icc a b ×ℂ Icc (-T) T ⊆ U (-L) := fun s hs => by
      have := hs.1.1
      simp only [U, mem_ofPred_eq]; linarith
    obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc : IsCompact (Icc a b ×ℂ Icc (-T) T)).exists_bound_of_continuousOn
      (Gd.continuousOn.mono hsub)
    refine ⟨|M| + C, c, fun s h1 h2 => ?_⟩
    have e1 : 1 ≤ Real.exp (c * |s.im|) := Real.one_le_exp (by positivity)
    rcases le_or_gt |s.im| T with h3 | h3
    · have := hM s ⟨⟨h1, h2⟩, abs_le.1 h3⟩
      have hm := le_abs_self M
      have : ‖G s‖ ≤ |M| := by linarith
      nlinarith [abs_nonneg M]
    · have him : 1 ≤ |(s - x).im| := by
        have := abs_add_le (s - x).im x.im
        simp only [sub_im, sub_add_cancel] at this ⊢
        linarith
      have hn : 1 ≤ ‖s - x‖ := him.trans (abs_im_le_norm _)
      have hne : s ≠ x := fun h0 => by rw [h0, sub_self, norm_zero] at hn; linarith
      rw [Gne s hne, norm_div, norm_pow]
      have := h s h1 h2
      refine (div_le_self (norm_nonneg _) (one_le_pow₀ hn)).trans (this.trans ?_)
      nlinarith [abs_nonneg M]
  · rw [Gne s hs]
    field_simp [sub_ne_zero.2 hs]

theorem pole_core {M H g u : ℂ → ℂ} {Q : Polynomial ℂ} {x : ℂ} {L : ℝ} (hx : -L < x.re)
    (hH : DifferentiableOn ℂ H (U (-L))) (hE : HasExponentialStripGrowth (-L) H) (hQ : Q ≠ 0)
    (hM : ∀ᶠ s in lR, M s * Q.eval s = H s) (hg : MeromorphicAt g x) (hg0 : 0 < meromorphicOrderAt g x)
    (hu : AnalyticAt ℂ u x) (hu0 : u x ≠ 0) (hgH : ∀ᶠ s in 𝓝[≠] x, g s * H s = u s * Q.eval s) :
    ∃ (p : Polynomial ℂ) (G : ℂ → ℂ), DifferentiableOn ℂ G {s | -L < s.re} ∧ HasExponentialStripGrowth (-L) G ∧ G x ≠ 0 ∧
      ∀ᶠ s in lR, M s * p.eval s * (s - x) = G s := by
  obtain ⟨Q₁, hQ₁, hnd⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ x
  set r := Q.rootMultiplicity x with hr
  have hQ₁x : Q₁.eval x ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.2 h)
  have Qe : ∀ s, Q.eval s = (s - x) ^ r * Q₁.eval s := fun s => by
    conv_lhs => rw [hQ₁]
    simp
  have Han : AnalyticAt ℂ H x := hH.analyticOnNhd (U_open _) x hx
  have pa : ∀ P : Polynomial ℂ, AnalyticAt ℂ (fun s => P.eval s) x := fun P =>
    P.differentiable.analyticAt x
  have o1 : meromorphicOrderAt (fun s => u s * Q.eval s) x = ((r : ℤ) : WithTop ℤ) := by
    have hm : MeromorphicAt (fun s => u s * Q.eval s) x := (hu.mul (pa Q)).meromorphicAt
    rw [meromorphicOrderAt_eq_int_iff hm]
    refine ⟨fun s => u s * Q₁.eval s, hu.mul (pa Q₁), mul_ne_zero hu0 hQ₁x, Eventually.of_forall fun s => ?_⟩
    simp only [Qe, zpow_natCast, smul_eq_mul]
    ring
  have o2 : meromorphicOrderAt g x + meromorphicOrderAt H x = ((r : ℤ) : WithTop ℤ) := by
    rw [← meromorphicOrderAt_mul hg Han.meromorphicAt, ← o1]
    exact meromorphicOrderAt_congr hgH
  have hoH := Han.meromorphicOrderAt_eq
  cases ho : analyticOrderAt H x with
  | top =>
    rw [ho] at hoH
    simp only [ENat.map_top] at hoH
    rw [hoH] at o2
    simp at o2
  | coe k =>
    rw [ho] at hoH
    simp only [ENat.map_natCast] at hoH
    rw [hoH] at o2
    have hkr : k + 1 ≤ r := by
      cases hgm : meromorphicOrderAt g x with
      | top => rw [hgm] at o2; simp at o2
      | coe m =>
        rw [hgm] at o2 hg0
        have h1 : (0 : ℤ) < m := by exact_mod_cast hg0
        have h2 : m + (k : ℤ) = r := by exact_mod_cast o2
        omega
    obtain ⟨g₁, a1, a2, a3⟩ := (Han.analyticOrderAt_eq_natCast).1 ho
    obtain ⟨G, gd, ge, g0, gh⟩ := divide k hx hH hE a1 a2 a3
    refine ⟨Q₁ * (Polynomial.X - Polynomial.C x) ^ (r - k - 1), G, gd, ge, g0, ?_⟩
    have hre : ∀ᶠ s : ℂ in lR, x.re < s.re := tendsto_comap.eventually (eventually_gt_atTop x.re)
    filter_upwards [hM, hre] with s h1 h2
    have hs : s ≠ x := fun h0 => by rw [h0] at h2; exact lt_irrefl _ h2
    have hp : s - x ≠ 0 := sub_ne_zero.2 hs
    apply mul_left_cancel₀ (pow_ne_zero k hp)
    rw [← gh s hs, ← h1, Qe]
    obtain ⟨e, he⟩ : ∃ e, r = e + 1 + k := ⟨r - k - 1, by omega⟩
    have : r - k - 1 = e := by omega
    rw [this, he]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring

end RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation
end
end
section
open Complex Filter Topology Set
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR)

theorem gam_shift (w : ℂ) (h : Gammaℂ w ≠ 0) (N : ℕ) :
    (2 * (Real.pi : ℂ)) ^ N * Gammaℂ (w + N) = Gammaℂ w * ∏ k ∈ Finset.range N, (w + k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hne : w + N ≠ 0 := by
      intro h0
      apply h
      have : w = -(N : ℂ) := by linear_combination h0
      rw [this, Gammaℂ_def, Complex.Gamma_neg_nat_eq_zero]
      simp
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, Nat.cast_succ, ← add_assoc, Gammaℂ_add_one hne, pow_succ]
    field_simp

theorem differentiable_invGammaFactor (l : ℤ) : Differentiable ℂ (RankinSelbergTheory.iC l) :=
  differentiable_Gammaℂ_inv.comp (differentiable_id.add_const _)

theorem gammaComplex_ne_zero_of_re_pos {w : ℂ} (h : 0 < w.re) : Gammaℂ w ≠ 0 := by
  have hq : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos h)
  rw [Ne, cpow_eq_zero_iff]
  exact fun h0 => hq h0.1

theorem invGammaFactor_ne_zero_of_re_pos (l : ℤ) {y : ℂ} (h : 0 < y.re) : RankinSelbergTheory.iC l y ≠ 0 := by
  refine inv_ne_zero (gammaComplex_ne_zero_of_re_pos ?_)
  have : (((l.natAbs : ℂ) / 2)).re = (l.natAbs : ℝ) / 2 := by simp
  rw [add_re, this]
  positivity

theorem gammaComplex_shift_mul_invGammaFactor (l : ℤ) (z s : ℂ) (N : ℕ) (h : RankinSelbergTheory.iC l (s + z) ≠ 0) :
    ((2 * (Real.pi : ℂ)) ^ N * Gammaℂ (s + z + (l.natAbs : ℂ) / 2 + N)) * RankinSelbergTheory.iC l (s + z) =
      ∏ k ∈ Finset.range N, (s + z + (l.natAbs : ℂ) / 2 + k) := by
  have hg : Gammaℂ (s + z + (l.natAbs : ℂ) / 2) ≠ 0 := fun h0 => h (by simp only [RankinSelbergTheory.iC]; rw [h0, inv_zero])
  rw [gam_shift _ hg]
  simp only [RankinSelbergTheory.iC]
  rw [mul_right_comm, mul_inv_cancel₀ hg, one_mul]

def GammaPoleClearingPolynomial (l : ℤ) (z : ℂ) (N : ℕ) : Polynomial ℂ :=
  ∏ k ∈ Finset.range N, (Polynomial.X + Polynomial.C (z + (l.natAbs : ℂ) / 2 + k))

theorem eval_Qf_eq_prod_range (l : ℤ) (z s : ℂ) (N : ℕ) :
    (GammaPoleClearingPolynomial l z N).eval s = ∏ k ∈ Finset.range N, (s + z + (l.natAbs : ℂ) / 2 + k) := by
  simp only [GammaPoleClearingPolynomial, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_congr rfl fun k _ => by ring

theorem monic_Qf (l : ℤ) (z : ℂ) (N : ℕ) : (GammaPoleClearingPolynomial l z N).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

theorem ev_ent {f : ℂ → ℂ} (hf : Differentiable ℂ f) {s₀ : ℂ} (h : f s₀ ≠ 0) (p : ℂ) :
    ∀ᶠ s in 𝓝[≠] p, f s ≠ 0 := by
  have h1 : s₀ ∈ U (min s₀.re p.re - 1) := by
    simp only [U, mem_ofPred_eq]; linarith [min_le_left s₀.re p.re]
  have h2 : p ∈ U (min s₀.re p.re - 1) := by
    simp only [U, mem_ofPred_eq]; linarith [min_le_right s₀.re p.re]
  exact ev_ne hf.differentiableOn ⟨s₀, h1, h⟩ h2

theorem differentiableAt_gammaComplex_of_re_pos {w : ℂ} (h : 0 < w.re) : DifferentiableAt ℂ Gammaℂ w := by
  have h1 := (differentiable_Gammaℂ_inv w).inv (inv_ne_zero (gammaComplex_ne_zero_of_re_pos h))
  have e : Gammaℂ = (fun s => (Gammaℂ s)⁻¹)⁻¹ := by funext s; simp
  rw [e]; exact h1

theorem core (n : ℕ) (l : Fin n → ℤ) (z : Fin n → ℂ) (D M : ℂ → ℂ) (x : ℂ) (hD : Differentiable ℂ D)
    (hE : ∀ a, HasExponentialStripGrowth a D) (hDx : D x ≠ 0)
    (ho : 0 < meromorphicOrderAt (fun s => ∏ i, BaseChangeAndInduction.gC (l i) (z i) s) x)
    (hM : ∀ᶠ s in lR, M s * ∏ i, RankinSelbergTheory.iC (l i) (s + z i) = D s * ∏ i, RankinSelbergTheory.iC (l i) (1 - s - z i)) :
    PoleAt x M := by
  intro L hL
  obtain ⟨N, hN⟩ := exists_nat_ge (L + ∑ i, |(z i).re|)
  have hβ : ∀ i, L ≤ (z i + ((l i).natAbs : ℂ) / 2 + N).re := by
    intro i
    have h1 : |(z i).re| ≤ ∑ i, |(z i).re| :=
      Finset.single_le_sum (f := fun i => |(z i).re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_abs_le (z i).re
    have h3 : ((((l i).natAbs : ℂ) / 2)).re = ((l i).natAbs : ℝ) / 2 := by simp
    have h4 : (0 : ℝ) ≤ ((l i).natAbs : ℝ) / 2 := by positivity
    rw [add_re, add_re, h3, natCast_re]
    linarith
  set e : Fin n → ℂ → ℂ := fun i s => (2 * (Real.pi : ℂ)) ^ N * Gammaℂ (s + z i + ((l i).natAbs : ℂ) / 2 + N) with he
  set J : Fin n → ℂ → ℂ := fun i s => RankinSelbergTheory.iC (l i) (1 - s - z i) with hJ
  set H : ℂ → ℂ := fun s => D s * ∏ i, (J i s * e i s) with hH
  set Q : Polynomial ℂ := ∏ i, GammaPoleClearingPolynomial (l i) (z i) N with hQ
  have Qm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => monic_Qf (l i) (z i) N
  have Jd : ∀ i, Differentiable ℂ (J i) := fun i => (differentiable_invGammaFactor (l i)).comp (by fun_prop)
  have ed : ∀ i, DifferentiableOn ℂ (e i) (U (-L)) := by
    intro i s hs
    have hpos : 0 < (s + z i + ((l i).natAbs : ℂ) / 2 + N).re := by
      have := hβ i
      have hs' : -L < s.re := hs
      simp only [add_re] at this ⊢
      linarith
    have h1 : DifferentiableAt ℂ (fun s => Gammaℂ (s + z i + ((l i).natAbs : ℂ) / 2 + N)) s :=
      DifferentiableAt.comp s (differentiableAt_gammaComplex_of_re_pos hpos) (by fun_prop)
    exact (h1.const_mul _).differentiableWithinAt
  have Hd : DifferentiableOn ℂ H (U (-L)) :=
    hD.differentiableOn.mul (DifferentiableOn.fun_finsetProd fun i _ => (Jd i).differentiableOn.mul (ed i))
  have JE : ∀ i, HasExponentialStripGrowth (-L) (J i) := by
    intro i
    have e0 : J i = fun s => (Gammaℂ (1 - z i + ((l i).natAbs : ℂ) / 2 - s))⁻¹ := by
      funext s
      show (Gammaℂ (1 - s - z i + ((l i).natAbs : ℂ) / 2))⁻¹ = _
      congr 2
      ring
    rw [e0]
    exact EB_of_expStrips (refl_exp expStrips_inv_gammaComplex (1 - z i + ((l i).natAbs : ℂ) / 2)) (-L)
  have eE : ∀ i, HasExponentialStripGrowth (-L) (e i) := by
    intro i
    have e0 : e i = fun s => (2 * (Real.pi : ℂ)) ^ N * Gammaℂ (s + (z i + ((l i).natAbs : ℂ) / 2 + N)) := by
      funext s
      show (2 * (Real.pi : ℂ)) ^ N * Gammaℂ (s + z i + ((l i).natAbs : ℂ) / 2 + N) = _
      congr 2
      ring
    rw [e0]
    exact EB_mul_of_EB (EB_const_fun (-L) ((2 * (Real.pi : ℂ)) ^ N)) (hasExponentialStripGrowth_gammaComplex L _ (hβ i))
  have HE : HasExponentialStripGrowth (-L) H := EB_mul_of_EB (hE _) (EB_finset_prod _ fun i => EB_mul_of_EB (JE i) (eE i))
  have hMQ : ∀ᶠ s in lR, M s * Q.eval s = H s := by
    have hre : ∀ᶠ s : ℂ in lR, ∀ i, 0 < (s + z i).re := eventually_all.2 fun i => by
      filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (-(z i).re))] with s hs
      simp only [add_re]; linarith
    filter_upwards [hM, hre] with s h1 h2
    have e1 : Q.eval s = ∏ i, (e i s * RankinSelbergTheory.iC (l i) (s + z i)) := by
      rw [hQ, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [eval_Qf_eq_prod_range, he]
      exact (gammaComplex_shift_mul_invGammaFactor (l i) (z i) s N (invGammaFactor_ne_zero_of_re_pos _ (h2 i))).symm
    rw [e1, Finset.prod_mul_distrib]
    simp only [hH, Finset.prod_mul_distrib, hJ]
    linear_combination (∏ i, e i s) * h1
  have hgm : MeromorphicAt (fun s => ∏ i, BaseChangeAndInduction.gC (l i) (z i) s) x := by
    refine MeromorphicAt.fun_prod fun i _ => ?_
    have h1 : AnalyticAt ℂ (fun s => RankinSelbergTheory.iC (l i) (s + z i)) x :=
      ((differentiable_invGammaFactor (l i)).comp (by fun_prop : Differentiable ℂ fun s : ℂ => s + z i)).analyticAt x
    have h2 : AnalyticAt ℂ (J i) x := (Jd i).analyticAt x
    exact (((analyticAt_const (v := I ^ (l i).natAbs)).mul h1).meromorphicAt).div h2.meromorphicAt
  have good : ∀ᶠ s in 𝓝[≠] x, ∀ i, RankinSelbergTheory.iC (l i) (s + z i) ≠ 0 ∧ J i s ≠ 0 := by
    refine eventually_all.2 fun i => ?_
    have a1 := ev_ent (f := fun s => RankinSelbergTheory.iC (l i) (s + z i))
      ((differentiable_invGammaFactor (l i)).comp (by fun_prop)) (s₀ := 1 - z i) (invGammaFactor_ne_zero_of_re_pos _ (by simp)) x
    have a2 := ev_ent (Jd i) (s₀ := - z i) (invGammaFactor_ne_zero_of_re_pos _ (by simp)) x
    exact a1.and a2
  refine pole_core hL Hd HE Qm.ne_zero hMQ hgm ho
    (u := fun s => (∏ i, I ^ (l i).natAbs) * D s) ((analyticAt_const).mul (hD.analyticAt x))
    (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ I_ne_zero) hDx) ?_
  filter_upwards [good] with s hs
  have per : ∀ i, BaseChangeAndInduction.gC (l i) (z i) s * (J i s * e i s) = I ^ (l i).natAbs * (GammaPoleClearingPolynomial (l i) (z i) N).eval s := by
    intro i
    obtain ⟨h1, h2⟩ := hs i
    rw [eval_Qf_eq_prod_range, ← gammaComplex_shift_mul_invGammaFactor (l i) (z i) s N h1]
    simp only [BaseChangeAndInduction.gC, he]
    simp only [hJ] at h2 ⊢
    field_simp
  calc (∏ i, BaseChangeAndInduction.gC (l i) (z i) s) * H s = D s * ∏ i, (BaseChangeAndInduction.gC (l i) (z i) s * (J i s * e i s)) := by
        rw [Finset.prod_mul_distrib (f := fun i => BaseChangeAndInduction.gC (l i) (z i) s)]; simp only [hH]; ring
    _ = D s * ∏ i, (I ^ (l i).natAbs * (GammaPoleClearingPolynomial (l i) (z i) N).eval s) := by
        rw [Finset.prod_congr rfl fun i _ => per i]
    _ = _ := by
        rw [Finset.prod_mul_distrib, hQ, Polynomial.eval_prod]; ring

theorem pole_shift {x e : ℂ} {M : ℂ → ℂ} (h : PoleAt x fun s => M (s - e)) : PoleAt (x - e) M := by
  intro L hL
  have hL' : -(L - e.re) < x.re := by
    simp only [sub_re] at hL; linarith
  obtain ⟨p, G, gd, ge, g0, gh⟩ := h (L - e.re) hL'
  refine ⟨p.comp (Polynomial.X + Polynomial.C e), fun s => G (s + e), ?_, ?_, by simpa using g0, ?_⟩
  · refine gd.comp (differentiableOn_id.add_const _) fun s hs => ?_
    have hs' : -L < s.re := hs
    simp only [mem_ofPred_eq, add_re]
    linarith
  · intro a b ha
    obtain ⟨C, c, hC, hc, h⟩ := EB_exists_nonneg_exp_bound ge (a + e.re) (b + e.re) (by linarith)
    refine ⟨C * Real.exp (c * |e.im|), c, fun s h1 h2 => ?_⟩
    refine (h (s + e) (by simpa using h1) (by simpa using h2)).trans ?_
    rw [mul_assoc, ← Real.exp_add, add_im]
    have := abs_add_le s.im e.im
    gcongr
    nlinarith
  · have ht : Tendsto (fun s : ℂ => s + e) lR lR := by
      refine tendsto_comap_iff.2 ?_
      have : (Complex.re ∘ fun s : ℂ => s + e) = fun s => s.re + e.re := by
        funext s; simp
      rw [this]
      exact tendsto_atTop_add_const_right _ _ tendsto_comap
    filter_upwards [ht.eventually gh] with s hs
    simp only [add_sub_cancel_right] at hs
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hs]
    ring

theorem sep : Sep := by
  intro ι _ a b σ T hT h1 h2 v
  refine sep_core a b σ T hT (fun v => (h1 v).1) (fun v => (h1 v).2.1) (fun v => ?_) (fun t ht => ?_) v
  · obtain ⟨s, hs, h0⟩ := (h1 v).2.2
    exact ⟨s, hs, h0⟩
  · obtain ⟨c, hc, h⟩ := h2 t ht
    obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.1 h)
    exact ⟨c, hc, R, fun s hs => hR s.re hs s rfl⟩

theorem gammaFactorStripGrowthStatement₂ : GammaFactorStripGrowthStatement := fun n l z D M x e hD hE hx ho hM =>
  pole_shift (core n l z D (fun s => M (s - e)) x hD hE hx ho hM)

theorem t2 : RankinSelbergTheory.PoleAnalysis.T2 := ⟨sep, gammaFactorStripGrowthStatement₂⟩

end RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleAnalysisTranslates
open ArchimedeanWhittakerTheory.Jac
open SymplecticTransfer (UniT unitriangularSubgroup mem_unitriangularSubgroup)
variable {m : ℕ}
def rT (A : Matrix (Fin m) (Fin m) ℂ) : (AboveDiagonalIndex₃ m → ℂ) →ₗ[ℝ] (AboveDiagonalIndex₃ m → ℂ) where
  toFun y p := (sU y * A) p.1.1 p.1.2
  map_add' x y := by
    have : sU (x + y) = sU x + sU y := by
      ext a b; simp only [sU, Matrix.add_apply]; split_ifs <;> simp
    ext p; simp [this, Matrix.add_mul]
  map_smul' c y := by
    have : sU (c • y) = c • sU y := by
      ext a b; simp only [sU, Matrix.smul_apply]; split_ifs <;> simp
    ext p; simp [this]
theorem rightMulCoordinates_apply (A : Matrix (Fin m) (Fin m) ℂ) (y p) : rT A y p = (sU y * A) p.1.1 p.1.2 := rfl
theorem strictUpper_rightMulCoordinates {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.BlockTriangular id) (y : AboveDiagonalIndex₃ m → ℂ) : sU (rT A y) = sU y * A := by
  ext a b
  by_cases hab : a < b
  · simp only [sU, hab, dif_pos, rightMulCoordinates_apply]
  · rw [St_sU _ a b (not_lt.1 hab), Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : a < c
    · rw [hA (show id b < id c from (not_lt.1 hab).trans_lt hc), mul_zero]
    · rw [St_sU y a c (not_lt.1 hc), zero_mul]
theorem rightMulCoordinates_mul {A : Matrix (Fin m) (Fin m) ℂ} (B : Matrix (Fin m) (Fin m) ℂ) (hA : A.BlockTriangular id) (y : AboveDiagonalIndex₃ m → ℂ) :
    rT (A * B) y = rT B (rT A y) := by
  ext p; simp only [rightMulCoordinates_apply, strictUpper_rightMulCoordinates hA, Matrix.mul_assoc]
theorem rightMulCoordinates_pow {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Z.BlockTriangular id) (k : ℕ) : rT Z ^ k = rT (Z ^ k) := by
  induction k with
  | zero => ext y p; simp [rightMulCoordinates_apply, strictUpper_apply]
  | succ k ih =>
    refine LinearMap.ext fun y => ?_
    rw [pow_succ, pow_succ', Module.End.mul_apply, ih, rightMulCoordinates_mul _ hZ]
theorem isNilpotent_rightMulCoordinates_sub_one {u : GL (Fin m) ℂ} (h : UniT u) : IsNilpotent (rT u.val - 1) := by
  have e : rT u.val - 1 = rT (u.val - 1) := by
    ext y p
    simp [rightMulCoordinates_apply, Matrix.mul_sub, strictUpper_apply]
  rw [e]
  exact ⟨m, by rw [rightMulCoordinates_pow (blockTriangular_of_strictUpper (uni_st h)), st_nil (uni_st h)]; ext y p; simp [rightMulCoordinates_apply]⟩
theorem unipotentOfCoordinates_mul_unipotent {u : GL (Fin m) ℂ} (h : UniT u) (y : AboveDiagonalIndex₃ m → ℂ) : uG y * u = uG (rT u.val y + cU u) := by
  apply Units.ext
  have e : sU (rT u.val y + cU u) = sU (rT u.val y) + sU (cU u) := by
    ext a b; simp only [sU, Matrix.add_apply]; split_ifs <;> simp
  have hb : u.val.BlockTriangular id := fun a b hb => by
    rw [h a b (le_of_lt hb)]; exact Matrix.one_apply_ne (ne_of_gt hb)
  rw [Units.val_mul, unitriangularOf_val, unitriangularOf_val, e, strictUpper_rightMulCoordinates hb, sU_cU_eq_sub_one h, Matrix.add_mul, Matrix.one_mul]
  abel
theorem tR_mp (μ : Measure (AboveDiagonalIndex₃ m → ℂ)) [μ.IsAddHaarMeasure] {u : GL (Fin m) ℂ} (h : UniT u) :
    MeasurePreserving (fun y => rT u.val y + cU u) μ μ :=
  (measurePreserving_add_right μ (cU u)).comp (unip_mp μ _ (isNilpotent_rightMulCoordinates_sub_one h))
abbrev UnipotentSubgroup (m : ℕ) : Subgroup (GL (Fin m) ℂ) := unitriangularSubgroup (Fin m) ℂ
theorem isClosed_unipotentSubgroup : IsClosed (UnipotentSubgroup m : Set (GL (Fin m) ℂ)) := by
  have : (UnipotentSubgroup m : Set (GL (Fin m) ℂ)) = ⋂ (i) (j) (_ : j ≤ i), {u | u.val i j = (1 : Matrix (Fin m) (Fin m) ℂ) i j} := by
    ext u; simp [mem_unitriangularSubgroup, UniT]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (Continuous.matrix_elem Units.continuous_val _ _) continuous_const
instance : LocallyCompactSpace (UnipotentSubgroup m) := SymplecticTransfer.locallyCompactSpace_closed_subgroup isClosed_unipotentSubgroup
def uN : (AboveDiagonalIndex₃ m → ℂ) ≃ₜ UnipotentSubgroup m where
  toFun y := ⟨uG y, unitriangularOf_unipotent y⟩
  invFun u := cU u.1
  left_inv y := cU_uG_eq_self y
  right_inv u := Subtype.ext (uG_cU_of_uniT u.2)
  continuous_toFun := continuous_unitriangularOf.subtype_mk _
  continuous_invFun := continuous_aboveDiagonalEntries.comp continuous_subtype_val
def lN (m : ℕ) : Measure (UnipotentSubgroup m) := Measure.map uN volume
instance : (lN m).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map _ uN
  toIsOpenPosMeasure := uN.continuous.isOpenPosMeasure_map uN.surjective
  map_mul_left_eq_self u := by
    obtain ⟨y, rfl⟩ := uN.surjective u
    have : (fun x => uN y * x) ∘ uN = uN ∘ fun z => lT (uG y).val z + cU (uG y) :=
      funext fun z => Subtype.ext (mul_uG_eq_uG_lT_add_cU (unitriangularOf_unipotent y) z)
    rw [lN, Measure.map_map (by fun_prop) uN.continuous.measurable, this,
      ← Measure.map_map uN.continuous.measurable (measurePreserving_unipotent_left_translation volume (unitriangularOf_unipotent y)).measurable, (measurePreserving_unipotent_left_translation volume (unitriangularOf_unipotent y)).map_eq]
instance : (lN m).IsMulRightInvariant where
  map_mul_right_eq_self u := by
    obtain ⟨y, rfl⟩ := uN.surjective u
    have : (fun x => x * uN y) ∘ uN = uN ∘ fun z => rT (uG y).val z + cU (uG y) :=
      funext fun z => Subtype.ext (unipotentOfCoordinates_mul_unipotent (unitriangularOf_unipotent y) z)
    rw [lN, Measure.map_map (by fun_prop) uN.continuous.measurable, this,
      ← Measure.map_map uN.continuous.measurable (tR_mp volume (unitriangularOf_unipotent y)).measurable, (tR_mp volume (unitriangularOf_unipotent y)).map_eq]
theorem sat_eq (C : Set (GL (Fin m) ℂ)) : unipotentSaturation C = L1.sat (UnipotentSubgroup m) C := rfl
theorem ex_Q (μ : Measure (GL (Fin m) ℂ)) [μ.IsHaarMeasure] : ∃ ν : Measure (GL (Fin m) ℂ), SigmaFinite ν ∧ L1.Q μ (lN m) ν := by
  obtain ⟨ν, -, q⟩ := L1.sec_ex isClosed_unipotentSubgroup μ (lN m)
  refine ⟨ν, ⟨⟨⟨fun n => L1.sat (UnipotentSubgroup m) (compactCovering _ n), fun _ => trivial,
    fun n => L1.sec_fin isClosed_unipotentSubgroup q (isCompact_compactCovering _ n), ?_⟩⟩⟩, q⟩
  refine eq_univ_of_forall fun g => ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 (iUnion_compactCovering (GL (Fin m) ℂ) ▸ mem_univ g)
  exact mem_iUnion.2 ⟨n, 1, one_mem _, g, hn, (one_mul _).symm⟩
end RankinSelbergTheory.PoleAnalysis.PoleAnalysisTranslates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleAnalysisTranslates
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂
open SymplecticTransfer (UniT unitriangularSubgroup mem_unitriangularSubgroup)
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {N : Subgroup H}
theorem Q_map {μ : Measure H} {l : Measure N} {ν : Measure H} [SFinite l] [SFinite ν] (h : L1.Q μ l ν) :
    Measure.map (fun p : H × N => p.2.1 * p.1) (ν.prod l) = μ :=
  Measure.ext_of_lintegral _ fun F mF => by
    rw [lintegral_map mF (by fun_prop), lintegral_prod _ (by fun_prop), h F mF]
theorem pi_Q {ι : Type} [Fintype ι] {μ : Measure H} {l : Measure N} {ν : Measure H} [SigmaFinite μ] [SigmaFinite l]
    [SigmaFinite ν] (h : L1.Q μ l ν) {f : (ι → H) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ x, ∫⁻ u, f (fun i => (u i).1 * x i) ∂(Measure.pi fun _ : ι => l) ∂(Measure.pi fun _ : ι => ν) := by
  have mm : Measurable fun p : H × N => p.2.1 * p.1 := by fun_prop
  have e : Measure.pi (fun _ : ι => μ) = Measure.map (fun (z : ι → H × N) i => (z i).2.1 * (z i).1)
      (Measure.pi fun _ : ι => ν.prod l) := by
    have : SigmaFinite (Measure.map (fun p : H × N => p.2.1 * p.1) (ν.prod l)) := by
      rw [Q_map h]; infer_instance
    have := Measure.pi_map_pi (ι := ι) (μ := fun _ => ν.prod l) (f := fun _ (p : H × N) => p.2.1 * p.1)
      (fun _ => mm.aemeasurable)
    simp only [Q_map h] at this
    exact this.symm
  have mz : Measurable fun (z : ι → H × N) i => (z i).2.1 * (z i).1 := CompatibilityTheory.measurable_pi_lambda _ fun i => mm.comp (measurable_pi_apply i)
  have mp := measurePreserving_arrowProdEquivProdArrow H N ι (fun _ => ν) (fun _ => l)
  have mG : Measurable fun p : (ι → H) × (ι → N) => f fun i => (p.2 i).1 * p.1 i := hf.comp (by fun_prop)
  rw [e, lintegral_map hf mz,
    ← lintegral_prod _ mG.aemeasurable, ← mp.lintegral_comp mG]
  rfl
end gen
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {m : ℕ}
def jAe : (CP K → GL (Fin m) ℂ) ≃* ArchimedeanGL₃ K m where
  toFun := jA
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv := complexPlacesEmbedding_snd
  map_mul' := map_mul jA
def unipotentPiMulEquiv : (CP K → UnipotentSubgroup m) ≃* ArchUnipotent K m where
  toFun u := ⟨jA fun v => (u v).1, L1.mem_archimedeanUnipotent_iff.2 (complexPlacesEmbedding_unipotent_iff.2 fun v => (u v).2)⟩
  invFun w v := ⟨w.1.2 v, (L1.mem_archimedeanUnipotent_iff.1 w.2).2 v⟩
  left_inv _ := rfl
  right_inv w := Subtype.ext (complexPlacesEmbedding_snd _)
  map_mul' a b := Subtype.ext (map_mul jA _ _)
theorem jAe_c : Continuous (jAe (K := K) (m := m)) := continuous_complexPlacesEmbedding
theorem jAe_s : Continuous (jAe (K := K) (m := m)).symm := continuous_snd
theorem jNe_c : Continuous (unipotentPiMulEquiv (K := K) (m := m)) :=
  (continuous_complexPlacesEmbedding.comp (continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v))).subtype_mk _
theorem jNe_s : Continuous (unipotentPiMulEquiv (K := K) (m := m)).symm :=
  continuous_pi fun v => ((continuous_apply v).comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
theorem isSec_map_of_unimodularQuotient (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] {μ ν : Measure (GL (Fin m) ℂ)} [μ.IsHaarMeasure]
    [SigmaFinite ν] (q : L1.Q μ (lN m) ν) : IsSec (Measure.map (jA (K := K)) (Measure.pi fun _ => ν)) := by
  have jm : Measurable (jA (K := K) (n := m)) := continuous_complexPlacesEmbedding.measurable
  have nm : Measurable (unipotentPiMulEquiv (K := K) (m := m)) := jNe_c.measurable
  have : SigmaFinite μ := inferInstance
  have : (Measure.pi fun _ : CP K => μ).IsHaarMeasure := Measure.pi.isHaarMeasure _
  have : (Measure.pi fun _ : CP K => lN m).IsHaarMeasure := Measure.pi.isHaarMeasure _
  refine ⟨inferInstance, Measure.map jAe (Measure.pi fun _ => μ), Measure.map unipotentPiMulEquiv (Measure.pi fun _ => lN m),
    MulEquiv.isHaarMeasure_map _ _ jAe_c jAe_s, MulEquiv.isHaarMeasure_map _ _ jNe_c jNe_s, fun f hf => ?_⟩
  have k : ∀ g, (jAe g : ArchimedeanGL₃ K m) = jA g := fun _ => rfl
  have mI : Measurable fun x : ArchimedeanGL₃ K m => ∫⁻ u : ArchUnipotent K m, f (u.1 * x) ∂Measure.map unipotentPiMulEquiv (Measure.pi fun _ => lN m) :=
    Measurable.lintegral_prod_right' (f := fun p : ArchimedeanGL₃ K m × ArchUnipotent K m => f (p.2.1 * p.1)) (by fun_prop)
  rw [lintegral_map hf jAe_c.measurable, lintegral_map mI jm]
  simp only [k]
  rw [show (∫⁻ a, f (jA a) ∂Measure.pi fun _ : CP K => μ) = _ from pi_Q q (f := f ∘ jA) (hf.comp jm)]
  refine lintegral_congr fun x => ?_
  have mu : Measurable fun w : ArchUnipotent K m => f (w.1 * jA x) := hf.comp (by fun_prop)
  rw [lintegral_map mu nm]
  refine lintegral_congr fun u => congrArg f ?_
  exact map_mul jA (fun i => (u i).1) x
end RankinSelbergTheory.PoleAnalysis.PoleAnalysisTranslates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleAnalysisTranslates
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂ ArchimedeanWhittakerTheory.Jac
open SymplecticTransfer (UniT unitriangularSubgroup mem_unitriangularSubgroup)
section split
variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [T2Space T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T] {X : Type} [MeasurableSpace X]
theorem split (η : Measure T) [η.IsHaarMeasure] (ρ : Measure (T × X))
    (hi : ∀ t, Measure.map (fun z : T × X => (t * z.1, z.2)) ρ = ρ) (hf : ∀ C, IsCompact C → ρ (C ×ˢ univ) < ∞) :
    ∃ μ₀ : Measure X, IsFiniteMeasure μ₀ ∧ η.prod μ₀ = ρ := by
  obtain ⟨A, Ac, A1⟩ := exists_compact_mem_nhds (1 : T)
  have mA := Ac.isClosed.measurableSet
  have a0 : η A ≠ 0 := (Measure.measure_pos_of_mem_nhds η A1).ne'
  have a1 : η A ≠ ∞ := Ac.measure_lt_top.ne
  let lam : Set X → Measure T := fun B => (ρ.restrict (univ ×ˢ B)).map Prod.fst
  have la : ∀ B, MeasurableSet B → ∀ s, MeasurableSet s → lam B s = ρ (s ×ˢ B) := fun B hB s hs => by
    simp only [lam]
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
    congr 1; ext z; simp
  have key : ∀ B, MeasurableSet B → ∃ c : ℝ≥0, ∀ s, MeasurableSet s → ρ (s ×ˢ B) = c * η s := fun B hB => by
    have i1 : (lam B).IsMulLeftInvariant := ⟨fun t => Measure.ext fun s hs => by
      have mt : Measurable fun x : T => t * x := by fun_prop
      rw [Measure.map_apply mt hs, la B hB _ (mt hs), la B hB s hs]
      conv_rhs => rw [← hi t]
      rw [Measure.map_apply (by fun_prop) (hs.prod hB)]
      rfl⟩
    have i2 : IsFiniteMeasureOnCompacts (lam B) := ⟨fun C hC => by
      rw [la B hB C hC.measurableSet]
      exact (measure_mono (prod_mono_right (subset_univ _))).trans_lt (hf C hC)⟩
    have e := Measure.isMulLeftInvariant_eq_smul (lam B) η
    refine ⟨Measure.haarScalarFactor (lam B) η, fun s hs => ?_⟩
    rw [← la B hB s hs]
    exact (DFunLike.congr_fun e s).trans (by rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul])
  let μ₀ : Measure X := (η A)⁻¹ • (ρ.restrict (A ×ˢ univ)).map Prod.snd
  have m0 : ∀ B, MeasurableSet B → μ₀ B = (η A)⁻¹ * ρ (A ×ˢ B) := fun B hB => by
    simp only [μ₀, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
    congr 2; ext z; simp [and_comm]
  have fi : IsFiniteMeasure μ₀ := ⟨by
    rw [m0 _ MeasurableSet.univ]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 a0)) (hf A Ac)⟩
  refine ⟨μ₀, fi, Measure.prod_eq fun s B hs hB => ?_⟩
  obtain ⟨c, hc⟩ := key B hB
  rw [m0 B hB, hc s hs, hc A mA]
  rw [mul_comm (c : ℝ≥0∞) (η A), ← mul_assoc (η A)⁻¹ (η A), ENNReal.inv_mul_cancel a0 a1, one_mul, mul_comm]
end split
section vol
variable {ι : Type} [Fintype ι]
theorem lintegral_comp_inv_mul_pi_complex (c : ι → ℂˣ) (φ : (ι → ℂ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ y : ι → ℂ, φ (fun v => ((c v)⁻¹ : ℂˣ) * y v) = (∏ v, ‖(c v).val‖₊ ^ 2 : ℝ≥0) * ∫⁻ y, φ y := by
  let f : (ι → ℂ) →ₗ[ℝ] ι → ℂ := LinearMap.pi fun v => (Algebra.lmul ℝ ℂ ((c v)⁻¹ : ℂˣ)).comp (LinearMap.proj v)
  have d : LinearMap.det f = (∏ v, ‖(c v).val‖ ^ 2)⁻¹ := by
    rw [LinearMap.det_pi, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun v _ => by
      rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]; simp
  have p : 0 < ∏ v, ‖(c v).val‖ ^ 2 := Finset.prod_pos fun v _ => pow_pos (norm_pos_iff.2 (c v).ne_zero) 2
  have := lintegral_map (μ := volume) hφ f.continuous_of_finiteDimensional.measurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [d]; positivity), lintegral_smul_measure, d, inv_inv,
    abs_of_pos p] at this
  refine this.symm.trans ?_
  rw [smul_eq_mul, ← ENNReal.ofReal_coe_nnreal]; simp
end vol
variable {m : ℕ} (hm : 1 ≤ m)
theorem aT_apply (t : ℂˣ) (a b : Fin m) : (aT hm t).val a b = if a = b then (if a.val = 0 then t.val else 1) else 0 := by
  rw [aT, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
  · have : a = b := Fin.ext (ha.trans hb.symm)
    simp [hb, this, sc]
  · have : a ≠ b := fun e => hb (e ▸ ha)
    simp [ha, hb, this]
  · have : a ≠ b := fun e => ha (e ▸ hb)
    simp [ha, hb, this]
  · simp [ha, hb, Matrix.one_apply]
theorem aT_diag (t : ℂˣ) : (aT hm t).val = diagonal fun a : Fin m => if a.val = 0 then t.val else 1 := by
  ext a b
  rw [aT_apply, diagonal_apply]
theorem firstTorus_mul (s t : ℂˣ) : aT hm (s * t) = aT hm s * aT hm t := by
  apply Units.ext
  rw [Units.val_mul, aT_diag, aT_diag, aT_diag, diagonal_mul_diagonal]
  congr 1; ext a; split_ifs <;> simp
theorem aT_one : aT hm 1 = 1 := by
  apply Units.ext
  rw [aT_diag]; ext a b
  simp [diagonal_apply, Matrix.one_apply]
theorem aT_det (t : ℂˣ) : GeneralLinearGroup.det (aT hm t) = t := Units.ext (by
  show (aT hm t).val.det = t.val
  rw [aT, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det]; simp [sc])
theorem aT_c : Continuous (aT (N := m) hm) := gl_emb.continuous_iff.2 (continuous_matrix fun a b => by
  simp only [Function.comp, aT_apply]
  split_ifs <;> first | exact continuous_const | exact Units.continuous_val)
def cT (t : ℂˣ) (p : AboveDiagonalIndex₃ m) : ℂˣ := if p.1.1.val = 0 then t else 1
theorem firstTorus_conj_unipotentOfCoordinates (t : ℂˣ) (y : AboveDiagonalIndex₃ m → ℂ) :
    (aT hm t)⁻¹ * uG y * aT hm t = uG fun p => ((cT t p)⁻¹ : ℂˣ) * y p := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, aT_diag, unitriangularOf_val, unitriangularOf_val, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  ext a b
  rw [diagonal_mul, mul_diagonal]
  by_cases hab : a < b
  · have hb : b.val ≠ 0 := by have := Fin.lt_def.1 hab; omega
    simp only [sU, hab, dif_pos, hb, if_false, mul_one, cT]
    by_cases ha : a.val = 0 <;> simp [ha]
  · simp [sU, hab]
include hm in
theorem prod_norm_sq_torusRootValue (t : ℂˣ) : (∏ p : AboveDiagonalIndex₃ m, ‖(cT t p).val‖₊ ^ 2 : ℝ≥0) = (‖t.val‖₊ ^ 2) ^ (m - 1) := by
  have e : ∀ p : AboveDiagonalIndex₃ m, ‖(cT t p).val‖₊ ^ 2 = if p.1.1.val = 0 then ‖t.val‖₊ ^ 2 else 1 := fun p => by
    unfold cT; split_ifs <;> simp
  simp only [e]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  let i0 : Fin m := ⟨0, hm⟩
  have : (Finset.univ.filter fun p : AboveDiagonalIndex₃ m => p.1.1.val = 0).card = (Finset.Ioi i0).card := by
    refine Finset.card_bij (fun p _ => p.1.2) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun b hb => ?_)
    · have h0 := (Finset.mem_filter.1 hp).2
      have : p.1.1 = i0 := Fin.ext h0
      exact Finset.mem_Ioi.2 (this ▸ p.2)
    · have h1 := (Finset.mem_filter.1 hp).2
      have h2 := (Finset.mem_filter.1 hq).2
      exact Subtype.ext (Prod.ext (Fin.ext (h1.trans h2.symm)) h)
    · exact ⟨⟨(i0, b), Finset.mem_Ioi.1 hb⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  rw [this, Fin.card_Ioi]
  simp [i0]
theorem lintegral_conj_aT_lN (t : ℂˣ) (φ : GL (Fin m) ℂ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ u : UnipotentSubgroup m, φ ((aT hm t)⁻¹ * u.1 * aT hm t) ∂lN m = ((‖t.val‖₊ ^ 2) ^ (m - 1) : ℝ≥0) * ∫⁻ u : UnipotentSubgroup m, φ u.1 ∂lN m := by
  have mu := (uN (m := m)).continuous.measurable
  have m1 : Measurable fun u : UnipotentSubgroup m => φ ((aT hm t)⁻¹ * u.1 * aT hm t) := hφ.comp (by fun_prop)
  have m2 : Measurable fun u : UnipotentSubgroup m => φ u.1 := hφ.comp (by fun_prop)
  rw [lN, lintegral_map m1 mu, lintegral_map m2 mu, ← prod_norm_sq_torusRootValue hm t,
    ← lintegral_comp_inv_mul_pi_complex (cT t) (fun y => φ (uN y).1) (m2.comp mu)]
  exact lintegral_congr fun y => congrArg φ (firstTorus_conj_unipotentOfCoordinates hm t y)
end RankinSelbergTheory.PoleAnalysis.PoleAnalysisTranslates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleAnalysisTranslates
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂ ArchimedeanWhittakerTheory.Jac
open SymplecticTransfer (UniT unitriangularSubgroup mem_unitriangularSubgroup)
variable {m : ℕ}
def dG : GL (Fin m) ℂ →* ℂˣ := GeneralLinearGroup.det
theorem continuous_dG : Continuous (dG (m := m)) := Units.isEmbedding_val₀.continuous_iff.2
  (show Continuous fun g : GL (Fin m) ℂ => g.val.det from Continuous.matrix_det (by fun_prop))
theorem detHom_unipotent_eq_one {u : GL (Fin m) ℂ} (h : UniT u) : dG u = 1 := Units.ext h.det
def wN (m : ℕ) (t : ℂˣ) : ℝ≥0 := (‖t.val‖₊ ^ 2) ^ (m - 1)
theorem wN_map_mul (s t) : wN m (s * t) = wN m s * wN m t := by
  simp only [wN, Units.val_mul, nnnorm_mul, mul_pow]
theorem modulusWeight_ne_zero (t) : wN m t ≠ 0 := by
  simp [wN, t.ne_zero]
theorem continuous_wN : Continuous (wN m) := by unfold wN; fun_prop
theorem wN_mul_LC_cpow_eq_one (hm : 1 ≤ m) (t : ℂˣ) : ((wN m t : ℝ) : ℂ) * (LC t : ℂ) ^ (1 - m : ℂ) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e : (1 - ((k + 1 : ℕ) : ℂ)) = -(k : ℂ) := by push_cast; ring
  have p : ((LC t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zero_lt_LC t).ne'
  have w : ((wN (k + 1) t : ℝ) : ℂ) = (LC t : ℂ) ^ k := by simp [wN, LC]
  rw [e, Complex.cpow_neg, Complex.cpow_natCast, w, mul_inv_cancel₀ (pow_ne_zero _ p)]
variable {hm : 1 ≤ m} {Ω : Set (GL (Fin m) ℂ)} {Φ : GL (Fin m) ℂ → ℝ} {pp : GL (Fin m) ℂ → GL (Fin m) ℂ} (Z : CutoffCoordinates hm Ω Φ pp)
include Z
theorem Z_u {u} (h : UniT u) (g) : Φ (u * g) = Φ g := by
  have := (Z.inv u h 1 g).1
  rwa [aT_one, mul_one] at this
theorem Z_up {u} (h : UniT u) {g} (e : Φ g ≠ 0) : pp (u * g) = pp g := by
  have := (Z.inv u h 1 g).2 e
  rwa [aT_one, mul_one] at this
theorem Z_a (t g) : Φ (aT hm t * g) = Φ g := by
  have := (Z.inv 1 SymplecticTransfer.UniT.one t g).1
  rwa [one_mul] at this
theorem Z_ap (t) {g} (e : Φ g ≠ 0) : pp (aT hm t * g) = pp g := by
  have := (Z.inv 1 SymplecticTransfer.UniT.one t g).2 e
  rwa [one_mul] at this
omit Z in
def wt (Φ : GL (Fin m) ℂ → ℝ) (h : GL (Fin m) ℂ) : ℝ≥0 := Real.toNNReal (Φ h) * wN m (dG h)
theorem wt_m : Measurable (wt (m := m) Φ) :=
  ((continuous_real_toNNReal.comp Z.cont).mul (continuous_wN.comp continuous_dG)).measurable
theorem wt_ne {h} : wt Φ h ≠ 0 ↔ Φ h ≠ 0 := by
  have := Z.nn h
  simp only [wt, ne_eq, mul_eq_zero, modulusWeight_ne_zero, or_false, Real.toNNReal_eq_zero, not_le]
  exact ⟨fun a => a.ne', fun a => this.lt_of_ne' a⟩
theorem inv_int {μ ν : Measure (GL (Fin m) ℂ)} [μ.IsHaarMeasure] (q : L1.Q μ (lN m) ν) (t : ℂˣ) {F : ℂˣ × GL (Fin m) ℂ → ℝ≥0∞}
    (mF : Measurable F) : ∫⁻ g, wt Φ g * F (t * dG g, pp g) ∂ν = ∫⁻ g, wt Φ g * F (dG g, pp g) ∂ν := by
  have mw : Measurable fun g => (wt Φ g : ℝ≥0∞) := (wt_m Z).coe_nnreal_ennreal
  have md : Measurable (dG (m := m)) := continuous_dG.measurable
  have mp := Z.meas
  have e0 : ∀ x, ∀ u, UniT u → ∀ g, (wt Φ (u * g) : ℝ≥0∞) * F (x, pp (u * g)) = wt Φ g * F (x, pp g) := fun x u hu g => by
    by_cases h : Φ g = 0
    · have : Φ (u * g) = 0 := by rw [Z_u Z hu, h]
      simp [wt, this, h]
    · rw [Z_up Z hu h]; simp [wt, Z_u Z hu, map_mul, detHom_unipotent_eq_one hu]
  have e2 : ∀ g, (wt Φ (aT hm t * g) : ℝ≥0∞) * F (dG (aT hm t * g), pp (aT hm t * g)) =
      wN m t * ((wt Φ g : ℝ≥0∞) * F (t * dG g, pp g)) := fun g => by
    have d : dG (aT hm t * g) = t * dG g := by rw [map_mul]; exact congrArg (· * dG g) (aT_det hm t)
    rw [d]
    by_cases h : Φ g = 0
    · simp [wt, Z_a Z, h]
    · rw [Z_ap Z t h]; simp only [wt, Z_a Z, d, wN_map_mul, ENNReal.coe_mul]; ring
  have s := sec_left (N := UnipotentSubgroup m) isClosed_unipotentSubgroup q (τ := aT hm t) (c := wN m t) (fun φ hφ => lintegral_conj_aT_lN hm t φ hφ)
    (F := fun g => (wt Φ g : ℝ≥0∞) * F (dG g, pp g)) (mw.mul (mF.comp (md.prodMk mp)))
    (fun u hu g => by simp only [e0 _ u hu, map_mul, detHom_unipotent_eq_one hu, one_mul])
    (fun u hu g => by
      rw [e2, e2, map_mul dG u g, detHom_unipotent_eq_one hu, one_mul, e0 _ u hu])
  simp only [e2] at s
  have mm : Measurable fun g => (wt Φ g : ℝ≥0∞) * F (t * dG g, pp g) := mw.mul (mF.comp ((md.const_mul t).prodMk mp))
  rw [lintegral_const_mul _ mm] at s
  exact (ENNReal.mul_right_inj (by simpa using modulusWeight_ne_zero t) ENNReal.coe_ne_top).1 s
end RankinSelbergTheory.PoleAnalysis.PoleAnalysisTranslates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleAnalysisTranslates
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂ ArchimedeanWhittakerTheory.Jac
open SymplecticTransfer (UniT unitriangularSubgroup mem_unitriangularSubgroup)
variable {m : ℕ} {hm : 1 ≤ m} {Ω : Set (GL (Fin m) ℂ)} {Φ : GL (Fin m) ℂ → ℝ} {pp : GL (Fin m) ℂ → GL (Fin m) ℂ}
  {μ ν : Measure (GL (Fin m) ℂ)} (Z : CutoffCoordinates hm Ω Φ pp)
def q2 (pp : GL (Fin m) ℂ → GL (Fin m) ℂ) (h : GL (Fin m) ℂ) : ℂˣ × GL (Fin m) ℂ := (dG h, pp h)
def rho (ν : Measure (GL (Fin m) ℂ)) (Φ : GL (Fin m) ℂ → ℝ) (pp : GL (Fin m) ℂ → GL (Fin m) ℂ) : Measure (ℂˣ × GL (Fin m) ℂ) :=
  (ν.withDensity fun h => (wt Φ h : ℝ≥0∞)).map (q2 pp)
include Z
theorem q2_m : Measurable (q2 pp) := continuous_dG.measurable.prodMk Z.meas
theorem rho_lint {F : ℂˣ × GL (Fin m) ℂ → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ z, F z ∂(rho ν Φ pp) = ∫⁻ h, wt Φ h * F (dG h, pp h) ∂ν := by
  have mq : Measurable fun a => F (q2 pp a) := mF.comp (q2_m Z)
  rw [rho, lintegral_map mF (q2_m Z), lintegral_withDensity_eq_lintegral_mul _ (wt_m Z).coe_nnreal_ennreal mq]
  rfl
theorem rho_inv [μ.IsHaarMeasure] (q : L1.Q μ (lN m) ν) (t : ℂˣ) :
    Measure.map (fun z : ℂˣ × GL (Fin m) ℂ => (t * z.1, z.2)) (rho ν Φ pp) = rho ν Φ pp :=
  Measure.ext_of_lintegral _ fun F mF => by
    have mt : Measurable fun z : ℂˣ × GL (Fin m) ℂ => (t * z.1, z.2) := by fun_prop
    have mc : Measurable fun z : ℂˣ × GL (Fin m) ℂ => F (t * z.1, z.2) := mF.comp mt
    rw [lintegral_map mF mt, rho_lint Z mc, rho_lint Z mF]
    exact inv_int Z q t mF
theorem rho_set {P : Set (ℂˣ × GL (Fin m) ℂ)} (hP : MeasurableSet P) :
    rho ν Φ pp P = ∫⁻ h, wt Φ h * P.indicator 1 (dG h, pp h) ∂ν := by
  rw [← lintegral_indicator_one hP, rho_lint Z (measurable_one.indicator hP)]
theorem rho_fin [μ.IsHaarMeasure] (cΩ : IsCompact Ω) (q : L1.Q μ (lN m) ν) {C : Set ℂˣ} (hC : IsCompact C) :
    rho ν Φ pp (C ×ˢ univ) < ∞ := by
  obtain ⟨B, hB⟩ := cΩ.exists_bound_of_continuousOn Z.cont.continuousOn
  obtain ⟨B', hB'⟩ := hC.exists_bound_of_continuousOn (NNReal.continuous_coe.comp (continuous_wN (m := m))).continuousOn
  have cE : IsCompact ((aT hm '' C) * Ω) := (hC.image (aT_c hm)).mul cΩ
  have mS := (L1.sat_closed isClosed_unipotentSubgroup cE).measurableSet
  rw [rho_set Z (hC.measurableSet.prod MeasurableSet.univ)]
  refine (lintegral_mono (g := (L1.sat (UnipotentSubgroup m) ((aT hm '' C) * Ω)).indicator
    fun _ => ((B.toNNReal * B'.toNNReal : ℝ≥0) : ℝ≥0∞)) fun h => ?_).trans_lt ?_
  · by_cases c : dG h ∈ C
    · by_cases d : Φ h = 0
      · simp [wt, d]
      · obtain ⟨p1, u, hu, ee⟩ := Z.dec h d
        have hS : h ∈ L1.sat (UnipotentSubgroup m) ((aT hm '' C) * Ω) :=
          ⟨u, hu, aT hm (GeneralLinearGroup.det h) * pp h, Set.mul_mem_mul ⟨_, c, rfl⟩ p1, by rw [← mul_assoc]; exact ee⟩
        have k := (Z.inv u hu (GeneralLinearGroup.det h) (pp h)).1
        rw [← ee] at k
        rw [indicator_of_mem hS, indicator_of_mem (show (dG h, pp h) ∈ C ×ˢ univ from ⟨c, trivial⟩), Pi.one_apply, mul_one]
        refine ENNReal.coe_le_coe.2 (mul_le_mul' (Real.toNNReal_le_toNNReal ?_) (NNReal.le_toNNReal_of_coe_le ?_))
        · rw [k]; exact (le_abs_self _).trans (hB _ p1)
        · exact (le_abs_self _).trans (hB' _ c)
    · have : (dG h, pp h) ∉ C ×ˢ (univ : Set (GL (Fin m) ℂ)) := fun e => c e.1
      simp [this]
  · rw [lintegral_indicator_const mS]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (L1.sec_fin isClosed_unipotentSubgroup q cE)
theorem rho_pos [μ.IsHaarMeasure] (q : L1.Q μ (lN m) ν) : rho ν Φ pp univ ≠ 0 := fun z => by
  rw [rho_set Z MeasurableSet.univ] at z
  simp only [indicator_univ, Pi.one_apply, mul_one] at z
  rw [lintegral_eq_zero_iff (wt_m Z).coe_nnreal_ennreal] at z
  have hO := isOpen_ne_fun Z.cont (continuous_const (y := (0 : ℝ)))
  have P := L1.sec_pos (N := UnipotentSubgroup m) q hO ⟨1, Z.one⟩
  refine P.ne' (measure_mono_null (fun g hg => ?_) (ae_iff.1 z))
  obtain ⟨u, hu, ρ, hρ, rfl⟩ := hg
  have : Φ (u * ρ) ≠ 0 := by rw [Z_u Z hu]; exact hρ
  simpa using (wt_ne Z).2 this
theorem push_Z [μ.IsHaarMeasure] (cΩ : IsCompact Ω) (q : L1.Q μ (lN m) ν) :
    ∃ (μ' : Measure (GL (Fin m) ℂ)) (c : ℝ), IsProbabilityMeasure μ' ∧ μ' Ωᶜ = 0 ∧
    0 < c ∧ ∀ G : ℂˣ × GL (Fin m) ℂ → ℂ, Measurable G → ∫ h, (Φ h : ℂ) * G (GeneralLinearGroup.det h, pp h) ∂ν =
      c * ∫ z, (LC z.1 : ℂ) ^ (1 - m : ℂ) * G z ∂(ηC.prod μ') := by
  obtain ⟨μ₀, f0, e⟩ := split ηC (rho ν Φ pp) (rho_inv Z q) fun C hC => rho_fin Z cΩ q hC
  have M0 : μ₀ univ ≠ 0 := fun z => rho_pos Z q (by
    rw [← e, Measure.measure_univ_eq_zero.1 z, Measure.prod_zero]; rfl)
  have M1 : μ₀ univ ≠ ∞ := measure_ne_top _ _
  have ez : μ₀ = μ₀ univ • ((μ₀ univ)⁻¹ • μ₀) := by
    rw [smul_smul, ENNReal.mul_inv_cancel M0 M1, one_smul]
  refine ⟨(μ₀ univ)⁻¹ • μ₀, (μ₀ univ).toReal, ⟨?_⟩, ?_, ENNReal.toReal_pos M0 M1, fun G mG => ?_⟩
  · simp [ENNReal.inv_mul_cancel M0 M1]
  · have mO := cΩ.isClosed.measurableSet.compl
    have a : rho ν Φ pp (univ ×ˢ Ωᶜ) = 0 := by
      rw [rho_set Z (MeasurableSet.univ.prod mO)]
      refine (lintegral_congr fun h => ?_).trans lintegral_zero
      by_cases d : Φ h = 0
      · simp [wt, d]
      · have : (dG h, pp h) ∉ univ ×ˢ Ωᶜ := fun c => c.2 (Z.dec h d).1
        simp [this]
    rw [← e, Measure.prod_prod, mul_eq_zero] at a
    have := a.resolve_left (isOpen_univ.measure_pos ηC univ_nonempty).ne'
    simp [this]
  · have mK : Measurable fun z : ℂˣ × GL (Fin m) ℂ => (LC z.1 : ℂ) ^ (1 - m : ℂ) * G z :=
      ((continuous_ofReal_cpow_of_pos continuous_LC zero_lt_LC _).measurable.comp measurable_fst).mul mG
    have e1 : ∫ z, (LC z.1 : ℂ) ^ (1 - m : ℂ) * G z ∂(rho ν Φ pp) = ∫ h, (Φ h : ℂ) * G (GeneralLinearGroup.det h, pp h) ∂ν := by
      rw [rho, integral_map (q2_m Z).aemeasurable mK.aestronglyMeasurable,
        integral_withDensity_eq_integral_smul (wt_m Z) _]
      refine integral_congr_ae (.of_forall fun h => ?_)
      have r : ((wt Φ h : ℝ) : ℂ) = (Φ h : ℂ) * ((wN m (dG h) : ℝ) : ℂ) := by
        simp [wt, Real.coe_toNNReal _ (Z.nn h)]
      have l := wN_mul_LC_cpow_eq_one hm (dG h)
      show (wt Φ h) • ((LC (dG h) : ℂ) ^ (1 - m : ℂ) * G (dG h, pp h)) = _
      rw [NNReal.smul_def, Complex.real_smul, r]
      calc _ = (Φ h : ℂ) * (((wN m (dG h) : ℝ) : ℂ) * (LC (dG h) : ℂ) ^ (1 - m : ℂ)) * G (dG h, pp h) := by ring
        _ = _ := by rw [l, mul_one]; rfl
    rw [← e1, ← e]
    conv_lhs => rw [ez, Measure.prod_smul_right, integral_smul_measure]
    simp
end RankinSelbergTheory.PoleAnalysis.PoleAnalysisTranslates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleAnalysisTranslates
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂ ArchimedeanWhittakerTheory.Jac
open SymplecticTransfer (UniT unitriangularSubgroup mem_unitriangularSubgroup)
theorem existsUnipotentQuotientMeasure₂ : ExistsUnipotentQuotientMeasure := fun m hm => by
  obtain ⟨ν, s, q⟩ := ex_Q (m := m) Measure.haar
  exact ⟨ν, s, fun K _ _ _ => isSec_map_of_unimodularQuotient K q, fun C hC => L1.sec_fin isClosed_unipotentSubgroup q hC, fun O hO ne => L1.sec_pos q hO ne,
    fun Ω Φ pp cΩ Z => push_Z Z cΩ q⟩
theorem c1_mul {m : ℕ} (u : GL (Fin m) ℂ) : c1 true u * c1 false u = 1 := by
  simp [c1, ← Complex.exp_add]
theorem oth : LocalWhittakerIntegralProperty := by
  intro m hm ν S W z cW W1 hW
  have cL : Continuous fun h : GL (Fin m) ℂ => LC (GeneralLinearGroup.det h) := continuous_LC.comp continuous_dG
  have pL : ∀ h : GL (Fin m) ℂ, 0 < LC (GeneralLinearGroup.det h) := fun h => zero_lt_LC _
  have cp := fun s => continuous_ofReal_cpow_of_pos cL pL s
  obtain ⟨Ω, a, b, c⟩ := exists_compact_subset (x := (1 : GL (Fin m) ℂ)) (isOpen_lt (continuous_const (y := (0 : ℝ)))
    (Complex.continuous_re.comp (cW.mul (cp z)))) (by simp [LC, W1])
  refine ⟨Ω, mem_interior_iff_mem_nhds.1 b, fun f cf f1 hf hs => ?_⟩
  have cω : Continuous fun h => f h * W h := cf.mul cW
  have hN : ∀ (s : ℂ) u, UniT u → ∀ h, f (u * h) * W (u * h) * (LC (GeneralLinearGroup.det (u * h)) : ℂ) ^ s =
      f h * W h * (LC (GeneralLinearGroup.det h) : ℂ) ^ s := fun s u hu h => by
    have d : GeneralLinearGroup.det (u * h) = GeneralLinearGroup.det h := by
      rw [map_mul, show GeneralLinearGroup.det u = 1 from detHom_unipotent_eq_one hu, one_mul]
    rw [d, hf u hu, hW u hu]
    calc _ = (c1 true u * c1 false u) * (f h * W h) * (LC (GeneralLinearGroup.det h) : ℂ) ^ s := by ring
      _ = _ := by rw [c1_mul, one_mul]
  have cS : IsClosed (unipotentSaturation Ω) := L1.sat_closed isClosed_unipotentSubgroup a
  have mi : ∀ s : ℂ, MellinIntegrable ν (fun h => LC (GeneralLinearGroup.det h)) (fun h => f h * W h) s := fun s => by
    obtain ⟨B, hB⟩ := a.exists_bound_of_continuousOn (cω.mul (cp s)).continuousOn
    refine Integrable.mono' (g := (unipotentSaturation Ω).indicator fun _ => B) ((integrable_indicator_iff cS.measurableSet).2
      (integrableOn_const (S.fin Ω a).ne)) (cω.mul (cp s)).aestronglyMeasurable (.of_forall fun h => ?_)
    by_cases e : f h = 0
    · simp only [e, zero_mul, norm_zero]
      exact indicator_nonneg (fun _ hx => (norm_nonneg _).trans (hB 1 (interior_subset b))) _
    · obtain ⟨u, hu, ρ, hρ, rfl, -⟩ := hs h e
      rw [indicator_of_mem (show u * ρ ∈ unipotentSaturation Ω from ⟨u, hu, ρ, hρ, rfl⟩), hN s u hu]
      exact hB ρ hρ
  refine ⟨fun s => (differentiableOn_mellin_halfPlane cL pL cω.measurable (a := s.re - 1) fun σ _ => mi σ).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (sub_one_lt s.re)), fun zz => ?_⟩
  have pos : ∀ h, f h ≠ 0 → 0 < (f h * W h * (LC (GeneralLinearGroup.det h) : ℂ) ^ z).re := fun h e => by
    obtain ⟨u, hu, ρ, hρ, rfl, p⟩ := hs h e
    rw [hN z u hu, mul_assoc]
    have e' : f ρ ≠ 0 := fun y => e (by rw [hf u hu, y, mul_zero])
    obtain ⟨p1, p2⟩ := Complex.le_def.1 p
    rw [Complex.mul_re, ← p2, Complex.zero_im, zero_mul, sub_zero]
    exact mul_pos (p1.lt_of_ne fun y => e' (Complex.ext y.symm p2.symm)) (c hρ)
  have sub : unipotentSaturation {h | f h ≠ 0} ⊆ Function.support fun h => (f h * W h * (LC (GeneralLinearGroup.det h) : ℂ) ^ z).re := fun g hg => by
    obtain ⟨u, hu, ρ, hρ, rfl⟩ := hg
    have : f (u * ρ) ≠ 0 := by
      rw [hf u hu]
      exact mul_ne_zero (Complex.exp_ne_zero _) hρ
    exact (pos _ this).ne'
  have := (integral_pos_iff_support_of_nonneg (μ := ν)
    (f := fun h => (f h * W h * (LC (GeneralLinearGroup.det h) : ℂ) ^ z).re) (fun h => by
      by_cases y : f h = 0
      · simp [y]
      · exact (pos h y).le) (mi z).re).2 ((S.pos _ (isOpen_ne_fun cf (continuous_const (y := (0 : ℂ)))) ⟨1, by simp [f1]⟩).trans_le
        (measure_mono sub))
  rw [show (∫ h, (f h * W h * (LC (GeneralLinearGroup.det h) : ℂ) ^ z).re ∂ν) = _ from integral_re (mi z)] at this
  have zz' : ∫ h, f h * W h * (LC (GeneralLinearGroup.det h) : ℂ) ^ z ∂ν = 0 := zz
  simp [zz'] at this
theorem t4 : T4 := ⟨existsUnipotentQuotientMeasure₂, oth⟩
end RankinSelbergTheory.PoleAnalysis.PoleAnalysisTranslates
end
end
section
open Complex MeasureTheory Set Filter Topology Polynomial
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
open RankinSelbergTheory.ArchimedeanUnfolding₂ (LC ηC zero_lt_LC continuous_LC MellinIntegral MellinIntegrable)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
variable {ω : ℂˣ → ℂ}
def aR (q : ℂ[X]) (x : ℂ) (ω : ℂˣ → ℂ) (u : ℝ) : ℂ := A q x ω (ε₁ u)
theorem A_a (q x) (ω : ℂˣ → ℂ) (t) : A q x ω t = aR q x ω (φ t) := A_rad q x ω _ _ (by simp [φ_ε₁])
theorem a_cont (h : ContinuousRapidDecay ω) (q x) : Continuous (aR q x ω) := (A_cont h q x).comp ε₁_cont
theorem lap (h : ContinuousRapidDecay ω) (q x) {s : ℂ} (hs : 0 < s.re) : Integrable (fun u : ℝ => aR q x ω u * cexp (s * u)) ∧
    TwoSidedLaplaceTransform (aR q x ω) s = Tr q (x - s) * MellinIntegral ηC LC ω s := by
  obtain ⟨c, c0, P⟩ := push
  obtain ⟨f1, f2⟩ := fubini_mellin_convolution_eq_mul h q x hs
  simp only [A_a] at f1 f2
  have m : Measurable fun u : ℝ => aR q x ω u * cexp (s * u) := ((a_cont h q x).mul (by fun_prop)).measurable
  obtain ⟨p1, p2⟩ := P _ m
  obtain ⟨p3, -⟩ := P (fun u => e0 q x u * cexp (-s * u)) ((e0_cont q x).mul (by fun_prop)).measurable
  refine ⟨p2.1 f1, ?_⟩
  rw [p1, p3] at f2
  have e1 : ∫ u : ℝ, e0 q x u * cexp (-s * u) = Tr q (x - s) := by
    unfold Tr
    simp only [e0_mul, sub_eq_add_neg]
  have e2 : MellinIntegral ηC LC ω s = ∫ t, ω t * cexp (s * φ t) ∂ηC := by
    unfold MellinIntegral
    simp only [LC_cpow_eq_cexp]
  rw [e1] at f2
  rw [e2]
  have c1 : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  refine mul_left_cancel₀ c1 ?_
  rw [TwoSidedLaplaceTransform, f2]
  ring
theorem a_bd (h : ContinuousRapidDecay ω) (q x) (L : ℝ) : ∃ C, ∀ u : ℝ, 0 ≤ u → ‖aR q x ω u‖ ≤ C * Real.exp (L * u) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-2 * L)
  obtain ⟨C, hC⟩ := h.bdN N
  have i := (integrable_e0_mul_cexp q x (-((N : ℂ) / 2))).norm
  set I := ∫ r, ‖e0 q x (φ r) * cexp (-((N : ℂ) / 2) * φ r)‖ ∂ηC
  have I0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  refine ⟨|C| * I, fun u hu => ?_⟩
  have b := norm_integral_le_of_norm_le (f := fun r => e0 q x (φ r) * ω (ε₁ u * r)) (μ := ηC)
    (i.const_mul (|C| * Real.exp (-(N / 2) * u))) (Eventually.of_forall fun r => ?_)
  · rw [integral_const_mul] at b
    refine b.trans ?_
    have : Real.exp (-(N / 2) * u) ≤ Real.exp (L * u) := Real.exp_le_exp.2 (by nlinarith)
    calc _ ≤ |C| * Real.exp (L * u) * I := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (abs_nonneg _)) I0
      _ = _ := by ring
  · rw [norm_mul, norm_mul]
    have := hC (ε₁ u * r)
    rw [φ_mul, φ_ε₁] at this
    have n1 : ‖cexp (-((N : ℂ) / 2) * φ r)‖ = Real.exp (-(N / 2) * φ r) := by
      rw [Complex.norm_exp]; simp
    rw [n1]
    have e : Real.exp (-((N : ℝ) / 2) * (u + φ r)) = Real.exp (-(N / 2) * u) * Real.exp (-(N / 2) * φ r) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e] at this
    have l : ‖ω (ε₁ u * r)‖ ≤ |C| * (Real.exp (-(N / 2) * u) * Real.exp (-(N / 2) * φ r)) :=
      this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    calc _ ≤ ‖e0 q x (φ r)‖ * (|C| * (Real.exp (-(N / 2) * u) * Real.exp (-(N / 2) * φ r))) :=
          mul_le_mul_of_nonneg_left l (norm_nonneg _)
      _ = _ := by ring
theorem t3 : T3 := by
  intro ω x L wc wd pole hL
  have h : ContinuousRapidDecay ω := ⟨wc, wd⟩
  obtain ⟨p, G, Gd, Ge, Gx, Gev⟩ := pole (L + 2) (by linarith)
  obtain ⟨σ₀, hσ₀⟩ := ev_lR.1 Gev
  obtain ⟨q, hq⟩ := ex_poly x p
  obtain ⟨σ, s1, s2, s3, s4⟩ : ∃ σ : ℝ, σ₀ < σ ∧ 0 < σ ∧ x.re < σ ∧ -(L + 1) ≤ σ :=
    ⟨|σ₀| + |x.re| + |L + 1| + 1, by linarith [le_abs_self σ₀, abs_nonneg x.re, abs_nonneg (L + 1)],
      by linarith [abs_nonneg σ₀, abs_nonneg x.re, abs_nonneg (L + 1)], by linarith [le_abs_self x.re, abs_nonneg σ₀, abs_nonneg (L + 1)],
      by linarith [neg_abs_le (L + 1), abs_nonneg σ₀, abs_nonneg x.re]⟩
  obtain ⟨K, hK⟩ := strip (G := G) (x := x) (l := -(L + 2)) (a := -(L + 1)) (b := σ) Gd (by linarith) (by linarith)
    (Ge (-(L + 1)) σ (by linarith))
  set κ := G x with hκ
  set a := aR q x ω with ha
  let D : ℝ → ℂ := fun u => a u - κ / γ * (cexp (-x * u) * B0 u)
  have Dc : Continuous D := (a_cont h q x).sub (continuous_const.mul ((by fun_prop : Continuous fun u : ℝ => cexp (-x * u)).mul B0_cont))
  have tm : ∀ (s : ℂ) (u : ℝ), cexp (-x * u) * B0 u * cexp (s * u) = B0 u * cexp ((s - x) * u) := fun s u => by
    have : cexp ((s - x) * u) = cexp (-x * u) * cexp (s * u) := by rw [← Complex.exp_add]; congr 1; ring
    rw [this]; ring
  have dd : ∀ s : ℂ, 0 < s.re → x.re < s.re → Integrable (fun u : ℝ => D u * cexp (s * u)) ∧
      TwoSidedLaplaceTransform D s = TwoSidedLaplaceTransform a s - κ / γ * ∫ u : ℝ, B0 u * cexp ((s - x) * u) := fun s p1 p2 => by
    have i1 := (lap h q x p1).1
    have i2 : Integrable fun u : ℝ => B0 u * cexp ((s - x) * u) := B_int (by simpa using p2)
    have e : ∀ u : ℝ, D u * cexp (s * u) = a u * cexp (s * u) - κ / γ * (B0 u * cexp ((s - x) * u)) := fun u => by
      simp only [D]; rw [← tm]; ring
    constructor
    · simp only [e]
      exact i1.sub (i2.const_mul _)
    · unfold TwoSidedLaplaceTransform
      simp only [e]
      rw [integral_sub i1 (i2.const_mul _), integral_const_mul]
  have he : ∀ τ : ℝ, TwoSidedLaplaceTransform D (σ + τ * I) = (fun s => cexp ((s - x) ^ 2) * dslope G x s) (σ + τ * I) := fun τ => by
    set s : ℂ := σ + τ * I with hs
    have r : s.re = σ := by simp [hs]
    have p1 : 0 < s.re := by rw [r]; exact s2
    have p2 : x.re < s.re := by rw [r]; exact s3
    have ne : s ≠ x := fun e => by rw [e] at p2; exact lt_irrefl _ p2
    have ne' : s - x ≠ 0 := sub_ne_zero.2 ne
    have hw : 0 < (s - x).re := by simpa using p2
    rw [(dd s p1 p2).2, (lap h q x p1).2, hq]
    simp only
    rw [dslope_of_ne _ ne, slope_def_field]
    have b := B_lap hw
    have g := hσ₀ s (by rw [r]; exact s1)
    have gn := γ_ne
    set J := ∫ u : ℝ, B0 u * cexp ((s - x) * u)
    have hJ : J = γ * cexp ((s - x) ^ 2) / (s - x) := by
      rw [eq_div_iff ne']; linear_combination b
    rw [hJ, ← g]
    field_simp
    ring
  obtain ⟨Mb, hM⟩ := pw hK (by linarith) Dc (dd σ (by simpa using s2) (by simpa using s3)).1 he
  obtain ⟨Ck, hCk⟩ := norm_Bc_le_mul_exp (k := L + x.re) (by linarith)
  obtain ⟨Ca, hCa⟩ := a_bd h q x L
  have κ0 : κ ≠ 0 := Gx
  refine ⟨fun r => κ⁻¹ * e0 q x (φ r), ‖κ⁻¹‖ * |Mb| + ‖γ⁻¹‖ * |Ck| + ‖κ⁻¹‖ * |Ca| + 1,
    continuous_const.mul ((e0_cont q x).comp φ_cont), fun σ' => ?_, fun t => ?_⟩
  · refine ((integrable_e0_mul_cexp q x σ').norm.const_mul ‖κ⁻¹‖).congr (Eventually.of_forall fun t => ?_)
    simp only [norm_mul]
    have n1 : ‖cexp ((σ' : ℂ) * φ t)‖ = LC t ^ σ' := by
      rw [Complex.norm_exp, ← exp_phi_eq_LC, ← Real.exp_mul]
      congr 1
      simp [mul_comm]
    rw [n1]
    ring
  · set u := φ t with hu
    have e1 : ∫ r, κ⁻¹ * e0 q x (φ r) * ω (t * r) ∂ηC = κ⁻¹ * a u := by
      simp only [mul_assoc]
      rw [integral_const_mul]
      congr 1
      exact A_a q x ω t
    have e2 : (LC t : ℂ) ^ (-x) = cexp (-x * u) := LC_cpow_eq_cexp t _
    have e3 : LC t ^ L = Real.exp (L * u) := by
      rw [← exp_phi_eq_LC, ← Real.exp_mul, mul_comm]
    have n0 : ‖cexp (-x * u)‖ = Real.exp (-x.re * u) := by
      rw [Complex.norm_exp]; simp
    rw [e1, e2, e3]
    have P0 : 0 ≤ ‖κ⁻¹‖ := norm_nonneg _
    have P1 : 0 ≤ ‖γ⁻¹‖ := norm_nonneg _
    have E0 := Real.exp_pos (L * u)
    rcases le_or_gt u 0 with l | l
    · have E : κ⁻¹ * a u - cexp (-x * u) = κ⁻¹ * D u - γ⁻¹ * (cexp (-x * u) * IncompleteGaussianIntegral u) := by
        have := B_add u
        have gn := γ_ne
        have : B0 u = γ - IncompleteGaussianIntegral u := by rw [← this]; ring
        simp only [D]
        rw [this]
        field_simp
        ring
      rw [E]
      refine (norm_sub_le _ _).trans ?_
      have b1 : ‖κ⁻¹ * D u‖ ≤ ‖κ⁻¹‖ * |Mb| * Real.exp (L * u) := by
        rw [norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((hM u).trans ?_) P0
        exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (abs_nonneg _)
      have b2 : ‖γ⁻¹ * (cexp (-x * u) * IncompleteGaussianIntegral u)‖ ≤ ‖γ⁻¹‖ * |Ck| * Real.exp (L * u) := by
        rw [norm_mul, norm_mul, n0, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ P1
        calc _ ≤ Real.exp (-x.re * u) * (|Ck| * Real.exp ((L + x.re) * u)) :=
              mul_le_mul_of_nonneg_left ((hCk u).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)) (Real.exp_pos _).le
          _ = _ := by
              rw [mul_left_comm, ← Real.exp_add]
              congr 2
              ring
      have := mul_nonneg P0 (abs_nonneg Ca)
      nlinarith
    · refine (norm_sub_le _ _).trans ?_
      rw [n0, norm_mul]
      have b1 : ‖κ⁻¹‖ * ‖a u‖ ≤ ‖κ⁻¹‖ * |Ca| * Real.exp (L * u) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hCa u l.le).trans (mul_le_mul_of_nonneg_right (le_abs_self _) E0.le)) P0
      have b2 : Real.exp (-x.re * u) ≤ Real.exp (L * u) := Real.exp_le_exp.2 (by nlinarith)
      have c1 := mul_nonneg P0 (abs_nonneg Mb)
      have c2 := mul_nonneg P1 (abs_nonneg Ck)
      nlinarith
end RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
end
end
