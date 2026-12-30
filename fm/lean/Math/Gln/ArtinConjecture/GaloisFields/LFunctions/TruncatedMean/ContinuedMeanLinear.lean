import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncatedMean.MeanLinear
import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCutContour
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

theorem reg_open (ϑ σ : ℝ) {m m' : ℕ} : IsOpen {z : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ σ z} := by
  have he : {z : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ σ z} =
      (⋂ a, {z : (Fin m → ℂ) × (Fin m' → ℂ) | |(z.1 a).re - σ| < ϑ / 8}) ∩
        ⋂ j, {z : (Fin m → ℂ) × (Fin m' → ℂ) | -σ - ϑ / 8 < (z.2 j).re} := by
    ext z; simp only [Reg, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [he]
  refine IsOpen.inter (isOpen_iInter_of_finite fun a => ?_) (isOpen_iInter_of_finite fun j => ?_)
  · exact isOpen_lt (continuous_abs.comp ((continuous_re.comp ((continuous_apply a).comp continuous_fst)).sub
      continuous_const)) continuous_const
  · exact isOpen_lt continuous_const (continuous_re.comp ((continuous_apply j).comp continuous_snd))

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

theorem isMean_unique {ϑ : ℝ} {f : W.K → ℂ} {m m' : ℕ} {π : Fin m → B.Form} {ρ : Fin m' → B.Form}
    {G₁ G₂ : (Fin m → ℂ) × (Fin m' → ℂ) → ℂ} (h₁ : IsMean W ϑ i f π ρ G₁) (h₂ : IsMean W ϑ i f π ρ G₂)
    {σ : ℝ} (hσ : 0 ≤ σ) {z : (Fin m → ℂ) × (Fin m' → ℂ)} (hz : Reg ϑ σ z) : G₁ z = G₂ z := by
  rcases hσ.eq_or_lt with h0 | hpos
  · subst h0; rw [h₁.2 z hz, h₂.2 z hz]
  let P : ℂ → (Fin m → ℂ) × (Fin m' → ℂ) := fun w => (fun a => z.1 a - w, fun j => z.2 j + w)
  have hPd : Differentiable ℂ P :=
    (differentiable_pi.2 fun a => (differentiable_const _).sub differentiable_id).prodMk
      (differentiable_pi.2 fun j => (differentiable_const _).add differentiable_id)
  have hPc : Continuous P := hPd.continuous
  let V : Set ℂ := {w | -1 < w.re ∧ w.re < σ}
  have hVo : IsOpen V := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hVc : Convex ℝ V := (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt σ)
  have hmaps : Set.MapsTo P V {z : (Fin m → ℂ) × (Fin m' → ℂ) | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z} := by
    intro w hw
    refine ⟨σ - w.re, by linarith [hw.2], fun a => ?_, fun j => ?_⟩
    · have := hz.1 a
      simp only [P, sub_re]
      rwa [show (z.1 a).re - w.re - (σ - w.re) = (z.1 a).re - σ by ring]
    · have := hz.2 j
      simp only [P, add_re]
      linarith
  let φ : ℂ → ℂ := fun w => G₁ (P w) - G₂ (P w)
  have hφd : DifferentiableOn ℂ φ V :=
    (h₁.1.comp hPd.differentiableOn hmaps).sub (h₂.1.comp hPd.differentiableOn hmaps)
  have hφa : AnalyticOnNhd ℂ φ V := hφd.analyticOnNhd hVo
  have hPσ : Reg ϑ 0 (P σ) := by
    refine ⟨fun a => ?_, fun j => ?_⟩
    · have := hz.1 a
      simp only [P, sub_re, ofReal_re, sub_zero]
      exact this
    · have := hz.2 j
      simp only [P, add_re, ofReal_re]
      linarith
  have hO : IsOpen (P ⁻¹' {z | Reg ϑ 0 z}) := (reg_open ϑ 0).preimage hPc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO (σ : ℂ) hPσ
  have hmin : 0 < min ε σ := lt_min hε hpos
  set w₀ : ℂ := ((σ - min ε σ / 2 : ℝ) : ℂ) with hw₀def
  have hw₀ : w₀ ∈ Metric.ball (σ : ℂ) ε := by
    rw [Metric.mem_ball, dist_eq_norm, hw₀def, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    rw [show σ - min ε σ / 2 - σ = -(min ε σ / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith [min_le_left ε σ]
  have hw₀V : w₀ ∈ V := by
    simp only [V, Set.mem_setOf_eq, hw₀def, ofReal_re]
    constructor <;> linarith [min_le_right ε σ]
  have hev : φ =ᶠ[𝓝 w₀] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw₀] with w hw
    have hr : Reg ϑ 0 (P w) := hball hw
    simp only [φ, Pi.zero_apply]
    rw [h₁.2 _ hr, h₂.2 _ hr, sub_self]
  have h0V : (0 : ℂ) ∈ V := by
    simp only [V, Set.mem_setOf_eq, zero_re]
    constructor <;> linarith
  have := hφa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hVc.isPreconnected hw₀V hev h0V
  have hP0 : P 0 = z := by
    simp only [P, sub_zero, add_zero]
  simp only [φ, Pi.zero_apply, hP0, sub_eq_zero] at this
  exact this

theorem isMean_sum {ϑ : ℝ} {m m' : ℕ} {π : Fin m → B.Form} {ρ : Fin m' → B.Form} {ι : Type} (s : Finset ι)
    (c : ι → ℂ) (φ : ι → W.K → ℂ) (G : ι → (Fin m → ℂ) × (Fin m' → ℂ) → ℂ)
    (hG : ∀ k ∈ s, IsMean W ϑ i (φ k) π ρ (G k))
    (hlin : ∀ z, Reg ϑ 0 z →
      W.placewiseMean i (∑ k ∈ s, c k • φ k) (∑ j, sh (W.dat (ρ j)) (z.2 j) - ∑ a, sh (W.dat (π a)) (z.1 a)) =
        ∑ k ∈ s, c k * W.placewiseMean i (φ k) (∑ j, sh (W.dat (ρ j)) (z.2 j) - ∑ a, sh (W.dat (π a)) (z.1 a))) :
    IsMean W ϑ i (∑ k ∈ s, c k • φ k) π ρ (fun z => ∑ k ∈ s, c k * G k z) := by
  refine ⟨?_, fun z hz => ?_⟩
  · exact DifferentiableOn.fun_sum fun k hk => (hG k hk).1.const_mul (c k)
  · rw [hlin z hz]
    exact Finset.sum_congr rfl fun k hk => by rw [(hG k hk).2 z hz]

theorem continuedMean_sum_smul {ϑ : ℝ} {m : ℕ} (π : Fin m → B.Form) {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (φ : ι → W.K → ℂ) (hex : ∀ k ∈ s, ∃ G, IsMean W ϑ i (φ k) π (fun a => B.star (π a)) G)
    (hlin : ∀ z : (Fin m → ℂ) × (Fin m → ℂ), Reg ϑ 0 z →
      W.placewiseMean i (∑ k ∈ s, c k • φ k) (∑ j, sh (W.dat (B.star (π j))) (z.2 j) - ∑ a, sh (W.dat (π a)) (z.1 a)) =
        ∑ k ∈ s, c k * W.placewiseMean i (φ k)
          (∑ j, sh (W.dat (B.star (π j))) (z.2 j) - ∑ a, sh (W.dat (π a)) (z.1 a)))
    (u : Fin m → ℂ) {σ : ℝ} (hσ : 0 ≤ σ) (hreg : Reg ϑ σ (u, -u)) :
    ContinuedMean W ϑ i (∑ k ∈ s, c k • φ k) π u = ∑ k ∈ s, c k * ContinuedMean W ϑ i (φ k) π u := by
  let Gf : ι → (Fin m → ℂ) × (Fin m → ℂ) → ℂ := fun k =>
    if h : ∃ G, IsMean W ϑ i (φ k) π (fun a => B.star (π a)) G then h.choose else 0
  have hG : ∀ k ∈ s, IsMean W ϑ i (φ k) π (fun a => B.star (π a)) (Gf k) := fun k hk => by
    simp only [Gf, dif_pos (hex k hk)]
    exact (hex k hk).choose_spec
  have hS := isMean_sum W i s c φ Gf hG hlin
  have hE : ∃ G, IsMean W ϑ i (∑ k ∈ s, c k • φ k) π (fun a => B.star (π a)) G := ⟨_, hS⟩
  rw [ContinuedMean, dif_pos hE, isMean_unique W i hE.choose_spec hS hσ hreg]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ContinuedMean, dif_pos (hex k hk)]
  simp only [Gf, dif_pos (hex k hk)]

end ArtinGaloisProofs.MeanCutContour
