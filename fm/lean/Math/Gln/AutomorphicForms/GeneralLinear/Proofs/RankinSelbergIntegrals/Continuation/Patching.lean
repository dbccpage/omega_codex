import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ContinuationPatching
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k]

theorem ag {S : Finset (Pl k)} {E : Pl k → ℂ → ℂ} {s₀ : ℂ} {σ₀ R1 R2 : ℝ} (h1 : 1 ≤ σ₀) (hs₀ : s₀.re = 1)
    (hR1 : σ₀ < R1) (hR2 : σ₀ < R2) {H1 H2 : ℂ → ℂ}
    (d1 : DifferentiableOn ℂ H1 {s | 0 < s.re ∧ ‖s‖ < R1}) (d2 : DifferentiableOn ℂ H2 {s | 0 < s.re ∧ ‖s‖ < R2})
    (p1 : ∀ s : ℂ, σ₀ < s.re → ‖s‖ < R1 → HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹) (H1 s / (s - s₀)))
    (p2 : ∀ s : ℂ, σ₀ < s.re → ‖s‖ < R2 → HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹) (H2 s / (s - s₀))) :
    ∀ s : ℂ, 0 < s.re → ‖s‖ < min R1 R2 → H1 s = H2 s := by
  intro s hs hsn
  have hr : σ₀ < min R1 R2 := lt_min hR1 hR2
  have hUo : IsOpen ({s : ℂ | 0 < s.re} ∩ Metric.ball 0 (min R1 R2)) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hUc : IsPreconnected ({s : ℂ | 0 < s.re} ∩ Metric.ball 0 (min R1 R2)) :=
    ((convex_halfSpace_re_gt 0).inter (convex_ball 0 _)).isPreconnected
  have a1 := (d1.mono fun z hz => ⟨hz.1, (mem_ball_zero_iff.1 hz.2).trans_le (min_le_left _ _)⟩).analyticOnNhd hUo
  have a2 := (d2.mono fun z hz => ⟨hz.1, (mem_ball_zero_iff.1 hz.2).trans_le (min_le_right _ _)⟩).analyticOnNhd hUo
  have hz₀re : (((σ₀ + min R1 R2) / 2 : ℝ) : ℂ).re = (σ₀ + min R1 R2) / 2 := Complex.ofReal_re _
  have hz₀n : ‖(((σ₀ + min R1 R2) / 2 : ℝ) : ℂ)‖ = (σ₀ + min R1 R2) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hz₀U : (((σ₀ + min R1 R2) / 2 : ℝ) : ℂ) ∈ {s : ℂ | 0 < s.re} ∩ Metric.ball 0 (min R1 R2) :=
    ⟨(show (0 : ℝ) < (((σ₀ + min R1 R2) / 2 : ℝ) : ℂ).re by rw [hz₀re]; linarith), mem_ball_zero_iff.2 (show ‖(((σ₀ + min R1 R2) / 2 : ℝ) : ℂ)‖ < min R1 R2 by rw [hz₀n]; linarith)⟩
  have hV : {s : ℂ | σ₀ < s.re ∧ ‖s‖ < min R1 R2} ∈ 𝓝 (((σ₀ + min R1 R2) / 2 : ℝ) : ℂ) :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
      ⟨(show σ₀ < (((σ₀ + min R1 R2) / 2 : ℝ) : ℂ).re by rw [hz₀re]; linarith), (show ‖(((σ₀ + min R1 R2) / 2 : ℝ) : ℂ)‖ < min R1 R2 by rw [hz₀n]; linarith)⟩
  have heq : H1 =ᶠ[𝓝 (((σ₀ + min R1 R2) / 2 : ℝ) : ℂ)] H2 := Filter.mem_of_superset hV fun z hz => by
    have hne : z - s₀ ≠ 0 := fun h => by
      have := congrArg Complex.re h
      rw [Complex.sub_re, Complex.zero_re, hs₀] at this
      linarith [hz.1]
    have q := (p1 z hz.1 (hz.2.trans_le (min_le_left _ _))).unique (p2 z hz.1 (hz.2.trans_le (min_le_right _ _)))
    exact (div_left_inj' hne).1 q
  exact a1.eqOn_of_preconnected_of_eventuallyEq a2 hUc hz₀U heq ⟨hs, mem_ball_zero_iff.2 hsn⟩

theorem main : St_patch := by
  intro k _ _ S E s₀ σ₀ P hs₀ hσ hG
  have hR : ∀ s : ℂ, 1 < ‖s‖ + σ₀ + 2 := fun s => by linarith [norm_nonneg s]
  have hG' : ∀ s : ℂ, ∃ (B : ℝ) (H : ℂ → ℂ), DifferentiableOn ℂ H {z | 0 < z.re ∧ ‖z‖ < ‖s‖ + σ₀ + 2} ∧
      (∀ z : ℂ, 1 / (‖s‖ + σ₀ + 2) < z.re → ‖z‖ < ‖s‖ + σ₀ + 2 → ‖H z‖ ≤ B) ∧
      (∀ z : ℂ, σ₀ < z.re → ‖z‖ < ‖s‖ + σ₀ + 2 → HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 z))⁻¹) (H z / (z - s₀))) ∧
      (‖s₀‖ < ‖s‖ + σ₀ + 2 → H s₀ ≠ 0 → P) := fun s => hG _ (hR s)
  choose B Hc hd hb hp hP using hG'
  have key : ∀ (z : ℂ) (R : ℝ) (H' : ℂ → ℂ), 0 < z.re → σ₀ < R → ‖z‖ < R →
      DifferentiableOn ℂ H' {s | 0 < s.re ∧ ‖s‖ < R} →
      (∀ s : ℂ, σ₀ < s.re → ‖s‖ < R → HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹) (H' s / (s - s₀))) →
      Hc z z = H' z := fun z R H' hz hRσ hzR d p =>
    ag hσ hs₀ (by linarith [norm_nonneg z]) hRσ (hd z) d (hp z) p z hz (lt_min (by linarith) hzR)
  refine ⟨fun s => Hc s s, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : 0 < s.re := hs
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ ‖z‖ < ‖s‖ + σ₀ + 2} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
    have hmem : s ∈ {z : ℂ | 0 < z.re ∧ ‖z‖ < ‖s‖ + σ₀ + 2} := ⟨hs', by linarith⟩
    refine (((hd s).differentiableAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.mem_of_superset (hopen.mem_nhds hmem) fun z hz =>
      key z _ (Hc s) hz.1 (by linarith [norm_nonneg s]) hz.2 (hd s) (hp s)
  · intro s hs
    exact hp s s hs (by linarith [norm_nonneg s])
  · intro h
    exact hP s₀ (by linarith [norm_nonneg s₀]) h
  · intro R B' hRσ hgood s hs1 hs2
    obtain ⟨H', d', b', p', -⟩ := hgood
    have hre : 0 < s.re := lt_trans (one_div_pos.2 (by linarith)) hs1
    show ‖Hc s s‖ ≤ B'
    rw [key s R H' hre hRσ hs2 d' p']
    exact b' s hs1 hs2

end GeneralLinearForms.Proofs₂.ContinuationPatching
