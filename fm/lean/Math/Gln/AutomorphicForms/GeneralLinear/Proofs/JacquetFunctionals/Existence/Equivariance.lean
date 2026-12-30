import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalType
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : InducedSpaceStability → ExponentListShiftRules → St_flat → JacquetFunctionals.St_hs → JacquetFunctionalDecay → FirstRowIntegralWhittakerType → WhittakerTypeOfLieType → ExtendedFunctionalBounded → ExtendedFunctionalEntire → ExtendedFunctionalWhittakerType := by
  intro hk1d hlst hflat hhs hJb hJp hode hXcts hXhol 𝕜 _ _ _ μ n c ι _ w k p l l' hSD hc hS hl hX L f hf y hy
  set v : Fin (n + 1) → ℂ := Pi.single (Fin.last n) (-1) with hv
  obtain ⟨F, hHS, hF0, hFII, -⟩ := hflat 𝕜 (n + 1) L v f hf
  have hHSy : HS fun s x => F s (x * y) := (hhs 𝕜 (n + 1) F F (fun _ => 0) hHS hHS (differentiable_const _)).2.2.2.1 y
  have htranslateMemInduced : ∀ s, (fun x => F s (x * y)) ∈ NormalisedPrincipalSeries (n := n + 1) (auxiliaryItem₄ L (s • v)) := fun s => (hk1d 𝕜 (n + 1) _ (F s) (F s) (hFII s) (hFII s)).2.2.2.2 y
  have hh := hXhol 𝕜 μ n c ι w k p l l' hSD hc hS hl hX L v
  set φ : ℂ → ℂ := fun s => l' (auxiliaryItem₄ L (s • v)) (fun x => F s (x * y)) - ek (c * sup 0 y) * l' (auxiliaryItem₄ L (s • v)) (F s) with hφ
  have hd : Differentiable ℂ φ := (hh _ hHSy.1 htranslateMemInduced).sub ((hh F hHS.1 hFII).const_mul _)
  obtain ⟨N, C, a₀, hG⟩ := hJb 𝕜 μ n c l hl L 0 (DegreeMulRankAddOne 𝕜 n)
  have hGd : Gd l L 0 a₀ := ⟨N, C, hG⟩
  have hfar : ∀ s : ℂ, (L.getD n 0).2.re + a₀ ≤ s.re → φ s = 0 := by
    intro s hs
    set M := auxiliaryItem₄ L (s • v) with hM
    have hget := (hlst (n + 1) L (s • v) 0 0 0).2.1
    have hNr : IsNearExponentList n L 0 M := by
      intro i hi
      have := hget ⟨i, by omega⟩
      simp only at this
      rw [this]
      have hne : (⟨i, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
        intro e; have := congrArg Fin.val e; simp at this; omega
      simp [hv, hne]
    have hlast := hget (Fin.last n)
    simp only [Fin.val_last] at hlast
    have hre : (M.getD n 0).2.re = (L.getD n 0).2.re - s.re := by
      rw [hlast]
      have hv1 : (s • v) (Fin.last n) = -s := by simp [hv]
      show ((L.getD n 0).2 + (s • v) (Fin.last n)).re = _
      rw [hv1]
      simp only [Complex.add_re, Complex.neg_re]; ring
    have hJJ : ∀ g ∈ NormalisedPrincipalSeries (n := n + 1) M, l' M g = FirstRowIntegral μ c (l M) g := by
      intro g hg
      exact hX.2 L 0 a₀ hGd M hNr 0 (by rw [hre]; simp only [Nat.cast_zero, zero_div]; linarith) g hg
    have hII0 : ∀ (m : ℕ) (X : List CharacterEntry), NormalisedPrincipalSeries (𝕜 := 𝕜) (n := m) (auxiliaryItem₄ X (0 : Fin m → ℂ)) = NormalisedPrincipalSeries X := by
      intro m X
      refine (hlst m X 0 0 0 0).2.2.2.2.2.2 𝕜 _ fun i hi => ?_
      have := (hlst m X 0 0 0 0).2.1 ⟨i, hi⟩
      simp only [Pi.zero_apply, add_zero] at this
      exact this
    have hCl : Ctk (NormalisedPrincipalSeries (n := n) M) (l M) := by
      obtain ⟨N, C, h⟩ := hl.cts M 0
      refine ⟨N, C, fun f hf B hB => ?_⟩
      have := h 0 (by simp) f (by rw [hII0]; exact hf) B hB
      rwa [← hl.nrm M] at this
    have hCl' : Ctk (NormalisedPrincipalSeries (n := n + 1) M) (l' M) := by
      obtain ⟨N, C, h⟩ := hXcts 𝕜 μ n c ι w k p l l' hSD hc hS hl hX M 0
      refine ⟨N, C, fun f hf B hB => ?_⟩
      have := h 0 (by simp) f (by rw [hII0]; exact hf) B hB
      rwa [← hX.1 M] at this
    have hDc : HasRestrictionDecay (l M) (NormalisedPrincipalSeries (n := n + 1) M) (DegreeMulRankAddOne 𝕜 n) := ⟨N, C, fun g hg B hB x => hG M hNr (by rw [hre]; linarith) g hg B hB x⟩
    have hTp := hode 𝕜 (n + 1) c M (l' M) hCl' (hJp 𝕜 μ n c M (l M) hSD hCl (hl.typ M) hDc (l' M) hJJ)
    simp only [hφ]
    rw [hTp (F s) (hFII s) y hy, sub_self]
  have hA : AnalyticOnNhd ℂ φ Set.univ := hd.differentiableOn.analyticOnNhd isOpen_univ
  have hA0 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ := fun _ _ => analyticAt_const
  set σ : ℝ := (L.getD n 0).2.re + a₀ with hσ
  have hev : φ =ᶠ[𝓝 ((σ + 1 : ℝ) : ℂ)] fun _ => 0 := by
    have hO : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hO.mem_nhds (by simp : ((σ + 1 : ℝ) : ℂ) ∈ {s : ℂ | σ < s.re})] with s hs
    have hs' : σ < s.re := hs
    exact hfar s hs'.le
  have h0 := hA.eqOn_of_preconnected_of_eventuallyEq hA0 isPreconnected_univ (Set.mem_univ _) hev (Set.mem_univ (0 : ℂ))
  simp only [hφ, zero_smul, hF0] at h0
  rw [← hX.1 L] at h0
  exact sub_eq_zero.mp h0

end GeneralLinearForms.Proofs₂.JacquetFunctionalType
