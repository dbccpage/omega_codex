import Gln.Functoriality.SmallRank.LFunctions.TateThesis.TwoVariableEquation
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
open MeasureTheory Complex Filter Set SchwartzMap Topology Matrix
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open scoped Real FourierTransform
noncomputable section
namespace BaseChangeAndInduction
open Pc
theorem psc : PSC := by
  intro l₁ l₂ u₁ u₂ α ω h1 h2 h3 hω
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  have hu : |u₁.re| < 1 / 2 := lt_of_le_of_lt h1 h3
  have hη : |(u₂ - u₁).re| < 1 := by
    rw [sub_re]; exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨Set.range (Wf l₁ l₂ u₁ u₂), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨Φ, rfl⟩ g
      exact ⟨_, (Wf_rt l₁ l₂ u₁ u₂ Φ g).symm⟩
    · rintro _ ⟨Φ, rfl⟩
      exact Wf_cont l₁ l₂ u₁ u₂ hη Φ
    · rintro _ ⟨Φ, rfl⟩ x g
      rw [Wf_n, dk2]
      congr 1
    · rintro _ ⟨Φ, rfl⟩ z g
      rw [Wf_s, hω z]
    · obtain ⟨Φ, hΦ⟩ := exists_ne l₁ l₂ u₁ u₂
      exact ⟨_, ⟨Φ, rfl⟩, hΦ⟩
    · rintro _ ⟨Φ, rfl⟩
      exact ⟨2, Wf_bd l₁ l₂ u₁ u₂ hu hη Φ⟩
    · rintro _ ⟨Φ, rfl⟩ σ hσ
      exact Wf_int l₁ l₂ u₁ u₂ hσ h1 h2 Φ
  · rintro l t _ ⟨Φ, rfl⟩ s s1 s2
    exact whittaker_zeta_functional_equation l₁ l₂ u₁ u₂ h1 h2 l t Φ s1 s2
theorem tateLocC {f : ℂ → ℂ} (hf : TC f) (hf' : TC (FT f)) (l : ℤ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    TT (-l) (1 - w) (FT f) = (gC l 0 w / 2) * TT l w f := tate hf hf' l h0 h1
theorem tateLocR {f : ℝ → ℂ} (hf : TCR f) (hf' : TCR (FTR f)) (e : ℕ) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    TTR e (1 - w) (FTR f) = gR e 0 w * TTR e w f := tate_integral_gaussian_real_fe hf hf' e h0 h1
end BaseChangeAndInduction
