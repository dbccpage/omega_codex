import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineData.Defs
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem modelCondition_of_hypotheses (h1 : ProductPowerUnitFactorisation) (h2 : ProductPowerIdealGenerators) : ExponentialIdealsStatement := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' a ε E W n T α w hA hH
  obtain ⟨N, ν, γ, β, u₁, u₂, v₁, v₂, a₁, a₂, hN, hv₁, hv₂, hγ, hβ, hβ', hγu, hk, hγe, ha₁, ha₂, ha⟩ :=
    h1 l f r r' k ρ R Ω κ P b S S' a ε E W n T α w hA hH
  obtain ⟨d, d', t₁, t₂, y₁, y₂, ht₁, ht₂, hid, hpt⟩ := h2 l f r r' k ρ R Ω κ P b S S' a ε E W n T α w hA hH N hN
  refine ⟨N, d, d', t₁, t₂, u₁, u₂, ν, hN, ⟨Ld_of_unitPart_of_generatorPart W.C hv₁ ht₁, Ld_of_unitPart_of_generatorPart W.C hv₂ ht₂, γ, β, hγ, hβ, hβ', hγu, fun s => ?_, hk⟩,
    fun j z hz => hpt ν u₂ v₂ hv₂ j z hz⟩
  rw [hid s, hγe]
  constructor
  · intro h i
    have := W.C.A.mul_mem (h i) ha₁
    convert this using 1
    ring
  · intro h i
    have := W.C.A.mul_mem (h i) ha₂
    have e : s * (∏ i, α i) ^ N * t₁ i = s * ((∏ i, α i) ^ N * a₁) * t₁ i * a₂ := by
      rw [show s * ((∏ i, α i) ^ N * a₁) * t₁ i * a₂ = s * (∏ i, α i) ^ N * t₁ i * (a₁ * a₂) by ring, ha, mul_one]
    rw [e]; exact this
end PadicSections.G.LocalCurveModels.Q
