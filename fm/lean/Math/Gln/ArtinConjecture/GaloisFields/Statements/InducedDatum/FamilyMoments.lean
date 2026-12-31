import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.FamilyMoments
open ArtinGalois.Pair ArtinGalois.InducedDatumApproximation
def WtE : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k], FieldTowers.BaseField' k →
  ∀ (Δ : Dat k) (ϑ β : ℝ) (A : ℕ), 0 < β → 8 * β ≤ ϑ → Bd ϑ Δ → (Summable fun p => ‖term Δ Δ (-(8 * β : ℝ)) p‖) → 1 ≤ A →
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ g₀ : ℕ, ∀ Tw : FieldTowers.Tower2 k, Tw.N = N → g₀ ≤ Tw.Gap → ∀ δ : ℝ, 0 < δ → ∃ C c : ℝ, 0 < c ∧
    ∀ (s : Finset (PS Tw.toTower)) (b : PS Tw.toTower → ℂ) (M η : ℝ), (∀ p ∈ s, 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 = M) →
    (∃ p ∈ s, b p ≠ 0) → 0 < η → ∃ c' : ℝ, 0 < c' ∧ ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ 𝒢 : Finset Tw.Dat,
      (𝒢 : Set Tw.Dat) ⊆ Tw.Floor e → δ * Vol Tw e ≤ 𝒢.card → ∃ m : Tw.Dat → ℝ, (∀ t, 0 ≤ m t) ∧ c ≤ ∑ t ∈ 𝒢, m t ∧
        (∀ u : ℂ, u.re = -β → ∑ t ∈ 𝒢, m t * ‖hp Tw.toTower Δ 0 (Tw.X e ^ ((A : ℝ) / 2)) t u‖ ^ 2 ≤ C) ∧
        ∀ z : ℂ, ∑ t ∈ 𝒢 with ‖∑ p ∈ s, b p * ps (t p.1) p.2 - z‖ ≤ c', m t ≤ η
def NMoments : Prop := WtE → Moments
end ArtinGalois.FamilyMoments
