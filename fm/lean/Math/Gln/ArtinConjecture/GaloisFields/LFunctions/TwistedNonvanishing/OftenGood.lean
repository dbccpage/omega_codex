import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.PrimeRankDefs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.TwistedNonvanishingTowers₂
open DworkFamily.St ArtinGalois.FieldTowers

variable {k : Fld} [NumberField k] [IsCMField k]

def OftenGood' (Sig : Finset (RamanujanSelberg.Pl k)) (φd : ArtinGalois.Pair.Dat k) (C₀ d : ℕ) : Prop :=
  ∀ N₀ : ℕ, ∃ N ≥ N₀, N.Prime ∧ ∀ g₀ : ℕ, ∃ Tw : Tower2 k, Tw.N = N ∧ g₀ ≤ Tw.Gap ∧ ∃ c : GoodnessConstants, c.C₀ = C₀ ∧ c.d = d ∧
    ∃ δ > (0 : ℝ), ∃ x₀ : ℝ, ∀ x ≥ x₀, ∃ e : ℕ, x ≤ e ∧ (e : ℝ) ≤ 2 * x ∧
      δ * Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) ≤ {t ∈ Tw.Floor e | Good Tw.toTower Sig φd c e t}.ncard

def TowerMembersOftenGood : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∃ c : GoodnessConstants, c.C₀ = T.d * Module.finrank ℚ k ∧ c.d = T.d ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t ∈ Tw.Floor e,
    WeakBCDat (hS.le1.trans hS.le2) t → (∀ (M : Fld) [NumberField M] (hM : k ≤ M), ALayer k' L M → WeakBCDat hM t) →
      Good Tw.toTower T.Sig T.φd c e t

def InducedOftenGoodPrimeRank : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K), BaseField' k → H' k k' L K (hS.le1.trans hS.le2) → ∀ T : Twist k k' L K hS,
    OftenGood' T.Sig T.φd (T.d * Module.finrank ℚ k) T.d

def GoodEnlarge' : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k) (Sig Sig' : Finset (RamanujanSelberg.Pl k)) (c : GoodnessConstants),
  T.Sig ⊆ Sig → Sig ⊆ Sig' → (∀ v ∈ Sig', ∀ v', UnitaryTraceFormula.IsConjugatePlace v v' → v' ∈ Sig') →
  ∃ c' : GoodnessConstants, c'.C₀ = c.C₀ ∧ c'.d = c.d ∧ ∀ e, ∀ t ∈ Tw.Floor e, Good Tw.toTower Sig T.φd c e t →
    Good Tw.toTower Sig' T.φd c' e t
end ArtinGalois.TwistedNonvanishingTowers₂
