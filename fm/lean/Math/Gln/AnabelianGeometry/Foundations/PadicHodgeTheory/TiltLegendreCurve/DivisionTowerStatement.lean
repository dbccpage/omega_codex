import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.TiltOfIsometryStatement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def DivisionTowerUniqueness : Prop := ∀ (l : ℕ) [Fact l.Prime] (κ B : Type) [Field κ] [NormedField B] [Algebra κ B] (a : κ)
    (ε : ℤˣ) (ρ : ℝ), l ≠ 2 → CharP κ l → IsCompleteUltrametricRing B → IsAlgClosed B → IsSupersingularParameter l ε a → 0 < ρ → ρ < 1 →
  ∀ y y' : ℕ → Pt (algebraMap κ B a), y ∈ CompatibleDivisionSequences l _ → y' ∈ CompatibleDivisionSequences l _ → (∀ n, y n ∈ NearOriginSubgroup _ 1) → (∀ n, y' n ∈ NearOriginSubgroup _ 1) →
    (∀ n, ‖tc (y n) - tc (y' n)‖ ≤ ρ) → y = y'

end PadicSections.G.LocalCurveModels
