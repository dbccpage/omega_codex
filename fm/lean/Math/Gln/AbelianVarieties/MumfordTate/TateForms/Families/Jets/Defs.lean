import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ThetaGrowth

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
def TowerJetSubring (X : Tow Φ K N) : Subring (BaseFunction Φ) := .closure (X.S ∪ Set.range fun (r : K) _ => r)
def LiesOverAndFixes (X : Tow Φ K N) (z : Φ.T) (φ : X.S →+* ℂ) : Prop := (∀ i, φ (X.y i) = Φ.y z i) ∧ ∀ f (r : ℂ), f.1 = (fun _ => r) → r ∈ K → φ f = r
def JGr (H : ℝ) (W : ℕ) (F : MvPowerSeries (Fin n) ℂ) : Prop := ∀ β : Fin n →₀ ℕ, β.degree ≤ W → ‖MvPowerSeries.coeff β F‖ ≤ H ^ (β.degree + 1)
def boxMultiIndex {e : Fin n → ℕ} (a : ∀ i, Fin (e i)) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => a i
end MumfordTateTateForms.LU
