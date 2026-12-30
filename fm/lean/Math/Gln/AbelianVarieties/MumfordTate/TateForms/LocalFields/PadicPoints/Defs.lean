import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Coordinates.TaylorMap
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Defs

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {k : IntermediateField ℚ_[p] ℂ_[p]}
def PadicSubfieldElementCondition (k : IntermediateField ℚ_[p] ℂ_[p]) (x : ℂ_[p]) : Prop := x ∈ k ∧ ‖x‖ ≤ 1
def ExtendsOnConstants (X : Tow Φ K N) (io : K →+* ℂ_[p]) (φ : X.S →+* ℂ_[p]) : Prop := ∀ f (x : K), f.1 = (fun _ => (x : ℂ)) → φ f = io x
def RelatedPadicPoints (X : Tow Φ K N) (φ φ' : X.S →+* ℂ_[p]) : Prop := ∀ f, f.1 ∈ Pol Φ K → φ' f = φ f
def ExtendsTaylorMap (X : Tow Φ K N) (io : K →+* ℂ_[p]) (φ : X.S →+* ℂ_[p]) {U : Type} (T : MvPolynomial U (TowerCoordinateSubring X) →+* MvPowerSeries (Fin n) ℂ_[p]) : Prop :=
  ∀ f' : TowerCoordinateSubring X, (∀ f : X.S, f'.1 = f.1 → T (.C f') = X.residueDiscTaylorSeries φ f) ∧ ∀ r : K, f'.1 = (fun _ => (r : ℂ)) → T (.C f') = .C (io r)
end MumfordTateTateForms.LU
