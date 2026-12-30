import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SizeInTower
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.RegularFunctionSize

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
def TowerCoordinateSubring (X : Tow Φ K N) : Subring (BaseFunction Φ) := .closure (X.S ∪ Set.range fun (r : K) _ => r)
def yK (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) : MvPolynomial (Fin n) K →+* BaseFunction Φ := MvPolynomial.eval₂Hom ((cst Φ).comp (algebraMap K ℂ)) (yy Φ)
def aa (Φ : Raw K₀ n g) (i : ℕ) : BaseFunction Φ := fun τ => Φ.a τ ^ i
def frm {X : Tow Φ K N} (B : X.Frame t s) (m : ℕ) {δ : ℕ} (x : X.G × Fin δ) : BaseFunction Φ := bd Φ ^ m * (B.b x.1).1 * aa Φ x.2
def Bas (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) (δ : ℕ) : Prop := (∀ P : Fin δ → _, ∑ i, yK Φ K (P i) * aa Φ i = 0 → P = 0) ∧
  ∀ f ∈ RegK Φ K, ∃ (u : ℕ) (P : Fin δ → _), bd Φ ^ u * f = ∑ i, yK Φ K (P i) * aa Φ i
section
variable {k S V β : Type} [Field k] [CommRing S] [Fintype β] (y : MvPolynomial V k →+* S)
def Tay : Prop := ∃ J : S →+* MvPowerSeries V S, (∀ f, MvPowerSeries.constantCoeff (J f) = f) ∧ (∀ r, J (y (.C r)) = .C (y (.C r))) ∧
  ∀ v, J (y (.X v)) = .C (y (.X v)) + .X v
def Fre (fr : β → S) : Prop := (∀ p : β → _, ∑ i, y (p i) * fr i = 0 → p = 0) ∧ ∀ f, ∃ q ≠ 0, ∃ p : β → _, y q * f = ∑ i, y (p i) * fr i
def yA (U : Type) : MvPolynomial (V ⊕ U) k →+* MvPolynomial U S :=
  MvPolynomial.eval₂Hom ((MvPolynomial.C.comp y).comp MvPolynomial.C) (Sum.elim (fun v => .C (y (.X v))) .X)
end

end MumfordTateTateForms.LU
