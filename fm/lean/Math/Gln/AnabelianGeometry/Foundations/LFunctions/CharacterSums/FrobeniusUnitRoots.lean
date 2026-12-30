import Gln.AnabelianGeometry.Foundations.Statements.Places.SmallerCurve
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.UnramifiedRecursion
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.SeriesOnCovers
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.Gauss
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
variable (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K))
def AreUnitRootLinkedElements (αY αX : HE.Cl K) : Prop := ∃ (a a' b x₁ x₂ : ℕ) (X' Y' : Cv K) (C' : _) (y : HE.Cl K) (ρ : Fin 1 → (Y'.G →* G2 l)) (V : Fin 1 → (X'.G →* G2 l)), IsConstantFieldExtension₃ p X a X' ∧
  IsConstantFieldExtension₃ p Y a Y' ∧ C' ≤ C ∧ IsHighSystemFamily p l θ X' Y' C' a b ![y] ![x₁] ![x₂] ρ V ∧ IsUnitRootKummerElement p l 𝒪 r₀ Y' a' (tr l (ρ 0)) αY ∧ IsUnitRootKummerElement p l 𝒪 r₀ X' a' (tr l (V 0)) αX
def AreLinkedRadicals (fY fX : HE.Cl K) : Prop := (∃ e : ℕ, fY ^ l ^ e ∈ ConstantFieldCompositum₄ p Y ∧ fX ^ l ^ e ∈ ConstantFieldCompositum₄ p X) ∧ ∀ q ∈ C, q.1 ∈ HE.barPart (K := K) p ⊤ → q.2 fY * fX = fY * q.1 fX
def RadicalPairSubgroup : Subgroup ((HE.Cl K)ˣ × (HE.Cl K)ˣ) := Subgroup.closure {φ | AreUnitRootLinkedElements p l 𝒪 r₀ θ X Y C φ.1 φ.2 ∨ AreLinkedRadicals p l X Y C φ.1 φ.2}
def CharacterExponentPairLemma : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (b f x₁ x₂ : ℕ), 1 ≤ f → l ^ b ∣ p ^ f - 1 → x₁ < l ^ b → x₂ < l ^ b →
  (∀ j, 1 ≤ j → ExponentPolynomial p (l ^ b) (f * j) x₁ x₂ = ExponentPolynomial p (l ^ b) f x₁ x₂ ^ ((p ^ (f * j) - 1) / (p ^ f - 1))) ∧
  (∀ m, Nat.Coprime m l → Lvl p l m b f x₁ x₂ → IsHighExponentPair p l (l ^ b) x₁ x₂) ∧ ∀ e, IsHighExponentPair p l (l ^ b) x₁ x₂ → IsHighExponentPair p l (l ^ (b + e)) (l ^ e * x₁) (l ^ e * x₂)
def MemRadicalPairsOfPower : Prop := ForallPlaceCurvePairData fun p l _ _ _ _ _ 𝒪 r₀ θ X Y C _ => ∀ m φ, 1 ≤ m → Nat.Coprime m (l * p) → φ ^ m ∈ PPm p l 𝒪 r₀ θ X Y C m → φ ∈ RadicalPairSubgroup p l 𝒪 r₀ θ X Y C
def FrobeniusMovesByUnitRoots {s : ℕ} (V : Fin s → (X.G →* G2 l)) (τ : X.G →* (kF (K := K) p)ˣ) (κ : Fin s → ℕ) (φ : HE.Cl K) : Prop := (od p l 𝒪 X fun i => tr l (V i)).S.Finite ∧
  ∀ w (g : X.G) n (x : Fin s → 𝒪), Gd X.F X.S w → HE.Fr p g.1 w n → (∀ i, IsUnit (x i) ∧ (x i : EllAdicAlgClosure l) = tr l (V i) g.1) →
    g.1 φ = (((τ g : kF (K := K) p) * ∏ i, r₀ (x i) ^ κ i : kF (K := K) p) : HE.Cl K) * φ
def UnitRootElementsOnCovers : Prop := ForallPlaceCurvePairData fun p l _ _ K _ _ 𝒪 r₀ θ X Y C _ => ∀ φ ∈ RadicalPairSubgroup p l 𝒪 r₀ θ X Y C, ∀ Z : Cv K, FiniteDimensional K Z.F → Z.S.Finite → X.F ≤ Z.F →
  ∃ (a b s : ℕ) (Z' Y' : Cv K) (C' : _) (y : _) (x₁ x₂ κ : Fin s → ℕ) (ρ : _) (V : _) (τX : _) (τY : Y'.G →* (kF (K := K) p)ˣ), Ext p Z Z' a ∧ IsConstantFieldExtension₃ p Y a Y' ∧
    IsHighSystemFamily p l θ Z' Y' C' a b y x₁ x₂ ρ V ∧ IsOpen (τY.ker : Set Y'.G) ∧ (∀ g : Y'.G, g.1 ∈ GeometricProLKernelSet p l Y' → τY g = 1) ∧
    (∀ (g : Z'.G) (g' : Y'.G), (g.1, g'.1) ∈ C' → τX g = τY g') ∧ FrobeniusMovesByUnitRoots p l 𝒪 r₀ Z' V τX κ φ.2 ∧ FrobeniusMovesByUnitRoots p l 𝒪 r₀ Y' ρ τY κ φ.1
def RadicalPairCurveStatement : Prop := ForallPlaceCurvePairData fun p l _ _ K _ _ 𝒪 r₀ θ X Y C _ => ∀ φ ∈ RadicalPairSubgroup p l 𝒪 r₀ θ X Y C, ∀ (Z : Cv K) (f a₀ : ℕ), FiniteDimensional K Z.F → Z.S.Finite → X.F ≤ Z.F →
  1 ≤ f → 1 ≤ a₀ → (∀ w, Gd Y.F Y.S w → w.valuation (φ.1 : HE.Cl K) = 1) → ∃ (a : ℕ) (Z' Y' : Cv K), a₀ ∣ a ∧ Ext p Z Z' a ∧ Ext p Y Y' a ∧
    Ser p Z' Y' a ((φ.2 : HE.Cl K) ^ (p ^ f - 1)) ((φ.1 : HE.Cl K) ^ (p ^ f - 1)) (p ^ f)
def UnitRootReductionOne : Prop := CharacterExponentPairLemma → TripodSystemKummerElement → CorrespondenceConstructions → MoreConstantsStatement → MemRadicalPairsOfPower
def UnitRootReductionTwo : Prop := CharacterExponentPairLemma → KummerElementPairStatement → CorrespondenceConstructions → MoreConstantsStatement → UnitRootElementsOnCovers
def UnitRootIntermediateReduction : Prop := EulerProductLogDerivative → FrobeniusElementsExist₃ → MoreConstantsStatement → TripodSmallImage → UnitRootElementsOnCovers → RadicalPairCurveStatement
def UnitRootFinalReduction : Prop := MemRadicalPairsOfPower → RadicalPairCurveStatement → P3s

end AffineCurveCorrespondences
end G
end PadicSections

end
