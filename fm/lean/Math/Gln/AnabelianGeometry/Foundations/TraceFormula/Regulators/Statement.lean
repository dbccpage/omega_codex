import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.EmbeddingRing
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.Part02
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open B HR AffineCurveCorrespondences FermatCoverSystems RamifiedWittVectors EulerProductAndPowerSums Classical

section
variable (p : ℕ) [Fact p.Prime] (Z : Subgroup (G0 p)) (y : Ω0 p) (w : ValuationSubring (Ω0 p))

def LiR (a : ℕ) : Prop := 1 ≤ a ∧ yy p ∈ SubfieldWithFiniteConstants p {y} a ∧ IsSeparable (K0 p) y ∧ ∀ g, g ∈ Z ↔ ∀ x ∈ SubfieldWithFiniteConstants p {y} a, g x = x

def IsContinuousAdditiveOn₄ (h : G0 p → ℤ_[p]) : Prop := ContinuousOn h Z ∧ ∀ g ∈ Z, ∀ g' ∈ Z, h (g * g') = h g + h g'

def DnR (a : ℕ) (H : Submodule ℤ_[p] (G0 p → ℤ_[p])) : Prop := ∀ f ∈ SubfieldWithFiniteConstants p {y} a, ∀ x : Ω0 p, x ^ p - x = f →
  ∃ h ∈ H, ∃ n : ℕ, ∀ i ∈ Z, HE.InertAt i w → ∃ c : ℤ, i x - x = c ∧ (p : ℤ_[p]) ^ (n + 1) ∣ h i - p ^ n * c

def OvR (S : Set (Option (k0 p))) (X : Cv (K0 p)) {r : ℕ} (t : X.G →* Multiplicative (ZMod r)) : Prop :=
  X.G ≤ Z ∧ Algebra.IsSeparable (K0 p) X.F ∧ IsOpen (t.ker : Set X.G) ∧ (∃ g : X.G, Ge p g.1 ∧ t g ≠ 1) ∧
  ∀ u v, TakesValueAt p u y v → (Gd X.F X.S u ↔ v ∉ S) ∧ ((∀ i : X.G, HE.InertAt i.1 u → t i = 1) ↔ v ∉ S ∨ v = some 0)

def IsDecompositionCosetTransversal (X : Cv (K0 p)) (b : G0 p) (B : Finset (G0 p)) : Prop := b ∈ Z ∧ (∀ c ∈ B, c ∈ Z ∧ HE.act (c * b⁻¹) w = w) ∧
  ∀ d ∈ Z, HE.act d w = w → ∃! c, c ∈ B ∧ c⁻¹ * (d * b) ∈ X.G

end

def ex {R : Type} [CommRing R] (M : ℕ) (x : R) : AdjoinRoot ((Polynomial.X : Polynomial R) ^ M) :=
  ∑ j ∈ Finset.range M, ((M.factorial ^ j / j.factorial : ℕ) * x ^ j) • AdjoinRoot.root _ ^ j

def tz {p : ℕ} [Fact p.Prime] {E : Polynomial ℤ} {X : Cv (K0 p)} {r : ℕ} (ζ : RamifiedWittVector p E (k0 p)) (t : X.G →* Multiplicative (ZMod r))
    (g : G0 p) : RamifiedWittVector p E (k0 p) := if h : g ∈ X.G then ζ ^ (t ⟨g, h⟩).toAdd.val else 0

def TruncatedTwistedEulerProduct {p : ℕ} [Fact p.Prime] {E : Polynomial ℤ} {X X' : Cv (K0 p)} {r : ℕ} (ζ : RamifiedWittVector p E (k0 p)) (t : X.G →* Multiplicative (ZMod r))
    (h : G0 p → RamifiedWittVector p E (k0 p)) (M : ℕ) (dg : X'.I → ℕ) (g : X'.I → X'.G) :
    PowerSeries (AdjoinRoot ((Polynomial.X : Polynomial (RamifiedWittVector p E (k0 p))) ^ M)) :=
  EulerProductSeries dg fun v => tz ζ t (g v).1 • ex M (h (g v).1)

def CharacterCoefficientSpan {p : ℕ} [Fact p.Prime] {E : Polynomial ℤ} (z : ℤ_[p] →+* RamifiedWittVector p E (k0 p)) (H : Set (G0 p → ℤ_[p])) :
    Submodule (RamifiedWittVector p E (k0 p)) (G0 p → RamifiedWittVector p E (k0 p)) := Submodule.span _ ((z ∘ ·) '' H)

def IsConstantFieldExtension₅ {p : ℕ} [Fact p.Prime] (X X' : Cv (K0 p)) (a : ℕ) : Prop :=
  X'.IsAdmissibleCurve p a ∧ X'.F.toSubfield = SubfieldWithFiniteConstants p (X.F : Set _) a ∧ ∀ u, Gd X'.F X'.S u ↔ Gd X.F X.S u

def LFunctionDivisionAllConstants (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (ζ : RamifiedWittVector p E (k0 p)) (X Y : Cv (K0 p)) {r : ℕ} (tX : X.G →* Multiplicative (ZMod r))
    (tY : Y.G →* Multiplicative (ZMod r)) (h : G0 p → RamifiedWittVector p E (k0 p)) : Prop :=
  ∀ a X' Y' dX gX dY gY (M : ℕ), IsConstantFieldExtension₅ X X' a → IsConstantFieldExtension₅ Y Y' a → AreDegreesAndFrobeniusElements p X' a dX gX → AreDegreesAndFrobeniusElements p Y' a dY gY →
    ∃ D, Rst (algebraMap (RamifiedWittVector p E (k0 p)) _ (pw p E _)) D ∧ TruncatedTwistedEulerProduct ζ tX h M dX gX = TruncatedTwistedEulerProduct ζ tY h M dY gY * D

def RegulatorTheorem : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ Z y w a S (X Y : Cv (K0 p)) (aX aY r : ℕ) tX tY H E (z : ℤ_[p] →+* RamifiedWittVector p E (k0 p))
  (ζ : RamifiedWittVector p E (k0 p)), LiR p Z y a → TakesValueAt p w y (some 0) → some 0 ∈ S → X.IsAdmissibleCurve p aX → Y.IsAdmissibleCurve p aY → OvR p Z y S X (r := r) tX →
  OvR p Z y S Y (r := r) tY → Eis p E → 1 ≤ r → IsPrimitiveRoot ζ r → DnR p Z y w a H →
  (∀ h ∈ H, IsContinuousAdditiveOn₄ p Z h ∧ ∀ u v, TakesValueAt p u y v → v ∉ S → ∀ i ∈ Z, HE.InertAt i u → h i = 0) → (∀ h ∈ CharacterCoefficientSpan z H, LFunctionDivisionAllConstants p E ζ X Y tX tY h) →
  ∀ σ : G0 p, Ge p σ → (∀ g ∈ Z, g⁻¹ * σ * g ∈ X.G ⊓ Y.G) → ∀ b B, IsDecompositionCosetTransversal p Z w Y b B → ∃ b' B', IsDecompositionCosetTransversal p Z w X b' B' ∧
    (B'.card : RamifiedWittVector p E (k0 p)) * ∑ c ∈ B, tz ζ tY (c⁻¹ * σ * c) = B.card * ∑ c ∈ B', tz ζ tX (c⁻¹ * σ * c)

end TowerRegulators
end G
end PadicSections
