import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR AffineCurveCorrespondences

noncomputable section

section
variable (p : ℕ) [Fact p.Prime] (N : ℕ)
abbrev K0 : Type := RatFunc (ZMod p)
abbrev Ω0 : Type := HE.Cl (K0 p)
abbrev G0 : Type := HE.GK (K0 p)
abbrev k0 : Type := kF (K := K0 p) p
def OrbifoldTripodKernel : Subgroup (G0 p) := (Subgroup.closure (GeometricProLKernelSet p 2 (RationalTripodCurve p) ∪ {g | ∃ (w : ValuationSubring (Ω0 p)) (i : G0 p), w ≠ ⊤ ∧ HE.InertAt i w ∧ g = i ^ N})).topologicalClosure
def OrbifoldTowerField : Set (Ω0 p) := {x | ∀ g ∈ OrbifoldTripodKernel p N, g x = x}
def Cro (F : IntermediateField (K0 p) (Ω0 p)) (C : Subgroup (G0 p × G0 p)) : Prop := FiniteDimensional (K0 p) F ∧ IsClosed (C : Set (G0 p × G0 p)) ∧
  (∀ g : G0 p, g ∈ F.fixingSubgroup ↔ ∃ g' : G0 p, (g, g') ∈ C) ∧ (∀ q ∈ C, ∀ c : k0 p, q.1 (c : Ω0 p) = q.2 (c : Ω0 p)) ∧ IsOpen {g' : G0 p | ∃ g : G0 p, (g, g') ∈ C} ∧
  ∀ g' : G0 p, ((1 : G0 p), g') ∈ C ↔ g' ∈ OrbifoldTripodKernel p N
def IsReachedByMobiusAndSquareRoots (y₀ y : Ω0 p) : Prop := ∀ S : Set (Ω0 p), y₀ ∈ S → (∀ x ∈ S, ∀ a b c d : k0 p, a * d ≠ b * c → ((a : Ω0 p) * x + b) / ((c : Ω0 p) * x + d) ∈ S) →
  (∀ x ∈ S, ∀ φ ∈ OrbifoldTowerField p N, φ ^ 2 = x → φ ∈ S) → y ∈ S
def IsUnramifiedOverCusp (y : Ω0 p) (w : ValuationSubring (Ω0 p)) : Prop := ¬ (w.valuation (yy p) = 1 ∧ w.valuation (yy p - 1) = 1) ∧ ∀ i : G0 p, HE.InertAt i w → i y = y
def TakesValueAt (w : ValuationSubring (Ω0 p)) (y : Ω0 p) (v : Option (k0 p)) : Prop := v.elim (1 < w.valuation y) fun c => w.valuation (y - (c : Ω0 p)) < 1
def HasAtLeastFullMarks (y : Ω0 p) (n : ℕ) : Prop := (n : ℕ∞) ≤ {v : Option (k0 p) | ∃ w : ValuationSubring (Ω0 p), IsUnramifiedOverCusp p y w ∧ TakesValueAt p w y v}.encard
def Apa (y : Ω0 p) (w w' : ValuationSubring (Ω0 p)) : Prop := ∀ v, TakesValueAt p w y v → ¬ TakesValueAt p w' y v
def SameTowerPlace (w w' : ValuationSubring (Ω0 p)) : Prop := ∀ x ∈ OrbifoldTowerField p N, x ∈ w ↔ x ∈ w'
def InertiaClosureSubgroup₂ (J : Set (ValuationSubring (Ω0 p))) : Subgroup (G0 p) := (OrbifoldTripodKernel p N ⊔ Subgroup.closure {i | ∃ w ∈ J, HE.InertAt i w}).topologicalClosure
def IsFullyMarkedLevel (w : ValuationSubring (Ω0 p)) (u : Ω0 p) : Prop := IsReachedByMobiusAndSquareRoots p N (yy p) u ∧ IsUnramifiedOverCusp p u w ∧ TakesValueAt p w u (some 1) ∧ (∃ w', IsUnramifiedOverCusp p u w' ∧ TakesValueAt p w' u (some 0)) ∧ ∃ w', IsUnramifiedOverCusp p u w' ∧ TakesValueAt p w' u none
def DecompositionOverFiniteField (w : ValuationSubring (Ω0 p)) (a : ℕ) : Set (G0 p) := {g | (∀ x, g x ∈ w ↔ x ∈ w) ∧ ∀ c : Ω0 p, c ^ p ^ a = c → g c = c}
def IsTowerSelfMap (σ : RingAut (Ω0 p)) : Prop := (∀ c : k0 p, σ (c : Ω0 p) = c) ∧ (∀ x ∈ OrbifoldTowerField p N, σ x ∈ OrbifoldTowerField p N) ∧ IsSeparable (K0 p) (σ (yy p))
def IsUnramifiedPlaceFixingMap (w : ValuationSubring (Ω0 p)) (a : ℕ) (σ : RingAut (Ω0 p)) : Prop := IsTowerSelfMap p N σ ∧ (∀ x, σ x ∈ w ↔ x ∈ w) ∧ w.valuation (σ (yy p) - 1) = w.valuation (yy p - 1) ∧ ∀ g ∈ DecompositionOverFiniteField p w a, g (σ (yy p)) = σ (yy p)
def Dns (w : ValuationSubring (Ω0 p)) (a : ℕ) : Prop := ∀ (A : Polynomial (k0 p)) (D : ℕ), (∀ i, A.coeff i ^ p ^ a = A.coeff i) → ∃ σ, IsUnramifiedPlaceFixingMap p N w a σ ∧
  w.valuation (σ (yy p) - yy p - (yy p - 1) ^ 4 * Polynomial.aeval (yy p - 1) A) ≤ w.valuation (yy p - 1) ^ D
def SameInseparabilityDegree (S S' : Ω0 p) : Prop := ∀ (i : ℕ) (x x' : Ω0 p), x ^ p ^ i = S → x' ^ p ^ i = S' → ∀ j : ℕ, IsSeparable (K0 p) (x ^ p ^ j) ↔ IsSeparable (K0 p) (x' ^ p ^ j)
def IsPartnerRelation (C : Subgroup (G0 p × G0 p)) (w : ValuationSubring (Ω0 p)) (Pa : Ω0 p → Ω0 p → Prop) : Prop := (∃ P : MvPolynomial (Fin 2) (k0 p), P ≠ 0 ∧ ∀ u S S', Pa u S → Pa u S' → SameInseparabilityDegree p S S' →
    MvPolynomial.aeval ![S, S'] P = 0 ∧ ∀ e : k0 p, S' * (S - 1) = (e : Ω0 p) * (S * (S' - 1)) → S' = S) ∧ (∀ q ∈ C, ∀ u S, Pa u S → Pa (q.2 u) (q.1 S)) ∧
  (∀ u S, Pa u S → Pa (1 - u) (1 - S)) ∧ (∃ m : ℕ, 1 ≤ m ∧ ∀ u S, Pa u S ↔ Pa u (S ^ p ^ m)) ∧
  ∀ T : Finset (Ω0 p), (∀ u ∈ T, IsFullyMarkedLevel p N w u) → ∃ π : Ω0 p →+* Ω0 p, ∀ u ∈ T, Pa u (π u)
end
def HPr (R : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ), Prop) : Prop := ∀ (p v : ℕ) [Fact p.Prime], 9 ≤ v → 2 ^ v ∣ p - 1 → ¬ 2 ^ (v + 1) ∣ p - 1 → R p (2 ^ (v + 7))
def EquivariantTowerHomFixingConstants : Prop := HPr fun p _ N => ∀ F C, Cro p N F C → (∀ q ∈ C, ∀ c : Ω0 p, c ^ p ^ 256 = c → q.1 c = c) →
  ∃ π : Ω0 p →+* Ω0 p, ∀ q ∈ C, ∀ x ∈ OrbifoldTowerField p N, π (q.2 x) = q.1 (π x)
def LocalDataNearOneFixingConstants : Prop := HPr fun p _ N => ∀ F C, Cro p N F C → (∀ q ∈ C, ∀ c : Ω0 p, c ^ p ^ 256 = c → q.1 c = c) →
  ∀ w : ValuationSubring (Ω0 p), w.valuation (yy p - 1) < 1 → ∃ Pa, IsPartnerRelation p N C w Pa

end

end FermatCoverSystems
end G
end PadicSections
