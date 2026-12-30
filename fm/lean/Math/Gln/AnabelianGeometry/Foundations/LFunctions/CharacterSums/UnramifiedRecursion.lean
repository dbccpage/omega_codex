import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.ExactRoots

noncomputable section

namespace PadicSections
namespace G

namespace FrobeniusOrbitSums
open KummerReductionSourceData HE

def UnramifiedCharacterSumRecursion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    (S : Set (ValuationSubring K)) (n : ℕ) (F : Type) [Field F] [Algebra (AlgebraicClosure k) F]
    (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (b : K), Hyp p k K S n F ι s b →
    ∀ g : ℤ, B.IsGenus k K g →
    ¬ (∃ v ∈ S, ¬ ∃ y : K, v.valuation b = v.valuation y ^ (Nat.card k ^ n - 1)) →
    ∀ (om : TeichmullerMapData k p) (O : Orb (k := k) ι S s) (N : ℕ), 2 * g - 2 + (CharacterLPolynomial.placeSetDegree k S : ℤ) < N →
      EffectiveDivisorNewtonIdentity.effSum dO (cO om (Nat.card k ^ n) ι S s b) (N + dO O) =
        cO om (Nat.card k ^ n) ι S s b O * ((Nat.card k ^ n : ℕ) : PadicAlgCl p) ^ dO O *
          EffectiveDivisorNewtonIdentity.effSum dO (cO om (Nat.card k ^ n) ι S s b) N

end FrobeniusOrbitSums

namespace AffineCurveCorrespondences
open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

def PlacesVersusPointsComparison : Prop := ForallFunctionFieldWithPlaces fun p _ k L _ _ _ S => ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], B.IsFunField ka K →
  ∀ (φ : L →+* HE.Cl K) (ι : kF (K := K) p ≃+* AlgebraicClosure k) X (a N j Q : ℕ) b dg g f (om : TeichmullerMapData k p),
  (∀ (c : k) (c' : kF (K := K) p), φ (algebraMap k L c) = c' → ι c' = algebraMap k _ c) → IsCurveModelOverEmbedding p φ S X a → X.IsAdmissibleCurve p a → 1 ≤ N → p ^ a = (Nat.card k ^ N) ^ j →
  Q - 1 ∣ Nat.card k ^ N - 1 → IsUnitOutsidePlaces S b → AreDegreesAndFrobeniusElements p X a dg g → IsPlaceValueFunction p X a dg (φ b) Q f → ∃ (ζ : PadicAlgCl p) (Z : Multiset (PadicAlgCl p)), IsOfFinOrder ζ ∧
    (∀ z ∈ Z, IsOfFinOrder z) ∧ ∀ m, 1 ≤ m → ∑ᶠ v ∈ {v | dg v ∣ m}, (dg v : PadicAlgCl p) * om.om (ι (f v)) ^ (m / dg v) =
      ζ ^ m * sm k om S (Nat.card k ^ N) (j * m) (b ^ ((Nat.card k ^ N - 1) / (Q - 1))) - (Z.map (· ^ m)).sum

def CharacterSumRootsOfOrbitVanishing : Prop := FrobeniusOrbitSums.UnramifiedCharacterSumRecursion → RtX
def UnramifiedRecursionReduction : Prop := EulerProductLogDerivative → RtX → Fx → PadicRootOfUnityOrderBound → ExactRootsFiniteFieldLemma → PadicSeriesMultisetLemma → PlacesVersusPointsComparison → S2H
end AffineCurveCorrespondences

end G
end PadicSections
