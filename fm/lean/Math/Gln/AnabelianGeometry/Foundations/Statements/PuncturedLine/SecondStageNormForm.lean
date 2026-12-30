import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.SecondStage
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerCocycles.Statement

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open Classical

variable {K : Type} [Field K]

def negOneIsPowerModPrimePowers (p l : ℕ) : Prop := ∀ b : ℕ, ∃ i : ℕ, (p : ZMod (l ^ b)) ^ i = -1

def reducedOrderModPrimePower (p l b : ℕ) : ℕ :=
  if negOneIsPowerModPrimePowers p l then orderOf (p : ZMod (l ^ b)) / 2 else orderOf (p : ZMod (l ^ b))

def powReducedOrder (p l b : ℕ) : ℕ := p ^ reducedOrderModPrimePower p l b

def lcmOrderModPrimePower (p l f0 b : ℕ) : ℕ := Nat.lcm f0 (orderOf (p : ZMod (l ^ b)))

def kummerValuesNormForm (p l g' : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n) : Prop :=
  ∃ Si : Set (ValuationSubring K), Si.Finite ∧ S ⊆ Si ∧
  ∃ (t : ℕ) (h : Fin t → K), (∀ i, h i ≠ 0) ∧
    (∀ s : ValuationSubring K, s ≠ ⊤ → s ∉ Si → ∀ i, s.valuation (h i) = 1) ∧
  ∃ b0 : ℕ, ∀ b : ℕ, b0 ≤ b → ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n,
    ∃ (ga : (HR.kF (K := K) p)ˣ) (e : Fin t → ℤ), ∀ D : ℕ, 0 < D →
      orderOf (p : ZMod (l ^ b)) ∣ D → ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∀ d : ℕ, HE.DegIs p u d → d ∣ D →
      u.valuation (((GenusZeroPrimeToP.xOf (bU u) x : HR.kF (K := K) p) : HE.Cl K) ^
          (g' * ((p ^ D - 1) / (powReducedOrder p l b - 1))) -
        (((ga : HR.kF (K := K) p) : HE.Cl K) * ∏ i, algebraMap K (HE.Cl K) (h i) ^ e i) ^
          ((p ^ D - 1) / (powReducedOrder p l b - 1))) < 1

def moebiusRootsOfUnityNormalisedLink {K1 : Type} [Field K1] [Algebra K K1] (p N : ℕ) {n n1 : ℕ}
    (S : Set (ValuationSubring K)) (S1 : Set (ValuationSubring K1)) (bU : PointsAtPlaces p K n)
    (bU1 : PointsAtPlaces p K1 n1) (x : Fin n × Fin n × Fin n) (ι : HE.Cl K1 ≃ₐ[K] HE.Cl K) : Prop :=
  ∃ m : Fin 2 → Fin 2 → HR.kF (K := K1) p, m 0 0 * m 1 1 - m 0 1 * m 1 0 ≠ 0 ∧
  (∃ D : ℕ, 0 < D ∧ N ∣ p ^ D - 1 ∧ ∀ i j, m i j ^ (p ^ D) = m i j) ∧
  (∃ z0 z1 z2 : HR.kF (K := K1) p, z0 ^ N = 1 ∧ z1 ^ N = 1 ∧ z2 ^ N = 1 ∧
    moebiusMapOption m (some 0) = some z0 ∧ moebiusMapOption m (some 1) = some z1 ∧ moebiusMapOption m none = some z2) ∧
  ∃ j0 : Fin n1, ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S1,
    u.comap ι.symm.toRingEquiv.toRingHom ∈ GenusZeroPrimeToP.closurePlacesOffSet S ∧
    ∃ z : HR.kF (K := K1) p, moebiusMapOption m (bU1 u j0) = some z ∧
      ι ((z : HE.Cl K1)) ^ N =
        ((GenusZeroPrimeToP.xOf (bU (u.comap ι.symm.toRingEquiv.toRingHom)) x : HR.kF (K := K) p) : HE.Cl K)

def kummerBaseDatum {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ} (p l : ℕ)
    (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K)) (bU : PointsAtPlaces p K n)
    (kl : KummerFamily K n) : Prop :=
  (GenusZeroPrimeToP.closurePlacesOffSet S).Nonempty → ∃ u0 ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∃ d0 b0 al0, isMarkedProEllDatum p l π c u0 d0 b0 al0 ∧
    KummerDescriptionAt p l π c b0 al0 (RingEquiv.refl _) kl ∧
    ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∃ d b al si, isMarkedProEllDatum p l π c u d b al ∧ isAlignmentOfProEllData p l π b0 al0 b al si ∧
      ∀ i, bU u i = (b i).map si

def existsDataWithKummerBase : Prop :=
  CofN fun p l K _ _E _ _ _ π n c S => ∃ (bU : PointsAtPlaces p K n) (kl : KummerFamily K n), alignedEquivariantPoints p l π c S bU ∧
    IsEquivariantPoints p S bU ∧ IsKummerFamily p l S bU kl ∧ KummerDatumAtPlaces p l π c S bU kl ∧ kummerBaseDatum p l π c S bU kl

def tripleAlternativeOverExtension {K1 : Type} [Field K1] [Algebra K K1] (p l f0 : ℕ) (V : Ultrafilter ℕ) {n : ℕ}
    (bU : PointsAtPlaces p K n) (x : Fin n × Fin n × Fin n) (ι : HE.Cl K1 ≃ₐ[K] HE.Cl K) : Prop :=
  ∃ Si1 : Set (ValuationSubring K1), Si1.Finite ∧
  ((∃ Z : Finset (HE.Cl K), ∀ᶠ b in (V : Filter ℕ), ∀ u1 ∈ GenusZeroPrimeToP.closurePlacesOffSet Si1, ∀ d : ℕ, HE.DegIs p u1 d →
      d ∣ lcmOrderModPrimePower p l f0 b →
      ((GenusZeroPrimeToP.xOf (bU (u1.comap ι.symm.toRingEquiv.toRingHom)) x : HR.kF (K := K) p) : HE.Cl K) ∈ Z) ∨
   ∃ y : HE.Cl K1, y ∉ HE.kSet (K := K1) p ∧ (∀ g : HE.GK K1, GenusZeroPrimeToP.FixesConstants₂ p g → g y = y) ∧
   ∀ᶠ b in (V : Filter ℕ), ∃ M : ℕ, ∀ u1 ∈ GenusZeroPrimeToP.closurePlacesOffSet Si1, ∀ d : ℕ, HE.DegIs p u1 d →
      d ∣ lcmOrderModPrimePower p l f0 b → ∃ (a : ℕ) (v : HR.kF (K := K1) p),
      GenusZeroPrimeToP.RedEq p u1 (some (y ^ (p ^ M))) (some v) ∧
      (if negOneIsPowerModPrimePowers p l ∧ Odd a then
        ι (v : HE.Cl K1) ^ (powReducedOrder p l b ^ a) *
          ((GenusZeroPrimeToP.xOf (bU (u1.comap ι.symm.toRingEquiv.toRingHom)) x : HR.kF (K := K) p) : HE.Cl K) = 1
      else ι (v : HE.Cl K1) ^ (powReducedOrder p l b ^ a) =
          ((GenusZeroPrimeToP.xOf (bU (u1.comap ι.symm.toRingEquiv.toRingHom)) x : HR.kF (K := K) p) : HE.Cl K)))

def existsCoverOfKummerBase : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S : Set (ValuationSubring K)), S.Finite → HR.InertiaInnerOutside π S →
  (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∃ d b, ProLDatumRelation p l π c u d b) →
  ∀ (bU : PointsAtPlaces p K n) (kl : KummerFamily K n), alignedEquivariantPoints p l π c S bU → IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl →
    KummerDatumAtPlaces p l π c S bU kl → kummerBaseDatum p l π c S bU kl → ∀ k : ℕ, 2 ≤ k →
  ∃ (ka1 K1 : Type) (_ : Field ka1) (_ : Finite ka1) (_ : CharP ka1 p) (_ : Field K1)
    (_ : Algebra ka1 K1) (_ : Algebra K K1), B.IsFunField ka1 K1 ∧ FiniteDimensional K K1 ∧
  (∃ a : ℕ, Nat.card ka1 = p ^ a ∧ ∃ b1 : ℕ, a ∣ lcmOrderModPrimePower p l (Nat.log p (Nat.card ka)) b1) ∧
  (∃ ζ : K1, IsPrimitiveRoot ζ l) ∧ ∃ S1 : Set (ValuationSubring K1), S1.Finite ∧
  ∃ ι : HE.Cl K1 ≃ₐ[K] HE.Cl K, ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∃ n1 : ℕ, 3 ≤ n1 ∧
  ∃ (bU1 : PointsAtPlaces p K1 n1) (kl1 : KummerFamily K1 n1), IsEquivariantPoints p S1 bU1 ∧ IsKummerFamily p l S1 bU1 kl1 ∧
    RepAtU p l K1 S1 n1 bU1 ∧ moebiusRootsOfUnityNormalisedLink p (l ^ k) S S1 bU bU1 x ι

def existsUniformKummerNormExponent : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l → ∃ g : ℕ, 1 ≤ g ∧ ¬ p ∣ g ∧
  ∀ n : ℕ, 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  (∃ ζ : K, IsPrimitiveRoot ζ l) → ∀ (S : Set (ValuationSubring K)), S.Finite →
  ∀ (bU : PointsAtPlaces p K n) (kl : KummerFamily K n), IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → RepAtU p l K S n bU →
    kummerValuesNormForm p l g S bU

def extensionAlternativeOfMoebiusLink : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (S : Set (ValuationSubring K)), S.Finite → ∀ bU : PointsAtPlaces p K n, IsEquivariantPoints p S bU →
  ∀ (g k : ℕ), 1 ≤ g → ¬ p ∣ g → 2 * (2 * Nat.log p (Nat.card ka)) * g + 3 < l ^ k →
  ∀ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ Filter.cofinite →
  ∀ (ka1 K1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Field K1] [Algebra ka1 K1]
    [Algebra K K1], B.IsFunField ka1 K1 → FiniteDimensional K K1 →
  (∃ a : ℕ, Nat.card ka1 = p ^ a ∧ ∃ b1 : ℕ, a ∣ lcmOrderModPrimePower p l (Nat.log p (Nat.card ka)) b1) →
  (∃ ζ : K1, IsPrimitiveRoot ζ l) → ∀ (S1 : Set (ValuationSubring K1)), S1.Finite →
  ∀ ι : HE.Cl K1 ≃ₐ[K] HE.Cl K, ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ n1 : ℕ, 3 ≤ n1 →
  ∀ (bU1 : PointsAtPlaces p K1 n1) (kl1 : KummerFamily K1 n1), IsEquivariantPoints p S1 bU1 → IsKummerFamily p l S1 bU1 kl1 →
    kummerValuesNormForm p l g S1 bU1 → moebiusRootsOfUnityNormalisedLink p (l ^ k) S S1 bU bU1 x ι →
    tripleAlternativeOverExtension p l (Nat.log p (Nat.card ka)) V bU x ι

def pointsOfExtensionAlternatives : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (S : Set (ValuationSubring K)), S.Finite → ∀ (bU : PointsAtPlaces p K n) (kl : KummerFamily K n),
    IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → ∀ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ Filter.cofinite →
  ∀ (ka1 K1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Field K1] [Algebra ka1 K1]
    [Algebra K K1], B.IsFunField ka1 K1 → FiniteDimensional K K1 →
  (∃ a : ℕ, Nat.card ka1 = p ^ a ∧ ∃ b1 : ℕ, a ∣ lcmOrderModPrimePower p l (Nat.log p (Nat.card ka)) b1) →
  (∃ ζ : K1, IsPrimitiveRoot ζ l) → ∀ (S1 : Set (ValuationSubring K1)), S1.Finite →
  ∀ ι : HE.Cl K1 ≃ₐ[K] HE.Cl K,
    (∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, tripleAlternativeOverExtension p l (Nat.log p (Nat.card ka)) V bU x ι) → GeometricKummerDichotomy p l S bU kl

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
