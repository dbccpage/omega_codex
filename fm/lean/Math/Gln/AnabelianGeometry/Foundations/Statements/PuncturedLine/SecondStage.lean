import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.AlignedData
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.Representations

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

open Classical in
def moebiusMapOption {F : Type} [Field F] (m : Fin 2 → Fin 2 → F) : Option F → Option F
  | none => if m 1 0 = 0 then none else some (m 0 0 / m 1 0)
  | some z => if m 1 0 * z + m 1 1 = 0 then none else
      some ((m 0 0 * z + m 0 1) / (m 1 0 * z + m 1 1))

def kummerValuesWithExponent (p l g' : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n) (kl : KummerFamily K n) :
    Prop :=
  ∃ Si : Set (ValuationSubring K), Si.Finite ∧ S ⊆ Si ∧
  ∃ (t : ℕ) (h : Fin t → K), (∀ i, h i ≠ 0) ∧
    (∀ s : ValuationSubring K, s ≠ ⊤ → s ∉ Si → ∀ i, s.valuation (h i) = 1) ∧
  ∃ b0 : ℕ, ∀ b : ℕ, b0 ≤ b → ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n,
    (∃ (ga : (HR.kF (K := K) p)ˣ) (e : Fin t → ℤ), ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∀ d : ℕ, HE.DegIs p u d →
      d ∣ orderOf (p : ZMod (l ^ b)) →
      u.valuation (((GenusZeroPrimeToP.xOf (bU u) x : HR.kF (K := K) p) : HE.Cl K) ^ g' -
        ((ga : HR.kF (K := K) p) : HE.Cl K) * ∏ i, algebraMap K (HE.Cl K) (h i) ^ e i) < 1) ∧
    ∀ c : ℕ, ∃ (ga' : (HR.kF (K := K) p)ˣ) (e' : Fin t → ℤ) (w : HE.Cl K), w ≠ 0 ∧
      w ^ (l ^ c) = ((ga' : HR.kF (K := K) p) : HE.Cl K) * ∏ i, algebraMap K (HE.Cl K) (h i) ^ e' i ∧
      ∀ g : HE.GK K, kl x c g = g w / w

def moebiusRootsOfUnityLink {K1 : Type} [Field K1] [Algebra K K1] (p N : ℕ) {n n1 : ℕ}
    (S : Set (ValuationSubring K)) (S1 : Set (ValuationSubring K1)) (bU : PointsAtPlaces p K n)
    (bU1 : PointsAtPlaces p K1 n1) (x : Fin n × Fin n × Fin n) (ι : HE.Cl K1 ≃ₐ[K] HE.Cl K) : Prop :=
  ∃ m : Fin 2 → Fin 2 → HR.kF (K := K1) p, m 0 0 * m 1 1 - m 0 1 * m 1 0 ≠ 0 ∧
  (∃ D : ℕ, 0 < D ∧ N ∣ p ^ D - 1 ∧ ∀ i j, m i j ^ (p ^ D) = m i j) ∧
  (∀ ζ : HR.kF (K := K1) p, ζ ^ N = 1 → ∃ j : Fin n1, ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S1,
    moebiusMapOption m (bU1 u j) = some ζ) ∧
  ∃ j0 : Fin n1, ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S1,
    u.comap ι.symm.toRingEquiv.toRingHom ∈ GenusZeroPrimeToP.closurePlacesOffSet S ∧
    ∃ z : HR.kF (K := K1) p, moebiusMapOption m (bU1 u j0) = some z ∧
      ι ((z : HE.Cl K1)) ^ N =
        ((GenusZeroPrimeToP.xOf (bU (u.comap ι.symm.toRingEquiv.toRingHom)) x : HR.kF (K := K) p) : HE.Cl K)

def coverConditionAtTriple (p l : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n) (F' N : ℕ)
    (x : Fin n × Fin n × Fin n) : Prop :=
  ∃ (ka1 K1 : Type) (_ : Field ka1) (_ : Finite ka1) (_ : CharP ka1 p) (_ : Field K1)
    (_ : Algebra ka1 K1) (_ : Algebra K K1), B.IsFunField ka1 K1 ∧ FiniteDimensional K K1 ∧
  (∃ a : ℕ, Nat.card ka1 = p ^ a ∧ a ∣ F') ∧ (∃ ζ : K1, IsPrimitiveRoot ζ l) ∧
  ∃ S1 : Set (ValuationSubring K1), S1.Finite ∧ ∃ n1 : ℕ, 3 ≤ n1 ∧
  ∃ (bU1 : PointsAtPlaces p K1 n1) (kl1 : KummerFamily K1 n1), IsEquivariantPoints p S1 bU1 ∧ IsKummerFamily p l S1 bU1 kl1 ∧
    RepAtU p l K1 S1 n1 bU1 ∧ ∃ ι : HE.Cl K1 ≃ₐ[K] HE.Cl K, moebiusRootsOfUnityLink p N S S1 bU bU1 x ι

def tripleAlternative (p l : ℕ) (V : Ultrafilter ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n)
    (x : Fin n × Fin n × Fin n) : Prop :=
  (∃ Z : Finset (HR.kF (K := K) p), ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, GenusZeroPrimeToP.xOf (bU u) x ∈ Z) ∨
  ∃ (y : HE.Cl K) (H : Subgroup (HE.GK K)), y ≠ 0 ∧ IsOpen (H : Set (HE.GK K)) ∧
  (∀ h ∈ H, h y = y) ∧ ∃ Si : Set (ValuationSubring K), Si.Finite ∧ S ⊆ Si ∧
  ∀ᶠ b in (V : Filter ℕ), ∃ (f M : ℕ), 0 < f ∧ ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∀ d : ℕ, HE.DegIs p u d →
    d ∣ orderOf (p : ZMod (l ^ b)) → ∃ (a : ℕ) (v : HR.kF (K := K) p),
      GenusZeroPrimeToP.RedEq p u (some (y ^ (p ^ M))) (some v) ∧
      (v ^ ((p ^ f) ^ a) = GenusZeroPrimeToP.xOf (bU u) x ∨ v ^ ((p ^ f) ^ a) * GenusZeroPrimeToP.xOf (bU u) x = 1)

def existsCoverAtPrimePowers : Prop :=
  CofN fun p l K _ _E _ _ _ π n c S => ∀ (bU : PointsAtPlaces p K n) (kl : KummerFamily K n), alignedEquivariantPoints p l π c S bU →
    IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → KummerDatumAtPlaces p l π c S bU kl →
    ∃ F' : ℕ, 1 ≤ F' ∧ ∀ k : ℕ, 2 ≤ k → ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, coverConditionAtTriple p l S bU F' (l ^ k) x

def existsUniformKummerExponent : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l → ∃ g : ℕ, 1 ≤ g ∧ ¬ p ∣ g ∧
  ∀ n : ℕ, 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  (∃ ζ : K, IsPrimitiveRoot ζ l) → ∀ (S : Set (ValuationSubring K)), S.Finite →
  ∀ (bU : PointsAtPlaces p K n) (kl : KummerFamily K n), IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → RepAtU p l K S n bU →
    kummerValuesWithExponent p l g S bU kl

def tripleAlternativeOfMoebiusLink : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (S : Set (ValuationSubring K)), S.Finite → ∀ bU : PointsAtPlaces p K n, IsEquivariantPoints p S bU →
  ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ (g F' k : ℕ), 1 ≤ g → ¬ p ∣ g → 2 * F' * g + 3 < l ^ k →
  ∀ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ Filter.cofinite →
  ∀ (ka1 K1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Field K1] [Algebra ka1 K1]
    [Algebra K K1], B.IsFunField ka1 K1 → FiniteDimensional K K1 →
  (∃ a : ℕ, Nat.card ka1 = p ^ a ∧ a ∣ F') → (∃ ζ : K1, IsPrimitiveRoot ζ l) →
  ∀ (S1 : Set (ValuationSubring K1)), S1.Finite → ∀ (n1 : ℕ), 3 ≤ n1 →
  ∀ (bU1 : PointsAtPlaces p K1 n1) (kl1 : KummerFamily K1 n1), IsEquivariantPoints p S1 bU1 → IsKummerFamily p l S1 bU1 kl1 →
    kummerValuesWithExponent p l g S1 bU1 kl1 → ∀ ι : HE.Cl K1 ≃ₐ[K] HE.Cl K, moebiusRootsOfUnityLink p (l ^ k) S S1 bU bU1 x ι →
    tripleAlternative p l V S bU x

def pointsOfTripleAlternatives : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (S : Set (ValuationSubring K)), S.Finite → ∀ (bU : PointsAtPlaces p K n) (kl : KummerFamily K n),
    IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → ∀ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ Filter.cofinite →
    (∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, tripleAlternative p l V S bU x) → GeometricKummerDichotomy p l S bU kl

def equivariantKummerDatumStatement : Prop :=
  CofN fun p l K _ E _ _ _ π n c S => ∀ (bU : PointsAtPlaces p K n) (kl : KummerFamily K n),
    IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → KummerDatumAtPlaces p l π c S bU kl → GeometricKummerDichotomy p l S bU kl →
    ∃ a : Fin n → Option (HE.Cl K), HR.PtNorm a ∧ (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) ∧
      ∃ al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker, HR.Mark π.ker c l a al ∧
        ∀ (g : HE.GK K) (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a), HR.FixesLineCoordinate l a gh →
          (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)) →
          ∃ e : E, π e = g ∧ HR.Rel π.ker l a gh al e

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
