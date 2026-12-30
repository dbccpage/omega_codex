import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldCharacters.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Statements

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

abbrev cyclotomicLayerField (l b : ℕ) : IntermediateField K (HE.Cl K) := OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (cyclotomicFixingSubgroup (K := K) l b)

def CyclotomicLayerHeckeCharacters (p l : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n) : Prop :=
  ∃ G : ℕ, 1 ≤ G ∧ ∃ Si : Set (ValuationSubring K), Si.Finite ∧ S ⊆ Si ∧ ∃ b0 : ℕ,
  (∃ u0 ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∃ d0 : ℕ, HE.DegIs p u0 d0 ∧ d0 ∣ orderModPrimePow p l b0) ∧
  ∀ b : ℕ, b0 ≤ b → ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n,
  ∀ (kb : Subfield (cyclotomicLayerField (K := K) l b)) [Finite kb], B.IsFunField kb (cyclotomicLayerField (K := K) l b) →
  ∀ U : B.HPlace kb (cyclotomicLayerField (K := K) l b) → ValuationSubring (HE.Cl K),
    (∀ V, U V ≠ ⊤ ∧ (U V).comap (algebraMap (cyclotomicLayerField (K := K) l b) (HE.Cl K)) = V.1) →
  ∀ (a : cyclotomicLayerField (K := K) l b) (D : B.HDiv kb (cyclotomicLayerField (K := K) l b)), a ≠ 0 →
    B.IsDivOf kb (cyclotomicLayerField (K := K) l b) a D →
    (∀ V : B.HPlace kb (cyclotomicLayerField (K := K) l b),
      V.1.comap (algebraMap K (cyclotomicLayerField (K := K) l b)) ∈ Si → V.1.valuation (a - 1) < 1) →
    ∏ V ∈ D.support, (((GenusZeroPrimeToP.xOf (bU (U V)) x : HR.kF (K := K) p) : HE.Cl K) ^
      (G * l ^ valPowOrderSubOne p l b * ((Nat.card (IsLocalRing.ResidueField V.1) - 1) /
        (p ^ orderModPrimePow p l b - 1)))) ^ (D V) = 1

def CyclotomicLayerHeckeCharactersExist (RP : RepresentationClauseType) : Prop :=
  NoE fun p l K _ S n bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → RP p l K S n bU →
    CyclotomicLayerHeckeCharacters p l S bU

def GaloisCharactersOfHecke : Prop :=
  NoE fun p l _ _ S _ bU _ => IsEquivariantPoints p S bU → CyclotomicLayerHeckeCharacters p l S bU → CyclotomicLayerGaloisCharacters p l S bU

theorem cyclotomicGaloisCharactersExist_of_hecke (RP : RepresentationClauseType) (hH : CyclotomicLayerHeckeCharactersExist RP) (hG : GaloisCharactersOfHecke) : CyclotomicLayerGaloisCharactersExist RP := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK hC S hS bU kl hB hk hR
  exact hG p l n hp hl hpl hn ka K hK hC S hS bU kl hB
    (hH p l n hp hl hpl hn ka K hK hC S hS bU kl hB hk hR)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
