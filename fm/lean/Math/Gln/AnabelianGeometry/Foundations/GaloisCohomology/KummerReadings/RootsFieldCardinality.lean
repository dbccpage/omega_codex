import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FiniteLevel
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.CoefficientLevel
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FrobeniusRoots

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (p l : ℕ) [hp : Fact p.Prime] (D : Datum K)

theorem finite_rootsField [CharP D.Om p] (hl : l.Prime) (hpl : p ≠ l) (b : ℕ) :
    Finite (rootsField D.Om l b) := by
  have h1 := finite_rootsField_of_one_le p l D hp.out hl hpl (b + 1) (by omega)
  have hle := rootsField_mono₃ l D b (b + 1) (by omega)
  have hf : ((rootsField D.Om l (b + 1) : Subfield D.Om) : Set D.Om).Finite := Set.toFinite _
  exact (hf.subset hle).to_subtype

theorem card_rootsField_eq_pow [CharP D.Om p] (hl : l.Prime) (hpl : p ≠ l) (b : ℕ) :
    Qb l D b = p ^ (abOf p l D b : ℕ) := by
  have := finite_rootsField p l D hl hpl b
  let _ : Fintype (rootsField D.Om l b) := Fintype.ofFinite _
  have hch : CharP (rootsField D.Om l b) p :=
    RingHom.charP (algebraMap (rootsField D.Om l b) D.Om) (algebraMap (rootsField D.Om l b) D.Om).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card (rootsField D.Om l b) p
  have hQ : Qb l D b = p ^ (n : ℕ) := by
    unfold Qb; rw [Nat.card_eq_fintype_card, hn]
  unfold abOf
  rw [hQ, Nat.log_pow hp.out.one_lt, Nat.toPNat'_coe, if_pos n.pos]

end G
end PadicSections
