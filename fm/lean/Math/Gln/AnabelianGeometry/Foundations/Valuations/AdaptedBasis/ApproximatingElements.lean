import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.ReducedCoordinates
import Gln.AnabelianGeometry.Foundations.Valuations.TraceAtPlace.DiscreteValuationRings

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] (A : ValuationSubring F)
  (S : Finset (ValuationSubring L)) (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap F L) = A)

def residueDegreeAbove (B : ValuationSubring L) : ℕ :=
  if h : B ∈ S then residueDegreeOver A B ((hS B).1 h) else 0

variable (hfd : ∀ O' (h : O' ∈ S), letI := (residueFieldMapOver₂ A O' ((hS O').1 h)).toAlgebra
    FiniteDimensional (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField O'))

def residueBasisAbove (B : ValuationSubring L) (h : B ∈ S) :
    letI := (residueFieldMapOver₂ A B ((hS B).1 h)).toAlgebra
    Module.Basis (Fin (residueDegreeAbove A S hS B)) (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) :=
  letI := (residueFieldMapOver₂ A B ((hS B).1 h)).toAlgebra
  haveI := hfd B h
  (Module.finBasis (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)).reindex
    (finCongr (by rw [residueDegreeAbove, dif_pos h]; rfl))

def residueBasisLift (B : ValuationSubring L) (l : ℕ) : L :=
  if h : B ∈ S ∧ l < residueDegreeAbove A S hS B then
    (((Classical.choose (IsLocalRing.residue_surjective (residueBasisAbove A S hS hfd B h.1 ⟨l, h.2⟩))) : B) : L)
  else 0

theorem residueBasisLift_mem (B : ValuationSubring L) (l : ℕ) (h : B ∈ S) : residueBasisLift A S hS hfd B l ∈ B := by
  unfold residueBasisLift
  split_ifs with h'
  · exact (Classical.choose (IsLocalRing.residue_surjective (residueBasisAbove A S hS hfd B h'.1 ⟨l, h'.2⟩))).2
  · exact B.zero_mem

theorem residue_residueBasisLift_eq (B : ValuationSubring L) (h : B ∈ S) (l : ℕ) (hl : l < residueDegreeAbove A S hS B) :
    residueOrZero₂ B (residueBasisLift A S hS hfd B l) = residueBasisAbove A S hS hfd B h ⟨l, hl⟩ := by
  have hmem := residueBasisLift_mem A S hS hfd B l h
  rw [residueOrZero_of_mem B hmem]
  have hspec := Classical.choose_spec (IsLocalRing.residue_surjective (residueBasisAbove A S hS hfd B h ⟨l, hl⟩))
  rw [← hspec]
  congr 1
  apply Subtype.ext
  show residueBasisLift A S hS hfd B l = _
  rw [residueBasisLift, dif_pos ⟨h, hl⟩]

end

theorem valuation_algebraMap_lt_one_of_comap_eq {F L : Type} [Field F] [Field L] [Algebra F L] (A : ValuationSubring F)
    (B : ValuationSubring L) (hB : B.comap (algebraMap F L) = A) {t : F} (ht0 : t ≠ 0)
    (ht : A.valuation t < 1) : B.valuation (algebraMap F L t) < 1 := by
  have htA : t ∈ A := A.mem_of_valuation_le_one _ ht.le
  have hTB : algebraMap F L t ∈ B := by
    have : t ∈ B.comap (algebraMap F L) := by rw [hB]; exact htA
    exact this
  rcases B.valuation_lt_one_or_eq_one ⟨_, hTB⟩ with h | h
  · exact h
  · exfalso
    have hT0 : algebraMap F L t ≠ 0 := (map_ne_zero _).mpr ht0
    have hinvB : (algebraMap F L t)⁻¹ ∈ B := by
      apply B.mem_of_valuation_le_one
      rw [map_inv₀]; show (B.valuation (algebraMap F L t))⁻¹ ≤ 1
      rw [show B.valuation (algebraMap F L t) = 1 from h, inv_one]
    have hinvA : t⁻¹ ∈ A := by
      rw [← hB]; show algebraMap F L t⁻¹ ∈ B; rw [map_inv₀]; exact hinvB
    have hu : IsUnit (⟨t, htA⟩ : A) :=
      IsUnit.of_mul_eq_one (b := (⟨t⁻¹, hinvA⟩ : A)) (Subtype.ext (mul_inv_cancel₀ ht0))
    exact (ne_of_lt ht) ((A.valuation_eq_one_iff _).mp hu)

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] (t : F) (S : Finset (ValuationSubring L))
  (e : ValuationSubring L → ℕ)

def uniformizerAbove (hπ : ∀ O' ∈ S, ∃ π : L, O'.valuation π < 1 ∧
      (∀ y : L, O'.valuation y < 1 → O'.valuation y ≤ O'.valuation π) ∧
      O'.valuation (algebraMap F L t) = O'.valuation π ^ e O')
    (B : ValuationSubring L) : L :=
  if h : B ∈ S then Classical.choose (hπ B h) else 0

theorem uniformizerAbove_spec (hπ : ∀ O' ∈ S, ∃ π : L, O'.valuation π < 1 ∧
      (∀ y : L, O'.valuation y < 1 → O'.valuation y ≤ O'.valuation π) ∧
      O'.valuation (algebraMap F L t) = O'.valuation π ^ e O')
    (B : ValuationSubring L) (h : B ∈ S) :
    B.valuation (uniformizerAbove t S e hπ B) < 1 ∧
      (∀ y : L, B.valuation y < 1 → B.valuation y ≤ B.valuation (uniformizerAbove t S e hπ B)) ∧
      B.valuation (algebraMap F L t) = B.valuation (uniformizerAbove t S e hπ B) ^ e B := by
  rw [uniformizerAbove, dif_pos h]
  exact Classical.choose_spec (hπ B h)

def approximatingElement (ht0 : t ≠ 0) (hU : ∀ O ∈ S, isDiscreteWithNonunit O (algebraMap F L t)) (B : ValuationSubring L) (y : L) : L :=
  if h : B ∈ S ∧ y ∈ B then
    Classical.choose (exists_simultaneous_approximation_dvr ((map_ne_zero _).mpr ht0) S hU B h.1 y h.2 1)
  else 0

theorem approximatingElement_spec (ht0 : t ≠ 0) (hU : ∀ O ∈ S, isDiscreteWithNonunit O (algebraMap F L t)) (B : ValuationSubring L)
    (y : L) (hB : B ∈ S) (hy : y ∈ B) :
    (∀ C ∈ S, approximatingElement t S ht0 hU B y ∈ C) ∧
      B.valuation (approximatingElement t S ht0 hU B y - y) ≤ B.valuation (algebraMap F L t) ∧
      ∀ C ∈ S, C ≠ B → C.valuation (approximatingElement t S ht0 hU B y) ≤ C.valuation (algebraMap F L t) := by
  rw [approximatingElement, dif_pos ⟨hB, hy⟩]
  have := Classical.choose_spec (exists_simultaneous_approximation_dvr ((map_ne_zero _).mpr ht0) S hU B hB y hy 1)
  simpa only [pow_one] using this

end
