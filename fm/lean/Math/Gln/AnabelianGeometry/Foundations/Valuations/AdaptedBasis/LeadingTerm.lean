import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.Approximation
import Gln.AnabelianGeometry.Foundations.Valuations.TraceAtPlace.DiscreteValuationRings
import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.Residues

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem valuation_pow_mul_unit_add_eq {L : Type} [Field L] (B : ValuationSubring L) {p u r : L} (j : ℕ)
    (hp0 : p ≠ 0) (hp : B.valuation p < 1) (hu : B.valuation u = 1)
    (hr : B.valuation r ≤ B.valuation p ^ (j + 1)) :
    B.valuation (p ^ j * u + r) = B.valuation p ^ j := by
  have hv0 : B.valuation p ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
  have h1 : B.valuation (p ^ j * u) = B.valuation p ^ j := by rw [map_mul, map_pow, hu, mul_one]
  have h2 : B.valuation r < B.valuation (p ^ j * u) := by
    rw [h1]
    calc B.valuation r ≤ B.valuation p ^ (j + 1) := hr
      _ = B.valuation p ^ j * B.valuation p := pow_succ _ _
      _ < B.valuation p ^ j * 1 :=
          mul_lt_mul_of_pos_left hp (pow_pos (zero_lt_iff.2 hv0) _)
      _ = B.valuation p ^ j := mul_one _
  rw [Valuation.map_add_eq_of_lt_left _ h2, h1]

theorem residue_basis_combination_ne_zero {F L : Type} [Field F] [Field L] [Algebra F L] (A : ValuationSubring F)
    (B : ValuationSubring L) (hB : B.comap (algebraMap F L) = A) {ι : Type} [Fintype ι]
    (β : letI := (residueFieldMapOver₂ A B hB).toAlgebra
      Module.Basis ι (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B))
    (bt : ι → L) (hbt : ∀ l, bt l ∈ B) (hbr : ∀ l, residueOrZero₂ B (bt l) = β l)
    (a : ι → F) (ha : ∀ l, a l ∈ A) (hnz : ∃ l, A.valuation (a l) = 1) :
    B.valuation (∑ l, algebraMap F L (a l) * bt l) = 1 := by
  letI := (residueFieldMapOver₂ A B hB).toAlgebra
  have hmem : ∀ l, algebraMap F L (a l) * bt l ∈ B := fun l =>
    B.mul_mem _ _ (by
      have : a l ∈ B.comap (algebraMap F L) := by rw [hB]; exact ha l
      exact this) (hbt l)
  have hsum : ∑ l, algebraMap F L (a l) * bt l ∈ B := B.sum_mem (fun l _ => hmem l)
  rcases B.valuation_lt_one_or_eq_one ⟨_, hsum⟩ with h | h
  · exfalso
    have hres : residueOrZero₂ B (∑ l, algebraMap F L (a l) * bt l) = 0 := by
      rw [residueOrZero_of_mem B hsum, IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff]
      exact h
    rw [residueOrZero_sum B _ _ hmem] at hres
    have hterm : ∀ l, residueOrZero₂ B (algebraMap F L (a l) * bt l) =
        IsLocalRing.residue A ⟨a l, ha l⟩ • β l := fun l => by
      rw [show algebraMap F L (a l) = algebraMap F L ((⟨a l, ha l⟩ : A) : F) from rfl,
        residueOrZero_algebraMap_mul A B hB ⟨a l, ha l⟩ (hbt l), hbr l, Algebra.smul_def]
      rfl
    simp only [hterm] at hres
    have hli := β.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    have h0 := hli _ hres
    obtain ⟨l, hl⟩ := hnz
    have := h0 l
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at this
    exact absurd hl (ne_of_lt this)
  · exact h
