import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.FrobeniusPeriodicSubfield
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace G
namespace ConstantFieldCharP

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

instance charP_closure : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p

theorem constantField_eq : HR.kF (K := K) p = FrobeniusPeriodicSubfield.sub (F := HE.Cl K) p := by
  unfold HR.kF
  have : HE.kSet (K := K) p = (FrobeniusPeriodicSubfield.sub (F := HE.Cl K) p : Set (HE.Cl K)) := rfl
  rw [this, Subfield.closure_eq]

theorem mem_constantField {x : HE.Cl K} : x ∈ HR.kF (K := K) p ↔ ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  rw [constantField_eq]; exact FrobeniusPeriodicSubfield.mem_sub p

instance charP_constantField : CharP (HR.kF (K := K) p) p :=
  ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff (HE.Cl K) p]
    constructor
    · intro h; simpa using congrArg (HR.kF (K := K) p).subtype h
    · intro h; apply (HR.kF (K := K) p).subtype_injective; simpa using h⟩

theorem isAlgClosed : IsAlgClosed (HR.kF (K := K) p) := by
  apply IsAlgClosed.of_exists_root
  intro P hm _
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (P.map (HR.kF (K := K) p).subtype) (by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible ‹_›).ne')
  have hP0 : P.map (HR.kF (K := K) p).subtype ≠ 0 := Polynomial.map_ne_zero hm.ne_zero
  have hmem := FrobeniusPeriodicSubfield.mem_of_root (F := HE.Cl K) p hP0 (fun n => by
    rw [Polynomial.coeff_map, ← constantField_eq]; exact (P.coeff n).2) hy
  rw [← constantField_eq] at hmem
  refine ⟨⟨y, hmem⟩, ?_⟩
  apply (HR.kF (K := K) p).subtype_injective
  rw [map_zero, ← hy, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (p := P) (HR.kF (K := K) p).subtype ⟨y, hmem⟩).symm

theorem constantField_isAlgebraicOverFiniteField : PadicSections.V.IsAlgebraicOverFiniteField (HR.kF (K := K) p) := by
  intro x
  obtain ⟨n, hn, hx⟩ := (mem_constantField p).1 x.2
  have hlt : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]; exact_mod_cast hlt
  · have hx' : x ^ (p ^ n) = x := Subtype.ext (by simpa using hx)
    simp [hx']

theorem l_ne {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) : (l : HR.kF (K := K) p) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff _ p] at h
  exact hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hl).1 h).symm

end ConstantFieldCharP
end G
end PadicSections
