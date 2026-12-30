import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.HyperellipticStatement

universe u

namespace PadicSections

namespace H

def testPts (L : Type u) [Field L] : Set (L × L) :=
  {q | q.2 ^ 2 = q.1 ^ 8 + 14 * q.1 ^ 4 + 1}

def TestCurveFinitePoints : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L], (testPts L).Finite

def ReductionToTestCurve : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (f : Polynomial K), Squarefree f → 5 ≤ f.natDegree →
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (Φ : K × K → Option (L × L)),
      (∀ q : K × K, q.2 ^ 2 = f.eval q.1 → ∀ c, Φ q = some c → c ∈ testPts L) ∧
      ∀ o : Option (L × L), {q : K × K | q.2 ^ 2 = f.eval q.1 ∧ Φ q = o}.Finite

theorem top_of_stages (hR : ReductionToTestCurve.{u}) (hT : TestCurveFinitePoints.{u}) : HyperellipticFinitelyManySolutions.{u} := by
  intro K _ _ f hf hd
  obtain ⟨L, _, _, Φ, hΦ, exists_place_above₆⟩ := hR K f hf hd
  set X : Set (K × K) := {q | q.2 ^ 2 = f.eval q.1}
  have himg : (Φ '' X).Finite := by
    have : Φ '' X ⊆ insert none (Option.some '' testPts L) := by
      rintro _ ⟨q, hq, rfl⟩
      cases h : Φ q with
      | none => exact Set.mem_insert _ _
      | some c => exact Set.mem_insert_of_mem _ ⟨c, hΦ q hq c h, rfl⟩
    exact ((hT L).image _).insert none |>.subset this
  have : X ⊆ ⋃ o ∈ Φ '' X, {q : K × K | q.2 ^ 2 = f.eval q.1 ∧ Φ q = o} := by
    intro q hq
    exact Set.mem_biUnion ⟨q, hq, rfl⟩ ⟨hq, rfl⟩
  exact (himg.biUnion fun o _ => exists_place_above₆ o).subset this

end H

end PadicSections
