import Aleph.Sciences.Quantum.DerivationDagQMClosure
import Aleph.«0.4.1.0.0.IntegerCochains»
import Aleph.«0.4.1.1.0.CirculationBounds»

namespace Reasoning.GradeOne.ConstructiveBounds

open QuantumMechanics.DerivationDagQMClosure
open MSSN.Level17

-- OWE-4363
theorem harmonic_coboundary :
    (type_of% exact_harmonic_orthogonal) ∧ (type_of% exact_harmonic_flow_vanishes) := by
  constructor
  · intro a b h hh
    have he : h.e1 = h.e2 := Int.sub_eq_zero.mp hh.2
    change (b-a)*h.e1 + (a-b)*h.e2 + 0*h.e3 = 0
    have cancel : b-a + (a-b) = 0 := by omega
    rw [he, ← Int.add_mul, cancel, Int.zero_mul, Int.zero_mul]
    rfl
  · intro a b hh
    have h : b-a = a-b := Int.sub_eq_zero.mp hh.2
    change b-a = 0 ∧ a-b = 0
    constructor <;> omega

-- OWE-4427
theorem two_slice_gate :
    type_of% ds_qm032_feynman_refinement_compatibility_terminalizer_and_two_slice_action := by
  intro u v w x y z k r c
  exact ⟨by decide, Int.sub_eq_zero.symm, Bool.and_eq_true_iff, rfl, rfl⟩

-- OWE-4428
theorem exchange_and_gate :
    type_of% ds_qm073_diagonal_exchange_suppression_and_bell_three_clause_obstruction := by
  intro c l m q
  refine ⟨⟨?_, by decide, by decide⟩, ?_, by decide, by decide⟩
  · constructor
    · intro h
      omega
    · rintro rfl
      rfl
  · cases l <;> cases m <;> cases q <;> decide

-- OWE-4433
theorem dirac_and_commutant (m p u v b : Int) :
    m + (-m) = 0 ∧ m*m+p*p = p*p+m*m ∧
    m*p+p*(-m) = 0 ∧ p*m+(-m)*p = 0 ∧ (u*b = b*v ↔ (u-v)*b = 0) := by
  refine ⟨Int.add_right_neg _,Int.add_comm _ _,?_,?_,?_⟩
  · rw [Int.mul_neg, Int.mul_comm p m, Int.add_right_neg]
  · rw [Int.neg_mul, Int.mul_comm p m, Int.add_right_neg]
  · rw [Int.sub_mul, Int.sub_eq_zero, Int.mul_comm v b]

-- OWE-4453
theorem three_sector_bound :
    type_of% signed_sqrt_density_lift_cauchy_schwarz := by
  intro a b c
  exact ⟨Int.add_nonneg (Int.add_nonneg (int_mul_self_nonneg _) (int_mul_self_nonneg _))
    (int_mul_self_nonneg _), by simp [sqDiffSum3]⟩

-- OWE-4472
theorem edgewise_additivity :
    type_of% l1_gs000_edgewise_l1_and_symmetry_collapse := by
  intro w v z a b
  simp [weightedL1Two, Nat.mul_add]

-- OWE-4608
theorem circulation : type_of% circulation_iff_divergence_free := by
  intro w
  change (w.e0 = w.e1 ∧ w.e1 = w.e2) ↔ (w.e2-w.e0 = 0 ∧ w.e0-w.e1 = 0 ∧ w.e1-w.e2 = 0)
  simp only [Int.sub_eq_zero]
  exact ⟨fun ⟨h,k⟩ => ⟨(h.trans k).symm,h,k⟩, fun h => h.2⟩

end Reasoning.GradeOne.ConstructiveBounds
