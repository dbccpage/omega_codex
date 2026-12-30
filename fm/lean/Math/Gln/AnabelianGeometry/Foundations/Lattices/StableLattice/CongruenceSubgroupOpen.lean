import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DeterminantSquareRoot.NormOfPrime

set_option linter.unusedSectionVars false

noncomputable section

namespace PadicSections
namespace G
namespace StableLatticeCongruenceOpen

open FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] {m : Type} [Fintype m] [DecidableEq m]

theorem sum_le {r : ℝ} (hr : 0 ≤ r) (f : m → EllAdicAlgClosure l) (h : ∀ t, ‖f t‖ ≤ r) : ‖∑ t, f t‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun t _ => h t

def cong (V : G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (hV : ∀ g i k, ‖(V g).val i k‖ ≤ 1) (r : ℝ) (hr : 0 ≤ r) :
    Subgroup G where
  carrier := {u | ∀ i k, ‖((V u).val - 1) i k‖ ≤ r}
  one_mem' := by intro i k; simp [hr]
  mul_mem' := by
    intro u v hu hv i k
    have e : (V (u * v)).val - 1 = ((V u).val - 1) * (V v).val + ((V v).val - 1) := by
      rw [map_mul, Units.val_mul]; noncomm_ring
    rw [e, Matrix.add_apply, Matrix.mul_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (sum_le hr _ fun t => ?_) (hv i k))
    rw [norm_mul]
    calc ‖((V u).val - 1) i t‖ * ‖(V v).val t k‖ ≤ r * 1 :=
          mul_le_mul (hu i t) (hV v t k) (norm_nonneg _) hr
      _ = r := mul_one r
  inv_mem' := by
    intro u hu i k
    have hinv : (V u⁻¹).val * (V u).val = 1 := by rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    have e : (V u⁻¹).val - 1 = -((V u⁻¹).val * ((V u).val - 1)) := by
      rw [mul_sub, hinv, mul_one]; abel
    rw [e, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
    refine sum_le hr _ fun t => ?_
    rw [norm_mul]
    calc ‖(V u⁻¹).val i t‖ * ‖((V u).val - 1) t k‖ ≤ 1 * r :=
          mul_le_mul (hV _ i t) (hu t k) (norm_nonneg _) zero_le_one
      _ = r := one_mul r

theorem cong_open (V : G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (hV : ∀ g i k, ‖(V g).val i k‖ ≤ 1)
    (hc : ∀ i k, Continuous fun g => (V g).val i k) (r : ℝ) (hr : 0 < r) :
    IsOpen ((cong V hV r hr.le : Subgroup G) : Set G) := by
  have e : ((cong V hV r hr.le : Subgroup G) : Set G) =
      ⋂ i, ⋂ k, (fun g => (V g).val i k) ⁻¹' Metric.closedBall ((1 : Matrix m m (EllAdicAlgClosure l)) i k) r := by
    ext u
    simp only [Set.mem_iInter, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    rfl
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
    (IsUltrametricDist.isOpen_closedBall _ hr.ne').preimage (hc i k)

end StableLatticeCongruenceOpen
end G
end PadicSections
