import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable

noncomputable section

namespace PadicSections
namespace V

section
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] {m : ℕ}

def TableMonomial (x : R) (om : Fin (m + 1) → R) (a : ℕ × Fin (m + 1)) : R := x ^ a.1 * om a.2

def TableMonomialSpan (K : Type*) [Field K] [Algebra K R] (x : R) (om : Fin (m + 1) → R) :
    Submodule K R :=
  Submodule.span K (Set.range (TableMonomial x om))

variable {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K} {x : R} {om : Fin (m + 1) → R}

theorem tableMonomial_mem (a : ℕ × Fin (m + 1)) : TableMonomial x om a ∈ TableMonomialSpan K x om :=
  Submodule.subset_span ⟨a, rfl⟩

theorem pow_mul_tableMonomial_mem_span (n : ℕ) (a : ℕ × Fin (m + 1)) :
    x ^ n * TableMonomial x om a ∈ TableMonomialSpan K x om := by
  have : x ^ n * TableMonomial x om a = TableMonomial x om (a.1 + n, a.2) := by
    simp only [TableMonomial, pow_add]; ring
  rw [this]; exact tableMonomial_mem _

theorem eval_mul_tableMonomial_mem_tableMonomialSpan (p : Polynomial K) (a : ℕ × Fin (m + 1)) :
    p.eval₂ (algebraMap K R) x * TableMonomial x om a ∈ TableMonomialSpan K x om := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, add_mul]; exact add_mem hp hq
  | monomial n r =>
    rw [Polynomial.eval₂_monomial, mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (pow_mul_tableMonomial_mem_span n a)

theorem tableMonomial_mul (hr : SatisfiesMulTable (algebraMap K R) c x om) (a b : ℕ × Fin (m + 1)) :
    TableMonomial x om a * TableMonomial x om b ∈ TableMonomialSpan K x om := by
  have : TableMonomial x om a * TableMonomial x om b =
      ∑ k, (c a.2 b.2 k).eval₂ (algebraMap K R) x * TableMonomial x om (a.1 + b.1, k) := by
    simp only [TableMonomial]
    rw [show x ^ a.1 * om a.2 * (x ^ b.1 * om b.2) = x ^ (a.1 + b.1) * (om a.2 * om b.2) by
      rw [pow_add]; ring, hr.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [this]
  exact Submodule.sum_mem _ fun k _ => eval_mul_tableMonomial_mem_tableMonomialSpan _ _

theorem mul_mem_tableMonomialSpan (hr : SatisfiesMulTable (algebraMap K R) c x om) {y z : R}
    (hy : y ∈ TableMonomialSpan K x om) (hz : z ∈ TableMonomialSpan K x om) :
    y * z ∈ TableMonomialSpan K x om := by
  induction hy using Submodule.span_induction with
  | mem y hy' =>
    obtain ⟨a, rfl⟩ := hy'
    induction hz using Submodule.span_induction with
    | mem z hz' => obtain ⟨b, rfl⟩ := hz'; exact tableMonomial_mul hr a b
    | zero => simp
    | add z w _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul r z _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | zero => simp
  | add y w _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul r y _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

theorem one_mem_tableMonomialSpan (hr : SatisfiesMulTable (algebraMap K R) c x om) :
    (1 : R) ∈ TableMonomialSpan K x om := by
  have : TableMonomial x om (0, 0) = 1 := by simp [TableMonomial, hr.1]
  rw [← this]; exact tableMonomial_mem _

theorem toSubmodule_adjoin_eq_tableMonomialSpan (hr : SatisfiesMulTable (algebraMap K R) c x om) :
    Subalgebra.toSubmodule (Algebra.adjoin K (insert x (Set.range om))) = TableMonomialSpan K x om := by
  apply le_antisymm
  · let T : Subalgebra K R := (TableMonomialSpan K x om).toSubalgebra (one_mem_tableMonomialSpan hr)
      (fun _ _ hy hz => mul_mem_tableMonomialSpan hr hy hz)
    have hle : Algebra.adjoin K (insert x (Set.range om)) ≤ T := by
      rw [Algebra.adjoin_le_iff]
      rintro y (hy | ⟨i, rfl⟩)
      · have : TableMonomial x om (1, 0) = y := by
          rw [Set.mem_singleton_iff.1 hy]; simp [TableMonomial, hr.1]
        show _ ∈ TableMonomialSpan K x om
        rw [← this]; exact tableMonomial_mem _
      · have : TableMonomial x om (0, i) = om i := by simp [TableMonomial]
        show _ ∈ TableMonomialSpan K x om
        rw [← this]; exact tableMonomial_mem _
    intro y hy
    exact hle hy
  · rw [TableMonomialSpan, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨a.2, rfl⟩))

end

end V
end PadicSections
