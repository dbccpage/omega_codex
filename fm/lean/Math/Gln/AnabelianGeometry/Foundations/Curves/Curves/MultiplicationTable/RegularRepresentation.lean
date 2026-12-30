import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements

noncomputable section

universe v

namespace PadicSections
namespace V

open Polynomial

variable {K : Type v} [Field K] {m : ℕ}

def TableLeftMulMatrix (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → K[X]) (i : Fin (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] :=
  Matrix.of fun t k => c i k t

theorem tableLeftMulMatrix_mul (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → K[X])
    (hA : ∀ i j l t, ∑ k, c i j k * c k l t = ∑ k, c j l k * c i k t) (i j : Fin (m + 1)) :
    TableLeftMulMatrix c i * TableLeftMulMatrix c j =
      ∑ k, algebraMap K[X] (Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) (c i j k) * TableLeftMulMatrix c k := by
  refine Matrix.ext fun t l => ?_
  simp only [Matrix.mul_apply, Matrix.sum_apply, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul,
    TableLeftMulMatrix, Matrix.of_apply]
  rw [hA i j l t]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem tableLeftMulMatrix_zero (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → K[X])
    (hU : ∀ j k : Fin (m + 1), c 0 j k = if j = k then 1 else 0) : TableLeftMulMatrix c 0 = 1 := by
  refine Matrix.ext fun t k => ?_
  simp only [TableLeftMulMatrix, Matrix.of_apply, hU, Matrix.one_apply]
  rcases eq_or_ne t k with rfl | h
  · simp
  · simp [h, h.symm]

theorem tableLeftMulMatrix_mul_comm (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → K[X])
    (hC : ∀ i j k, c i j k = c j i k)
    (hA : ∀ i j l t, ∑ k, c i j k * c k l t = ∑ k, c j l k * c i k t) :
    ∀ a ∈ insert (algebraMap K[X] (Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) X)
        (Set.range (TableLeftMulMatrix c)),
      ∀ b ∈ insert (algebraMap K[X] (Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) X)
        (Set.range (TableLeftMulMatrix c)), a * b = b * a := by
  intro a ha b hb
  rcases ha with rfl | ⟨i, rfl⟩
  · exact Algebra.commutes _ _
  rcases hb with rfl | ⟨j, rfl⟩
  · exact (Algebra.commutes _ _).symm
  rw [tableLeftMulMatrix_mul c hA, tableLeftMulMatrix_mul c hA]
  exact Finset.sum_congr rfl fun k _ => by rw [hC i j k]


theorem linearIndependent_mulTableMonomial_of_assoc (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → K[X])
    (hC : ∀ i j k, c i j k = c j i k)
    (hU : ∀ j k : Fin (m + 1), c 0 j k = if j = k then 1 else 0)
    (hA : ∀ i j l t, ∑ k, c i j k * c k l t = ∑ k, c j l k * c i k t) :
    LinearIndependent K (MulTableMonomial K m c) := by
  classical
  let s : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) :=
    insert (algebraMap K[X] (Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) X) (Set.range (TableLeftMulMatrix c))
  let _ : CommRing (Algebra.adjoin K s) := Algebra.adjoinCommRingOfComm K (fun a_ ha_ b_ hb_ _ => ((tableLeftMulMatrix_mul_comm c hC hA)) a_ ha_ b_ hb_)
  let g : MulTableVar m → Algebra.adjoin K s := fun v => match v with
    | none => ⟨algebraMap K[X] (Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) X,
        Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    | some i => ⟨TableLeftMulMatrix c i, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  let Φ : MvPolynomial (MulTableVar m) K →ₐ[K] Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] :=
    (Algebra.adjoin K s).val.comp (MvPolynomial.aeval g)
  have hΦn : Φ (MvPolynomial.X none) = algebraMap K[X] (Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) X := by
    simp [Φ, g]
  have hΦs : ∀ i, Φ (MvPolynomial.X (some i)) = TableLeftMulMatrix c i := fun i => by simp [Φ, g]
  have hΦp : ∀ p : K[X], Φ (p.eval₂ MvPolynomial.C (MvPolynomial.X none)) =
      algebraMap K[X] (Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) p := by
    intro p
    have e : p.eval₂ MvPolynomial.C (MvPolynomial.X none) =
        Polynomial.aeval (MvPolynomial.X none : MvPolynomial (MulTableVar m) K) p := by
      rw [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]
    rw [e, ← Polynomial.aeval_algHom_apply, hΦn, Polynomial.aeval_algebraMap_apply,
      Polynomial.aeval_X_left, AlgHom.id_apply]
  have hle : MulTableRelations K m c ≤ RingHom.ker Φ := by
    unfold MulTableRelations
    rw [Ideal.span_le]
    rintro y (rfl | ⟨⟨i, j⟩, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, hΦs, tableLeftMulMatrix_zero c hU, sub_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_sum, hΦs, hΦs,
        tableLeftMulMatrix_mul c hA, sub_eq_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hΦp, hΦs]
  let Ψ := Ideal.Quotient.liftₐ (MulTableRelations K m c) Φ fun a ha => (RingHom.mem_ker).1 (hle ha)
  let col : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] →ₗ[K] (Fin (m + 1) → K[X]) :=
    { toFun := fun M t => M t 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let b := (Polynomial.basisMonomials K).smulTower (Pi.basisFun K[X] (Fin (m + 1)))
  have e1 : ∀ a i, Ψ (MulTableMonomial K m c (a, i)) =
      algebraMap K[X] (Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) (X ^ a) * TableLeftMulMatrix c i := by
    intro a i
    show Φ (MvPolynomial.X none ^ a * MvPolynomial.X (some i)) = _
    rw [map_mul, map_pow, hΦn, hΦs, map_pow]
  refine LinearIndependent.of_comp (col.comp Ψ.toLinearMap) ?_
  convert b.linearIndependent using 1
  funext ⟨a, i⟩
  funext t
  show (Ψ (MulTableMonomial K m c (a, i))) t 0 = b (a, i) t
  rw [e1, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul]
  simp only [b, Module.Basis.smulTower_apply, Polynomial.coe_basisMonomials, Pi.basisFun_apply,
    Pi.smul_apply, smul_eq_mul, TableLeftMulMatrix, Matrix.of_apply, hC i 0 t, hU, Pi.single_apply,
    Polynomial.X_pow_eq_monomial]
  rcases eq_or_ne t i with rfl | h
  · simp
  · simp [h, h.symm]

theorem tableMonomialsIndependent_holds : TableMonomialsIndependent.{0} := by
  intro K _ m c hc
  exact linearIndependent_mulTableMonomial_of_assoc c hc.1 hc.2.1 hc.2.2

end V
end PadicSections
