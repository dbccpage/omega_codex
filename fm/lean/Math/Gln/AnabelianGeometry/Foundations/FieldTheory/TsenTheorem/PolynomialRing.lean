import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FieldTheory.TsenTheorem.HomogeneousCoefficients

noncomputable section

namespace PadicSections
namespace G
namespace TsenPolynomialRing

open MvPolynomial

theorem natDegree_eval_le_of_isHomogeneous {k τ : Type} [Field k] [Fintype τ] (Q : MvPolynomial τ (Polynomial k))
    {n c s : ℕ} (hQ : Q.IsHomogeneous n) (hc : ∀ d, (coeff d Q).natDegree ≤ c)
    (y : τ → Polynomial k) (hy : ∀ i, (y i).natDegree ≤ s) :
    (eval y Q).natDegree ≤ n * s + c := by
  rw [CompatibilityTheory.MvPolynomial.eval_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hdeg : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hQ.degree_eq_sum_deg_support hd).symm
  have h2 : (∏ i, y i ^ d i).natDegree ≤ n * s := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i, (y i ^ d i).natDegree ≤ ∑ i, d i * s :=
          Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hy i))
      _ = n * s := by rw [← Finset.sum_mul, hdeg]
  have h3 := hc d
  omega

def polynomialOfCoeffVector {k τ : Type} [Field k] (s : ℕ) (z : τ × Fin (s + 1) → k) (i : τ) : Polynomial k :=
  ∑ u : Fin (s + 1), Polynomial.C (z (i, u)) * Polynomial.X ^ (u : ℕ)

theorem polynomialOfCoeffVector_natDeg {k τ : Type} [Field k] (s : ℕ) (z : τ × Fin (s + 1) → k) (i : τ) :
    (polynomialOfCoeffVector s z i).natDegree ≤ s := by
  unfold polynomialOfCoeffVector
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp u.2)

theorem polynomialOfCoeffVector_coeff {k τ : Type} [Field k] (s : ℕ) (z : τ × Fin (s + 1) → k) (i : τ)
    (u : Fin (s + 1)) : (polynomialOfCoeffVector s z i).coeff u = z (i, u) := by
  classical
  unfold polynomialOfCoeffVector
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single u]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h.symm)
  · simp

def genericPolynomialSubst {k τ : Type} [Field k] (s : ℕ) (i : τ) :
    MvPolynomial (τ × Fin (s + 1)) (Polynomial k) :=
  ∑ u : Fin (s + 1), C (Polynomial.X ^ (u : ℕ)) * X (i, u)

theorem genericPolynomialSubst_isHom {k τ : Type} [Field k] (s : ℕ) (i : τ) :
    (genericPolynomialSubst (k := k) s i).IsHomogeneous 1 := by
  unfold genericPolynomialSubst
  apply IsHomogeneous.sum
  intro u _
  exact isHomogeneous_C_mul_X _ _

theorem genericPolynomialSubst_eval {k τ : Type} [Field k] (s : ℕ) (z : τ × Fin (s + 1) → k) (i : τ) :
    eval (fun j => algebraMap k (Polynomial k) (z j)) (genericPolynomialSubst s i) = polynomialOfCoeffVector s z i := by
  unfold genericPolynomialSubst polynomialOfCoeffVector
  simp only [map_sum, map_mul, eval_C, eval_X, Polynomial.algebraMap_eq]
  apply Finset.sum_congr rfl
  intro u _
  ring


theorem mvPolynomial_eval_aeval_eq {A σ τ : Type} [CommRing A] (x : τ → A) (g : σ → MvPolynomial τ A)
    (φ : MvPolynomial σ A) : eval x (aeval g φ) = eval (fun i => eval x (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

theorem tsen_polynomial_exists_common_zero (k : Type) [Field k] [IsAlgClosed k] {τ ι : Type} [Fintype τ] [Fintype ι]
    (Q : ι → MvPolynomial τ (Polynomial k)) (n : ℕ) (hn : 0 < n)
    (hQ : ∀ l, (Q l).IsHomogeneous n) (hcard : Fintype.card ι * n < Fintype.card τ) :
    ∃ y : τ → Polynomial k, y ≠ 0 ∧ ∀ l, eval y (Q l) = 0 := by
  classical
  let c : ℕ := Finset.univ.sup fun l => (Q l).support.sup fun d => (coeff d (Q l)).natDegree
  have hc : ∀ l d, (coeff d (Q l)).natDegree ≤ c := by
    intro l d
    by_cases hd : d ∈ (Q l).support
    · exact le_trans (Finset.le_sup (f := fun d => (coeff d (Q l)).natDegree) hd)
        (Finset.le_sup (f := fun l => (Q l).support.sup fun d => (coeff d (Q l)).natDegree)
          (Finset.mem_univ l))
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hd]; simp
  set r := Fintype.card ι with hr
  set s : ℕ := r * (c + 1) with hs
  let S : ι → MvPolynomial (τ × Fin (s + 1)) (Polynomial k) := fun l => aeval (genericPolynomialSubst s) (Q l)
  have hS : ∀ l, (S l).IsHomogeneous n := fun l => by
    simpa using (hQ l).aeval (genericPolynomialSubst s) (fun i => genericPolynomialSubst_isHom s i)
  let E : ι × Fin (n * s + c + 1) → MvPolynomial (τ × Fin (s + 1)) k :=
    fun p => HomogeneousCoefficientMap.mvPolynomialMapFunctional (Polynomial.lcoeff k (p.2 : ℕ)) (S p.1)
  have hE0 : ∀ p, constantCoeff (E p) = 0 := fun p =>
    HomogeneousCoefficientMap.constantCoeff_eq_zero_of_isHomogeneous (HomogeneousCoefficientMap.isHom_mapR _ (hS p.1)) hn
  have hcount : Fintype.card (ι × Fin (n * s + c + 1)) < Fintype.card (τ × Fin (s + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [← hr]
    have h1 : r * n + 1 ≤ Fintype.card τ := hcard
    have h2 : r * (n * s + c + 1) + (r * n + 1) = (r * n + 1) * (s + 1) := by rw [hs]; ring
    have h3 : (r * n + 1) * (s + 1) ≤ Fintype.card τ * (s + 1) := Nat.mul_le_mul_right _ h1
    omega
  obtain ⟨z, hz, hzE⟩ := HomogeneousCoefficientMap.exists_ne_zero_common_zero_of_card_lt k E hcount hE0
  have hev : ∀ l, eval (polynomialOfCoeffVector s z) (Q l) =
      eval (fun j => algebraMap k (Polynomial k) (z j)) (S l) := by
    intro l
    simp only [S]
    rw [mvPolynomial_eval_aeval_eq]
    exact congrArg (fun w => eval w (Q l)) (funext fun i => (genericPolynomialSubst_eval s z i).symm)
  refine ⟨polynomialOfCoeffVector s z, ?_, fun l => ?_⟩
  · obtain ⟨⟨i, u⟩, hiu⟩ := Function.ne_iff.mp hz
    intro h
    apply hiu
    have := polynomialOfCoeffVector_coeff s z i u
    rw [h] at this
    simpa using this.symm
  · apply Polynomial.ext
    intro m
    rw [Polynomial.coeff_zero]
    by_cases hm : m ≤ n * s + c
    · have := hzE (l, ⟨m, Nat.lt_succ_of_le hm⟩)
      simp only [E] at this
      rw [← HomogeneousCoefficientMap.map_eval_eq_eval_mvPolynomialMapFunctional, ← hev, Polynomial.lcoeff_apply] at this
      exact this
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have := natDegree_eval_le_of_isHomogeneous (Q l) (hQ l) (hc l) (polynomialOfCoeffVector s z) (fun i => polynomialOfCoeffVector_natDeg s z i)
      omega

end TsenPolynomialRing
end G
end PadicSections
