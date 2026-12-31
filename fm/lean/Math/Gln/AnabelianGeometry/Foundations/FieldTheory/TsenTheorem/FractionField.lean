import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FieldTheory.TsenTheorem.PolynomialRing

noncomputable section

namespace PadicSections
namespace G
namespace TsenFractionField

open MvPolynomial

theorem ringHom_map_mvPolynomial_eval {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : τ → R)
    (P : MvPolynomial τ R) : f (eval y P) = eval (fun i => f (y i)) (map f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, map_mul, map_mul, eval_X, map_X, eval_X]

theorem tsen_fractionField_polynomial (k K : Type) [Field k] [IsAlgClosed k] [Field K]
    (j : Polynomial k →+* K) (hj : Function.Injective j)
    (hfrac : ∀ a : K, ∃ p q : Polynomial k, j q ≠ 0 ∧ a = j p / j q)
    {τ ι : Type} [Fintype τ] [Fintype ι] (Q : ι → MvPolynomial τ K) (n : ℕ) (hn : 0 < n)
    (hQ : ∀ l, (Q l).IsHomogeneous n) (hcard : Fintype.card ι * n < Fintype.card τ) :
    ∃ y : τ → K, y ≠ 0 ∧ ∀ l, eval y (Q l) = 0 := by
  classical
  choose p q hq hpq using hfrac
  let D : ι → Polynomial k := fun l => ∏ d ∈ (Q l).support, q (coeff d (Q l))
  have hD : ∀ l, j (D l) ≠ 0 := fun l => by
    simp only [D, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun d _ => hq _
  let Qt : ι → MvPolynomial τ (Polynomial k) := fun l =>
    ∑ d ∈ (Q l).support, monomial d (p (coeff d (Q l)) *
      ∏ e ∈ (Q l).support.erase d, q (coeff e (Q l)))
  have hQt : ∀ l, (Qt l).IsHomogeneous n := fun l => by
    apply IsHomogeneous.sum
    intro d hd
    apply isHomogeneous_monomial
    rw [Finsupp.degree_apply]
    exact ((hQ l).degree_eq_sum_deg_support hd).symm
  have hmap : ∀ l, map j (Qt l) = C (j (D l)) * Q l := fun l => by
    ext d
    rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_C_mul]
    simp only [Qt, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' (Q l).support d]
    split_ifs with hd
    · rw [map_mul, map_prod]
      have h1 : j (p (coeff d (Q l))) = coeff d (Q l) * j (q (coeff d (Q l))) := by
        have := hpq (coeff d (Q l))
        rw [eq_div_iff (hq _)] at this
        exact this.symm
      simp only [D, map_prod]
      rw [h1, ← Finset.mul_prod_erase _ _ hd]
      ring
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hd, mul_zero, map_zero]
  obtain ⟨y, hy, hyz⟩ := TsenPolynomialRing.tsen_polynomial_exists_common_zero k Qt n hn hQt hcard
  refine ⟨fun i => j (y i), ?_, fun l => ?_⟩
  · intro h
    apply hy
    funext i
    apply hj
    simpa using congrFun h i
  · have h1 := ringHom_map_mvPolynomial_eval j y (Qt l)
    rw [hyz l, map_zero, hmap l, map_mul, eval_C] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (hD l)

end TsenFractionField
end G
end PadicSections
