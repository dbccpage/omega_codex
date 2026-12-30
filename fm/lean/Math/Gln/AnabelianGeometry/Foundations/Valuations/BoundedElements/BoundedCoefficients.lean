import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.Sums

noncomputable section

namespace PadicSections.G.ValuationBoundedPolynomials

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott PadicSections.G.ValuationBoundedElements Polynomial

variable {p d : ℕ} {k : Type} [Field k] [Algebra (MvRatFuncZMod p d) k]

def PBd (p d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k] (E : ℕ) (P : k[X]) : Prop :=
  ∀ j, Bd p d k E (P.coeff j)

theorem boundedCoeffs_mul {E E' : ℕ} {P Q : k[X]} (hP : PBd p d k E P) (hQ : PBd p d k E' Q) :
    PBd p d k (E + E') (P * Q) := by
  intro j
  rw [coeff_mul]
  exact boundedElement_sum _ _ _ fun x _ => boundedElement_mul (hP x.1) (hQ x.2)

theorem poly_valuation_bounded_one (E : ℕ) : PBd p d k E (1 : k[X]) := by
  intro j
  rw [coeff_one]
  split_ifs
  · exact valuation_bounded_one E
  · exact boundedElement_zero E

theorem boundedCoeffs_prod {ι' : Type} (s : Finset ι') (E : ℕ) (f : ι' → k[X])
    (h : ∀ i ∈ s, PBd p d k E (f i)) : PBd p d k (s.card * E) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poly_valuation_bounded_one (p := p) (d := d) (k := k) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact boundedCoeffs_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem boundedCoeffs_C_mul_X_pow_sub_C {E : ℕ} {u v : k} (hu : Bd p d k E u) (hv : Bd p d k E v) (q : ℕ) :
    PBd p d k E (C u * X ^ q - C v) := by
  intro j
  rw [coeff_sub, coeff_C_mul_X_pow, coeff_C, sub_eq_add_neg]
  refine boundedElement_add ?_ (boundedElement_neg ?_)
  · split_ifs
    exacts [hu, boundedElement_zero E]
  · split_ifs
    exacts [hv, boundedElement_zero E]

end PadicSections.G.ValuationBoundedPolynomials
