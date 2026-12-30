import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusRelation.JacobsonFormula

namespace PadicSections
namespace G
open TensorProduct

theorem coeff_pow_char_eq_sum_smul (hJ : JacobsonLogDerivFormula) {k S F : Type} [Field k] [CommRing S] [Algebra k S]
    [Nontrivial S] [Field F] [Algebra k F] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP F p]
    (DF : Derivation k F F) (hDp : ∀ f, (⇑DF)^[p] f = 0) {g : ℕ} (φ : Fin g → F)
    (hφp : LinearIndependent k (fun j => φ j ^ p)) (a : Fin g → Fin g → k)
    (hDφ : ∀ i, (⇑DF)^[p - 1] (φ i) = -∑ j, algebraMap k F (a i j ^ p) * φ j ^ p)
    {ι : Type} [Fintype ι] (σ : ι → S) (gb : ι → F) (cc : Fin g → S)
    (hσ : ∀ r, IsNilpotent (σ r))
    (hid : -(∑ r, σ r ⊗ₜ[k] DF (gb r)) =
      (∑ i, cc i ⊗ₜ[k] φ i) - ∑ r, ∑ i, (σ r * cc i) ⊗ₜ[k] (gb r * φ i)) (j : Fin g) :
    cc j ^ p = ∑ i, a i j ^ p • cc i := by
  have : CharP (S ⊗[k] F) p := charP_tensorProduct_field p
  have hJ2 := rightTensorDerivation_jacobson_formula hJ p DF hDp φ σ gb cc hσ hid
  set DA := rightTensorDerivation (S := S) DF with hDAdef
  set h : S ⊗[k] F := ∑ i, cc i ⊗ₜ[k] φ i with hh
  have lhs : (⇑DA)^[p - 1] h = -∑ j, (∑ i, a i j ^ p • cc i) ⊗ₜ[k] (φ j ^ p) := by
    rw [hh, rightTensorDerivation_iterate_sum]
    simp only [rightTensorDerivation_iterate_tmul, hDφ, tmul_neg, tmul_sum, Finset.sum_neg_distrib, sum_tmul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← Algebra.smul_def, tmul_smul, smul_tmul']
  have rhs : h ^ p = ∑ j, (cc j ^ p) ⊗ₜ[k] (φ j ^ p) := by
    rw [hh, sum_pow_char]
    simp only [Algebra.TensorProduct.tmul_pow]
  rw [lhs, rhs, neg_inj] at hJ2
  have h0 : ∑ j, (∑ i, a i j ^ p • cc i - (cc j ^ p)) ⊗ₜ[k] (φ j ^ p) = 0 := by
    simp only [sub_tmul, Finset.sum_sub_distrib, hJ2, sub_self]
  exact (sub_eq_zero.1 (eq_zero_of_sum_tmul_eq_zero_of_linearIndependent _ _ hφp h0 j)).symm

end G
end PadicSections
