import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.RelationDescent

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

open MvPolynomial in
theorem derOn_aeval_chain_rule {K F : Type} [Field K] [Field F] [Algebra K F] (S : Subfield F) (e : F → F)
    (he : DerOn S e) (hK : ∀ c : K, algebraMap K F c ∈ S ∧ e (algebraMap K F c) = 0)
    (v : Fin 2 → F) (hv : ∀ j, v j ∈ S) (P : MvPolynomial (Fin 2) K) :
    aeval v P ∈ S ∧ e (aeval v P) = ∑ j, aeval v (pderiv j P) * e (v j) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact hK a
  | add P Q hP hQ =>
    rw [map_add]
    refine ⟨S.add_mem hP.1 hQ.1, ?_⟩
    rw [(he _ hP.1 _ hQ.1).2.1, hP.2, hQ.2]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X P n hP =>
    rw [map_mul, aeval_X]
    refine ⟨S.mul_mem hP.1 (hv n), ?_⟩
    rw [(he _ hP.1 _ (hv n)).2.2, hP.2]
    fin_cases n <;>
      simp [Fin.sum_univ_two, pderiv_mul, pderiv_X_self, pderiv_X_of_ne] <;> ring

end PadicSections.G.Mv
