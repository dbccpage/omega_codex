import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
noncomputable section
open Classical Matrix
namespace PadicSections.GrothendieckTeichmullerTheory.R

private lemma two_mul_cancel_zhat (a b : ProfiniteIntegerRing₂) (h : 2 * a = 2 * b) : a = b := by
  funext p
  have hp := congrFun h p
  simp only [Pi.mul_apply, Pi.ofNat_apply] at hp
  exact mul_left_cancel₀ two_ne_zero hp

private lemma aff_mul_apply_inr_inl (g h : M2) (t s : Fin 2 → ProfiniteIntegerRing₂) (j : Fin 2) :
    (aff g t * aff h s) (Sum.inr ()) (Sum.inl j) = (∑ i, t i * h i j) + s j := by
  simp [aff, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks]

private lemma aff_mul_apply_inl_inl (g h : M2) (t s : Fin 2 → ProfiniteIntegerRing₂) (i j : Fin 2) :
    (aff g t * aff h s) (Sum.inl i) (Sum.inl j) = (g * h) i j := by
  simp [aff, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks]

theorem affine_eq_one_of_commute (g : M2) (t : Fin 2 → ProfiniteIntegerRing₂)
    (h1 : ∀ s : Fin 2 → ProfiniteIntegerRing₂, aff g t * aff 1 (2 • s) = aff 1 (2 • s) * aff g t)
    (h2 : aff g t * aff (-1) 0 = aff (-1) 0 * aff g t) : aff g t = 1 := by
  have hg : g = 1 := by
    refine Matrix.ext fun i j => ?_
    have e := congrFun (congrFun (h1 (Pi.single i 1)) (Sum.inr ())) (Sum.inl j)
    rw [aff_mul_apply_inr_inl, aff_mul_apply_inr_inl] at e
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Matrix.one_apply] at e
    simp [Pi.single_apply, Finset.sum_ite_eq'] at e
    apply two_mul_cancel_zhat
    by_cases hij : i = j
    · subst hij; simp at e ⊢; linear_combination -e
    · simp [hij, Ne.symm hij] at e ⊢; linear_combination e
  subst hg
  have ht : t = 0 := by
    funext j
    have e := congrFun (congrFun h2 (Sum.inr ())) (Sum.inl j)
    rw [aff_mul_apply_inr_inl, aff_mul_apply_inr_inl] at e
    simp [Matrix.neg_apply, Matrix.one_apply] at e
    apply two_mul_cancel_zhat
    simp
    linear_combination -e
  subst ht
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [aff, fromBlocks, Matrix.one_apply]

end PadicSections.GrothendieckTeichmullerTheory.R
