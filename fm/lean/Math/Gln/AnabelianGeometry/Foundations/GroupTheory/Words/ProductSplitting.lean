import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator

noncomputable section

namespace PadicSections
namespace G
namespace WordProductSplitting

open PsiSemilinearData

variable {A : Type} [CommRing A] {q : ℕ} [NeZero q]

theorem psi_section_mul (D : Dat A q) (a b : A) : psi D (D.si b * a) = b * psi D a := by
  set f := (fun c : Fin q → A => ∑ i, D.si (c i) * D.y ^ (i : ℕ)) with hf
  set c := (Equiv.ofBijective _ D.dec).symm a with hc
  have ha : a = f c := by
    rw [hc]; exact ((Equiv.ofBijective _ D.dec).apply_symm_apply a).symm
  have hb : D.si b * a = f (fun i => b * c i) := by
    rw [ha, hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_assoc]
  unfold psi
  rw [hb]
  have h1 := (Equiv.ofBijective _ D.dec).symm_apply_apply (fun i => b * c i)
  simp only [Equiv.ofBijective_apply] at h1
  rw [show (Equiv.ofBijective _ D.dec).symm (f fun i => b * c i) = fun i => b * c i from h1]

omit [NeZero q] in
theorem prod_split {t : ℕ} (D : Dat A q) (H : Fin t → A)
    (hH : ∀ j, D.si (H j) = H j ^ q) (d x : Fin t → ℕ) :
    (∏ j, H j ^ (d + q • x) j) = D.si (∏ j, H j ^ x j) * ∏ j, H j ^ d j := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, hH j, ← pow_mul, ← pow_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm]

theorem word_holds : PadicSections.G.PsiSemilinearData.Word := by
  intro A _ q _ D t H hH u
  induction u with
  | nil => intro a; simp [PsiWordAction, xw]
  | cons d u ih =>
    intro a
    have e1 : PsiWordAction D H (d :: u) a = PsiWordAction D H u (T D H d a) := by simp [PsiWordAction, List.foldl_cons]
    rw [e1, ih, List.length_cons, Function.iterate_succ_apply]
    congr 1
    rw [show xw q (d :: u) = d + q • xw q u from rfl, prod_split D H hH, mul_assoc,
      psi_section_mul]
    rfl

end WordProductSplitting
end G
end PadicSections
