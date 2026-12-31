import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.CharacterRelation
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.QuadraticExtensionCoordinates (re im)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QL G}
variable {n r : ℕ} {h : r ≤ n} {j L : ℕ}

theorem productUpperRightBlock_apply (hrj : r < j) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (i : Fin r) (b : Fin (n - r))
    (c : Fin (n - (j - 1) - 1)) (hc : c.val + j = b.val + r) : ProductUpperRightBlock Q h j L q i b = q.2.2.2.2 (i, c) := by
  simp only [ProductUpperRightBlock]; rw [upperRightBlock_upperRightUnipotent_apply, dif_pos (by omega)]; refine congrArg _ (Prod.ext rfl (Fin.ext ?_)); simp only []; omega

theorem Yb_apply_in_box (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a b : Fin (n - r)) (hab : a < b)
    (hbox : j - 1 - r ≤ a.val ∧ n - 2 * r + (j - 1 + r - n) ≤ b.val) :
    ProductLowerRightBlock Q h j L q a b = q.2.2.2.1 ⟨(a, b), hab, hbox.1, hbox.2⟩ := by
  simp only [ProductLowerRightBlock, lowerRightBlock_section_apply]
  rw [if_neg (ne_of_lt hab), dif_pos hab, dif_pos hbox]

theorem Yb_apply_outside_box (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a b : Fin (n - r)) (hab : a < b)
    (hnb : ¬ (j - 1 - r ≤ a.val ∧ n - 2 * r + (j - 1 + r - n) ≤ b.val)) :
    ProductLowerRightBlock Q h j L q a b = Q.δv * Q.e.f (q.2.2.1 ⟨(a, b), hab, hnb⟩) := by
  simp only [ProductLowerRightBlock, lowerRightBlock_section_apply]
  rw [if_neg (ne_of_lt hab), dif_pos hab, dif_neg hnb]

theorem productLowerRight_mul_mul_productUpperRight_apply (hrj : r < j) (hjn : j < n) (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a b : Fin (n - r)) :
    (ProductLowerRightBlock Q h j L q * (Rb Q h j x * ProductUpperRightBlock Q h j L q)) a b =
      ProductLowerRightBlock Q h j L q a ⟨j - 1 - r, by omega⟩ * ∑ i, x i * ProductUpperRightBlock Q h j L q i b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j - 1 - r, by omega⟩]
  · congr 1
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rb, lowerLeftBlock_rowUnipotent_apply, if_pos (by simp only []; omega)]
  · intro t _ ht
    rw [Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
    intro i _
    rw [rowBlock_apply_eq_zero_of_ne hrj x t i (fun e => ht (Fin.ext (by simp only []; omega))), zero_mul]
  · simp

theorem Wm_apply_eq_Pb_add_Qb_add (hrj : r < j) (hjn : j < n) (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) (a : Fin (n - r)) (c : Fin r) :
    SchurComplementLowerLeftBlock Q h j L x q a c = ProductLowerLeftBlock Q h j L q a c + Qb Q h j L q a c + ProductLowerRightBlock Q h j L q a ⟨j - 1 - r, by omega⟩ * x c := by
  rw [SchurComplementLowerLeftBlock, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨j - 1 - r, by omega⟩]
  · rw [Rb, lowerLeftBlock_rowUnipotent_apply, if_pos (by simp only []; omega)]
  · intro t _ ht
    rw [rowBlock_apply_eq_zero_of_ne hrj x t c (fun e => ht (Fin.ext (by simp only []; omega))), mul_zero]
  · simp

end ArtinGaloisProofs.ThetaBlockAlgebra
