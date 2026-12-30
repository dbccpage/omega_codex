import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
open Finset Matrix
variable {A : Type*} [CommRing A] {R : ℕ}

theorem sum_mul_prod_erase_insert {ι : Type*} [DecidableEq ι] (f g : ι → A) {a : ι} {s : Finset ι}
    (ha : a ∉ s) :
    ∑ k ∈ insert a s, g k * ∏ i ∈ (insert a s).erase k, f i =
      g a * ∏ i ∈ s, f i + f a * ∑ k ∈ s, g k * ∏ i ∈ s.erase k, f i := by
  rw [sum_insert ha, erase_insert ha, mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hka : a ≠ k := fun h => ha (h ▸ hk)
  rw [erase_insert_of_ne hka, prod_insert (fun h => ha (mem_of_mem_erase h))]
  ring

theorem derivation_prod_leibniz {ι : Type*} [DecidableEq ι] (D : A → A) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = D x * y + x * D y) (f : ι → A) (s : Finset ι) :
    D (∏ i ∈ s, f i) = ∑ k ∈ s, D (f k) * ∏ i ∈ s.erase k, f i := by
  induction s using Finset.induction_on with
  | empty =>
    have h := hmul 1 1
    simp only [mul_one, one_mul] at h
    simp only [prod_empty, sum_empty]
    linear_combination -h
  | insert a s ha ih =>
    rw [prod_insert ha, hmul, ih, sum_mul_prod_erase_insert f (fun k => D (f k)) ha]

theorem updateCol_prod (V : Matrix (Fin R) (Fin R) A) (w : Fin R → A) (j : Fin R)
    (π : Equiv.Perm (Fin R)) :
    ∏ i, updateCol V j w (π i) i = w (π j) * ∏ i ∈ univ.erase j, V (π i) i := by
  rw [← mul_prod_erase univ _ (mem_univ j), updateCol_self]
  congr 1
  exact prod_congr rfl fun i hi => updateCol_ne (ne_of_mem_erase hi)

theorem sum_det_updateCol_eq_sum_perm (V W : Matrix (Fin R) (Fin R) A) :
    ∑ j, (updateCol V j (fun i => W i j)).det =
      ∑ π : Equiv.Perm (Fin R), Equiv.Perm.sign π • ∑ k, W (π k) k * ∏ i ∈ univ.erase k, V (π i) i := by
  simp only [det_apply, updateCol_prod, smul_sum]
  exact sum_comm

theorem derivation_det_eq_sum_updateCol (D : A → A) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = D x * y + x * D y) (V : Matrix (Fin R) (Fin R) A) :
    D V.det = ∑ j, (updateCol V j (fun i => D (V i j))).det := by
  have hJ := sum_det_updateCol_eq_sum_perm V (Matrix.of fun i j => D (V i j))
  simp only [Matrix.of_apply] at hJ
  rw [hJ, det_apply]
  let Dh : A →+ A := AddMonoidHom.mk' D hadd
  show Dh (∑ π : Equiv.Perm (Fin R), _) = _
  rw [map_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  congr 1
  exact derivation_prod_leibniz D hadd hmul _ _

theorem sum_det_updateCol_mul_eq_trace_mul_det (V T : Matrix (Fin R) (Fin R) A) :
    ∑ j, (updateCol V j (fun i => (T * V) i j)).det = T.trace * V.det := by
  have h : ∀ j, (updateCol V j (fun i => (T * V) i j)).det = (V.adjugate * (T * V)) j j := by
    intro j
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  simp only [h]
  rw [show ∑ j, (V.adjugate * (T * V)) j j = (V.adjugate * (T * V)).trace from rfl,
    trace_mul_comm, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    smul_eq_mul, mul_comm]

theorem col_adj (V : Matrix (Fin R) (Fin R) A) (k : Fin R) (u : Fin R → A) :
    (updateCol V k u).det = ∑ i, V.adjugate k i * u i := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem det_mem_subring (S : Subring A) (V : Matrix (Fin R) (Fin R) A) (h : ∀ i j, V i j ∈ S) :
    V.det ∈ S := by
  rw [det_apply]
  exact sum_mem fun π _ => by
    rw [Units.smul_def]
    exact zsmul_mem (prod_mem fun i _ => h _ _) _

theorem adjugate_mem_subring (S : Subring A) (V : Matrix (Fin R) (Fin R) A) (h : ∀ i j, V i j ∈ S)
    (i j : Fin R) : V.adjugate i j ∈ S := by
  rw [adjugate_apply]
  refine det_mem_subring S _ fun a b => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  · exact h a b

end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
