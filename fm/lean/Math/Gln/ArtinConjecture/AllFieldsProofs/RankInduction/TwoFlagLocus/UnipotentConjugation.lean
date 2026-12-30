import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BlowupLoci
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

section Tri
variable {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R)

theorem detVariation_zero {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (s : R) : detDifferenceQuotient A 0 s = 0 := by
  have : (Matrix.of fun i k => Polynomial.C (A i k) + Polynomial.X * Polynomial.C ((0 : Matrix ι ι R) i k)) =
      A.map Polynomial.C := by ext; simp
  rw [detDifferenceQuotient, this, show A.map Polynomial.C = (Polynomial.C : R →+* Polynomial R).mapMatrix A from rfl,
    ← RingHom.map_det, Polynomial.divX_C, Polynomial.eval_zero]

theorem cross_eq_zero_of_up {j : Fin n} {y y' : Mat n R} (hy : y ∈ tri n R true) : cross t j y y' = 0 := by
  ext i l
  simp only [cross, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [hy i.1 m.1 (by simp only [Out, if_true]; exact Fin.lt_def.2 (by have := m.2; have := i.2; omega))]
  ring

theorem cross_eq_zero_of_down {j : Fin n} {y y' : Mat n R} (hy' : y' ∈ tri n R false) : cross t j y y' = 0 := by
  ext i l
  simp only [cross, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [hy' m.1 l.1 (by simp only [Out]; exact Fin.lt_def.2 (by have := m.2; have := l.2; omega))]
  ring

theorem defect_eq_zero {up : Bool} {j : Fin n} {y y' : Mat n R} (hy : y ∈ tri n R up) (hy' : y' ∈ tri n R up) :
    defect t j y y' = 0 := by
  rw [defect]
  cases up
  · rw [cross_eq_zero_of_down t hy', detVariation_zero]
  · rw [cross_eq_zero_of_up t hy, detVariation_zero]

theorem minor_eq_one {up : Bool} {j : Fin n} {y : Mat n R} (hy : IsUni up y) : minor t j y = 1 := by
  rw [minor]
  cases up
  · rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [Gal.blk, toMat_apply, hy.2]
    · intro i l h
      simp only [Gal.blk, Matrix.of_apply, toMat_apply]
      rw [hy.1 i.1 l.1 (by simp only [Out]; exact h), mul_zero]
  · rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [Gal.blk, toMat_apply, hy.2]
    · intro i l h
      simp only [Gal.blk, Matrix.of_apply, toMat_apply]
      rw [hy.1 i.1 l.1 (by simp only [Out, if_true]; exact h), mul_zero]

theorem tri_mul {up : Bool} {x y : Mat n R} (hx : x ∈ tri n R up) (hy : y ∈ tri n R up) : x * y ∈ tri n R up := by
  intro i l h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases a : Out up i m
  · rw [hx i m a, zero_mul]
  by_cases b : Out up m l
  · rw [hy m l b, mul_zero]
  exfalso
  cases up <;> simp only [Out, if_true, Bool.false_eq_true, if_false, not_lt] at a b h <;> exact absurd h (not_lt.2 (by
    first | exact le_trans a b | exact le_trans b a))

theorem one_mem_tri (up : Bool) : (1 : Mat n R) ∈ tri n R up := by
  intro i l h
  rw [Matrix.one_apply_ne]
  rintro rfl
  cases up <;> simp [Out] at h

set_option linter.unusedSectionVars false
variable {up : Bool} {N : Mat n R} (hN : N ∈ tri n R up) (hd : ∀ i, N i i = 0) (h2 : N * N = 0)
include hN hd h2

theorem uni_one_add : IsUni up (1 + N) :=
  ⟨add_mem (one_mem_tri up) hN, fun i => by simp [hd]⟩
theorem uni_one_sub : IsUni up (1 - N) :=
  ⟨sub_mem (one_mem_tri up) hN, fun i => by simp [hd]⟩

theorem omul_self_eq_zero_of_nilpotent_block : triangularAlgebraMul t N N = 0 := by rw [triangularAlgebraMul_eq_mul_of_triangular t hN hN, h2]

theorem uinv_one_add_eq_one_sub (hn : 1 ≤ n) : uinv t (1 + N) = 1 - N := by
  have o2 : ∀ i, opow t N (i + 2) = 0 := by
    intro i
    induction i with
    | zero => rw [opow_succ, opow_succ, opow_zero, one_orderMul, omul_self_eq_zero_of_nilpotent_block t hN hd h2]
    | succ i ih => rw [opow_succ, ih, zero_orderMul]
  simp only [uinv, orderPolyShift, add_sub_cancel_left]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [o2, opow_succ, sub_eq_add_neg]

theorem gmul_one_sub_one_add_eq_one : groupLaw₂ t (⟨1 - N, 0⟩ : El n R) ⟨1 + N, 0⟩ = 1 := by
  have u := uni_one_add hN hd h2
  have v := uni_one_sub hN hd h2
  refine El.ext ?_ (funext fun j => ?_)
  · simp only [groupMul_y_eq_algebraMul, El.one_y]
    rw [triangularAlgebraMul_eq_mul_of_triangular t v.1 u.1]
    simp [sub_mul, mul_add, h2]
  · simp only [groupLaw₂, El.one_e, Pi.zero_apply, defect_eq_zero t v.1 u.1]
    ring

theorem gmul_one_add_one_sub_eq_one : groupLaw₂ t (⟨1 + N, 0⟩ : El n R) ⟨1 - N, 0⟩ = 1 := by
  have u := uni_one_add hN hd h2
  have v := uni_one_sub hN hd h2
  refine El.ext ?_ (funext fun j => ?_)
  · simp only [groupMul_y_eq_algebraMul, El.one_y]
    rw [triangularAlgebraMul_eq_mul_of_triangular t u.1 v.1]
    simp [add_mul, mul_sub, h2]
  · simp only [groupLaw₂, El.one_e, Pi.zero_apply, defect_eq_zero t u.1 v.1]
    ring

theorem uconj_tri (hn : 1 ≤ n) (g : El n R) (hg : g.y ∈ tri n R up) :
    unipotentConj t (1 + N) g = ⟨(1 - N) * g.y * (1 + N), g.e⟩ := by
  have u := uni_one_add hN hd h2
  have v := uni_one_sub hN hd h2
  have m1 : triangularAlgebraMul t (1 - N) g.y = (1 - N) * g.y := triangularAlgebraMul_eq_mul_of_triangular t v.1 hg
  have t1 : (1 - N) * g.y ∈ tri n R up := tri_mul v.1 hg
  refine El.ext ?_ (funext fun j => ?_)
  · simp only [unipotentConj, groupMul_y_eq_algebraMul, uinv_one_add_eq_one_sub t hN hd h2 hn, m1]
    rw [triangularAlgebraMul_eq_mul_of_triangular t t1 u.1]
  · simp only [unipotentConj, groupLaw₂, uinv_one_add_eq_one_sub t hN hd h2 hn, m1, defect_eq_zero t v.1 hg, defect_eq_zero t t1 u.1,
      minor_eq_one t u, minor_eq_one t v, Pi.zero_apply]
    ring

end Tri
end ArtinAllFieldsProofs.TwoFlagLocus.B
