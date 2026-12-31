import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.Eigenvalues
import Gln.ArtinConjecture.GaloisFields.LieTheory.CompactSymplecticTorus.Main
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedInertPeriod
open ArtinGalois.AW

theorem det_eq_one_of_isDiag_symplectic {n : ℕ} (D : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (hD : D.IsDiag)
    (hJ : Dᵀ * DegenerateAlternatingMatrix n * D = DegenerateAlternatingMatrix n) (h0 : D *ᵥ Pi.single 0 1 = Pi.single 0 1) : D.det = 1 := by
  have hdiag : D = diagonal fun i => D i i := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [diagonal_apply_ne _ h]; exact hD h
  have hpair : ∀ i j : Fin (2 * n + 1), i.val + j.val = 2 * n + 1 → D i i * D j j = 1 := by
    intro i j hij
    have e := congrFun (congrFun hJ i) j
    rw [hdiag] at e
    simp only [diagonal_transpose, mul_diagonal, diagonal_mul] at e
    have hJne : DegenerateAlternatingMatrix n i j ≠ 0 := by
      simp only [DegenerateAlternatingMatrix, of_apply, if_pos hij]; split_ifs <;> norm_num
    have : D i i * D j j * DegenerateAlternatingMatrix n i j = 1 * DegenerateAlternatingMatrix n i j := by rw [one_mul]; linear_combination e
    exact mul_right_cancel₀ hJne this
  have hd0 : D 0 0 = 1 := by
    have e := congrFun h0 0
    rw [hdiag] at e
    simpa [mulVec_diagonal] using e
  rw [hdiag, det_diagonal, Fin.prod_univ_succ, hd0, one_mul]
  refine Finset.prod_involution (fun a _ => Fin.rev a) (fun a _ => ?_) (fun a _ _ => ?_) (fun a _ => Finset.mem_univ _)
    (fun a _ => Fin.rev_rev a)
  · refine hpair _ _ ?_
    simp only [Fin.val_succ, Fin.val_rev]
    have := a.isLt
    omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_rev] at h'
    have := a.isLt
    omega

theorem det_eq_one_of_mem_nonsplitGroup {n : ℕ} (g : grp n False) : g.val.val.det = 1 := by
  obtain ⟨a, ha⟩ := ArtinGalois.MeanValueTheory.torusSp_holds n g
  have hmem := (a * g * a⁻¹).property
  simp only [grp, Subgroup.mem_mk, if_false] at hmem
  have hd := det_eq_one_of_isDiag_symplectic _ ha hmem.1 hmem.2
  have e1 : ((a * g * a⁻¹ : grp n False).val.val) = a.val.val * g.val.val * (a⁻¹ : grp n False).val.val := rfl
  have e2 : a.val.val * (a⁻¹ : grp n False).val.val = 1 := by
    show ((a * a⁻¹ : grp n False).val.val) = 1
    rw [mul_inv_cancel]; rfl
  rw [e1, det_mul, det_mul] at hd
  have e3 := congrArg det e2
  rw [det_mul, det_one] at e3
  calc g.val.val.det = a.val.val.det * (a⁻¹ : grp n False).val.val.det * g.val.val.det := by rw [e3, one_mul]
    _ = 1 := by rw [← hd]; ring

end ArtinGaloisProofs.UnramifiedInertPeriod
