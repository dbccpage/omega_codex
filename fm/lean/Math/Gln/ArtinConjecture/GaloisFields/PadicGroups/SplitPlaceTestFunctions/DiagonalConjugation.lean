import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.BasicFunction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.PadicGroups.TestFunctionsFixed.LocalConstruction
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGaloisProofs.PrincipalSeriesFixedDimension
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)
variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem norm_entry_le_of_sub {M : Matrix (Fin N) (Fin N) x.K} {δ : ℝ} (hδ : δ ≤ 1)
    (h : ∀ i j, ‖(M - 1) i j‖ ≤ δ) (i j : Fin N) : ‖M i j‖ ≤ 1 := by
  have e : M i j = (M - 1) i j + (1 : Matrix (Fin N) (Fin N) x.K) i j := by simp
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h i j).trans hδ) ?_)
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem det_near_one {M : Matrix (Fin N) (Fin N) x.K} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (h : ∀ i j, ‖(M - 1) i j‖ ≤ δ) : ‖M.det‖ = 1 := by
  have hle := norm_entry_le_of_sub hδ.le h
  have hdiag : ∀ i, ‖M i i‖ = 1 := by
    intro i
    have e : M i i = 1 + (M - 1) i i := by simp
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ((h i i).trans_lt hδ).ne')]
    rw [norm_one]; exact max_eq_left ((h i i).trans hδ.le)
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  have h1 : ‖(Equiv.Perm.sign (1 : Equiv.Perm (Fin N))) • ∏ i, M ((1 : Equiv.Perm (Fin N)) i) i‖ = 1 := by
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, norm_prod, hdiag, Finset.prod_const_one]
  have h2 : ‖∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), (Equiv.Perm.sign σ) • ∏ i, M (σ i) i‖ ≤ δ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ0 fun σ hσ => ?_
    have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra hc; push_neg at hc; exact hσ1 (Equiv.ext fun i => by simpa using hc i)
    have hs : ‖(Equiv.Perm.sign σ) • ∏ j, M (σ j) j‖ = ‖∏ j, M (σ j) j‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] <;> simp
    rw [hs, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hm : ‖M (σ i) i‖ ≤ δ := by
      have := h (σ i) i
      rwa [Matrix.sub_apply, Matrix.one_apply, if_neg hi, sub_zero] at this
    calc ‖M (σ i) i‖ * ∏ j ∈ Finset.univ.erase i, ‖M (σ j) j‖ ≤ δ * 1 := by
          refine mul_le_mul hm (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hle _ _)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) hδ0
      _ = δ := mul_one δ
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact (h2.trans_lt hδ).ne'), h1]
  exact max_eq_left (h2.trans hδ.le)

theorem congruent_zero_of_norm_sub_one_le {M : Matrix (Fin N) (Fin N) x.K} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (h : ∀ i j, ‖(M - 1) i j‖ ≤ δ) : IsPrincipalCongruent M 0 := by
  refine ⟨norm_entry_le_of_sub hδ.le h, det_near_one hδ0 hδ h, fun i j => ?_⟩
  simp only [Nat.cast_zero, neg_zero, zpow_zero]; exact (h i j).trans hδ.le

def rt (t : GL (Fin N) x.K) : ℝ := 1 + ∑ i, ∑ j, ‖t.val j j‖ * ‖(t.val i i)⁻¹‖

theorem one_le_diagonalRatio (t : GL (Fin N) x.K) : 1 ≤ rt t :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)

theorem diag_of {t : GL (Fin N) x.K} (ht : t.val.IsDiag) : t.val = diagonal fun i => t.val i i := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · rw [ht hij, diagonal_apply_ne _ hij]

theorem diag_ne {t : GL (Fin N) x.K} (ht : t.val.IsDiag) (i : Fin N) : t.val i i ≠ 0 := by
  intro h0
  have : t.val.det = 0 := by rw [diag_of ht, det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  exact (Units.ne_zero (Matrix.GeneralLinearGroup.det t)) (by simpa using this)

theorem inv_val_diag {t : GL (Fin N) x.K} (ht : t.val.IsDiag) :
    (t⁻¹ : GL (Fin N) x.K).val = diagonal fun i => (t.val i i)⁻¹ := by
  rw [Matrix.coe_units_inv]
  refine Matrix.inv_eq_left_inv ?_
  conv_lhs => rw [diag_of ht]
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; simp only [diagonal_apply_eq]; exact inv_mul_cancel₀ (diag_ne ht i)

theorem conj_entry {t : GL (Fin N) x.K} (ht : t.val.IsDiag) (E : Matrix (Fin N) (Fin N) x.K) (i j : Fin N) :
    ((t⁻¹ : GL (Fin N) x.K).val * E * t.val) i j = (t.val i i)⁻¹ * E i j * t.val j j := by
  have hi := inv_val_diag ht
  have hd := diag_of ht
  generalize (fun i => t.val i i) = D at hi hd
  rw [hi]
  conv_lhs => rw [hd]
  rw [mul_diagonal, diagonal_mul, hd]
  simp only [diagonal_apply_eq]

theorem conj_entry_le {t : GL (Fin N) x.K} (ht : t.val.IsDiag) (E : Matrix (Fin N) (Fin N) x.K) (i j : Fin N) :
    ‖((t⁻¹ : GL (Fin N) x.K).val * E * t.val) i j‖ ≤ rt t * ‖E i j‖ := by
  rw [conj_entry ht, norm_mul, norm_mul]
  have : ‖t.val j j‖ * ‖(t.val i i)⁻¹‖ ≤ rt t := by
    unfold rt
    have h1 : ‖t.val j j‖ * ‖(t.val i i)⁻¹‖ ≤ ∑ j', ‖t.val j' j'‖ * ‖(t.val i i)⁻¹‖ :=
      Finset.single_le_sum (f := fun j' => ‖t.val j' j'‖ * ‖(t.val i i)⁻¹‖) (fun _ _ => by positivity) (Finset.mem_univ j)
    have h2 : ∑ j', ‖t.val j' j'‖ * ‖(t.val i i)⁻¹‖ ≤ ∑ i', ∑ j', ‖t.val j' j'‖ * ‖(t.val i' i')⁻¹‖ :=
      Finset.single_le_sum (f := fun i' => ∑ j', ‖t.val j' j'‖ * ‖(t.val i' i')⁻¹‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
    linarith
  nlinarith [norm_nonneg ((t.val i i)⁻¹), norm_nonneg (E i j), norm_nonneg (t.val j j)]

theorem conj_sub_one {t : GL (Fin N) x.K} (A : Matrix (Fin N) (Fin N) x.K) :
    (t⁻¹ : GL (Fin N) x.K).val * A * t.val - 1 = (t⁻¹ : GL (Fin N) x.K).val * (A - 1) * t.val := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]

end ArtinGaloisProofs.SplitUnramifiedTestFunctions
