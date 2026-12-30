import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.DeterminantBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.ka3
open ArtinGalois.KA
variable {N : ℕ}

def ee (l : Fin N → ℤ) (j : Fin N) : ℤ :=
  if hj : j.val + 1 < N then 2 * (l ⟨N - j.val - 1, by omega⟩ - l ⟨N - j.val - 2, by omega⟩)
  else 2 * l ⟨0, by omega⟩

theorem minorProduct_eq_prod_lowLeft (l : Fin N → ℤ) (h : Matrix (Fin N) (Fin N) ℂ) :
    qq l h = ∏ j : Fin N, lowLeft h (j.val + 1) j.isLt ^ ee l j := rfl

theorem ee_nonneg_of_gap (l : Fin N → ℤ) (hgap : ∀ i j : Fin N, i < j → (1:ℤ) ≤ l j - l i) (j : Fin N)
    (hj : j.val + 1 < N) : 0 ≤ ee l j := by
  unfold ee
  rw [dif_pos hj]
  have := hgap ⟨N - j.val - 2, by omega⟩ ⟨N - j.val - 1, by omega⟩
    (by rw [Fin.lt_def]; simp only; omega)
  omega

theorem lowLeft_top (h : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) (hm : m ≤ N) (he : m = N) :
    lowLeft h m hm = h.det := by
  subst he
  unfold lowLeft
  congr 1
  ext a b
  simp

theorem lowLeft_bound (h : Matrix (Fin N) (Fin N) ℂ) (B : ℝ) (hB : 1 ≤ B)
    (hent : ∀ i j, ‖h i j‖ ≤ B) (m : ℕ) (hm : m ≤ N) :
    ‖lowLeft h m hm‖ ≤ N.factorial * B ^ N := by
  unfold lowLeft
  have := det_bound (of fun a b : Fin m => h ⟨N - m + a.val, by omega⟩ ⟨b.val, by omega⟩) B
    (fun a b => hent _ _)
  simp only [Fintype.card_fin] at this
  refine this.trans (mul_le_mul (by exact_mod_cast Nat.factorial_le hm) (pow_le_pow_right₀ hB hm)
    (by positivity) (by positivity))

theorem one_le_K (B : ℝ) (hB : 1 ≤ B) : 1 ≤ (N.factorial : ℝ) * B ^ N :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N))
    (one_le_pow₀ hB)

theorem norm_minorProduct_le (l : Fin N → ℤ) (hgap : ∀ i j : Fin N, i < j → (1:ℤ) ≤ l j - l i)
    (h : Matrix (Fin N) (Fin N) ℂ) (B : ℝ) (hB : 1 ≤ B) (hent : ∀ i j, ‖h i j‖ ≤ B)
    (hdet : ((N.factorial : ℝ) * B ^ N)⁻¹ ≤ ‖h.det‖) :
    ‖qq l h‖ ≤ ∏ j : Fin N, ((N.factorial : ℝ) * B ^ N) ^ (ee l j).natAbs := by
  rw [minorProduct_eq_prod_lowLeft, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  apply zpow_factor_le _ _ _ (one_le_K B hB) (lowLeft_bound h B hB hent _ _)
  by_cases hj : j.val + 1 < N
  · exact Or.inl (ee_nonneg_of_gap l hgap j hj)
  · right; rw [lowLeft_top h _ _ (by omega)]; exact hdet

theorem det_diff {m : Type*} [Fintype m] [DecidableEq m] (P : ℂ → Matrix m m ℂ)
    (hP : ∀ i j, Differentiable ℂ (fun t => P t i j)) : Differentiable ℂ (fun t => (P t).det) := by
  simp only [det_apply']
  refine Differentiable.fun_sum (fun σ _ => (differentiable_const _).mul ?_)
  exact Differentiable.fun_finsetProd (fun i _ => hP _ _)

theorem differentiable_qq (l : Fin N → ℤ) (hgap : ∀ i j : Fin N, i < j → (1:ℤ) ≤ l j - l i)
    (P : ℂ → Matrix (Fin N) (Fin N) ℂ) (hP : ∀ i j, Differentiable ℂ (fun t => P t i j))
    (hdet : ∀ t, (P t).det ≠ 0) : Differentiable ℂ (fun t => qq l (P t)) := by
  simp only [minorProduct_eq_prod_lowLeft]
  refine Differentiable.fun_finsetProd (fun j _ => ?_)
  intro t
  have hd : DifferentiableAt ℂ (fun t => lowLeft (P t) (j.val + 1) j.isLt) t := by
    unfold lowLeft
    exact det_diff _ (fun a b => hP _ _) t
  apply hd.zpow
  by_cases hj : j.val + 1 < N
  · exact Or.inr (ee_nonneg_of_gap l hgap j hj)
  · left; rw [lowLeft_top _ _ _ (by omega)]; exact hdet t

end ArtinGaloisProofs.ka3
