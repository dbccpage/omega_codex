import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryDecomposition.UnipotentProduct
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6dec
variable {x : LocalCorrespondence.LF} {n : ℕ}

def ev1 (i : Fin n) (s : x.K) : UnipotentIndex n → x.K := fun t => if t.1.1.val + 1 = i.val ∧ t.1.2 = i then s else 0

theorem unip_add_superdiagonal_single (v : UnipotentIndex n → x.K) (i : Fin n) (s : x.K) :
    unip (v + ev1 i s) = unip v + of fun a b => if a.val + 1 = i.val ∧ b = i then s else 0 := by
  refine Matrix.ext fun a b => ?_
  simp only [unip, of_apply, Matrix.add_apply, ev1, Pi.add_apply]
  by_cases hab : a = b
  · subst hab
    have : ¬ (a.val + 1 = i.val ∧ a = i) := fun h => by have := congrArg Fin.val h.2; omega
    simp [this]
  · by_cases hlt : a < b
    · simp [hab, hlt]
    · have : ¬ (a.val + 1 = i.val ∧ b = i) := fun h => hlt (by rw [Fin.lt_def, h.2]; omega)
      simp [hab, hlt, this]

theorem superdiagonal_sum_single (i : Fin n) (hi : 0 < i.val) (s : x.K) :
    (∑ a : Fin n, ∑ b : Fin n, if a.val + 1 = b.val then
      (of fun a b : Fin n => if a.val + 1 = i.val ∧ b = i then s else 0) a b else 0) = s := by
  have h1 : (i.val - 1) + 1 = i.val := by omega
  rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n), Finset.sum_eq_single i]
  · simp [h1]
  · intro b _ hb
    simp only [of_apply]
    rw [ite_eq_right_iff]; intro _; rw [ite_eq_right_iff]; intro h; exact absurd h.2 hb
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [of_apply]
    rw [ite_eq_right_iff]; intro _; rw [ite_eq_right_iff]; intro h
    exact absurd (Fin.ext (by simp only; omega)) ha
  · simp

theorem F_shift (D : LocalCorrespondence.Ms x) {φ : Fn x n} {δ : ℝ}
    (hδ : ∀ X Y : Matrix (Fin n) (Fin n) x.K, (∀ i j, ‖X i j - Y i j‖ < δ) → φ X = φ Y)
    (hδ0 : 0 < δ) (M : Matrix (Fin n) (Fin n) x.K) (i : Fin n) (hi : 0 < i.val) (s : x.K)
    (hs : ∀ b, ‖s * M i b‖ < δ) : PsiUnipotentIntegral D φ M = (D.ψ s : ℂ) * PsiUnipotentIntegral D φ M := by
  have := D.haar
  have e1 : ∀ v, φ (unip (v + ev1 i s) * M) * psiN D (v + ev1 i s) =
      (D.ψ s : ℂ) * (φ (unip v * M) * psiN D v) := by
    intro v
    have hφe : φ (unip (v + ev1 i s) * M) = φ (unip v * M) := by
      rw [unip_add_superdiagonal_single, Matrix.add_mul]
      refine hδ _ _ fun a b => ?_
      rw [Matrix.add_apply, add_sub_cancel_left, mul_apply]
      simp only [of_apply]
      by_cases ha : a.val + 1 = i.val
      · rw [Finset.sum_eq_single i]
        · rw [if_pos ⟨ha, rfl⟩]; exact hs b
        · intro c _ hc; rw [if_neg (fun h => hc h.2), zero_mul]
        · simp
      · rw [Finset.sum_eq_zero (fun c _ => by rw [if_neg (fun h => ha h.1), zero_mul]), norm_zero]
        exact hδ0
    have hψ : psiN D (v + ev1 i s) = psiN D v * (D.ψ s : ℂ) := by
      unfold psiN
      have hsum : (∑ a : Fin n, ∑ b : Fin n, if a.val + 1 = b.val then unip (v + ev1 i s) a b else 0) =
          (∑ a : Fin n, ∑ b : Fin n, if a.val + 1 = b.val then unip v a b else 0) +
          ∑ a : Fin n, ∑ b : Fin n, if a.val + 1 = b.val then
            (of fun a b : Fin n => if a.val + 1 = i.val ∧ b = i then s else 0) a b else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [unip_add_superdiagonal_single]
        split_ifs <;> simp
      rw [hsum, superdiagonal_sum_single i hi s, ArtinGaloisProofs.HessenbergFourierIdentity.psi_add]
    rw [hφe, hψ]; ring
  unfold PsiUnipotentIntegral
  calc (∫ v, φ (unip v * M) * psiN D v ∂Measure.pi fun _ => D.dx)
      = ∫ v, φ (unip (v + ev1 i s) * M) * psiN D (v + ev1 i s) ∂Measure.pi fun _ => D.dx :=
        (integral_add_right_eq_self (μ := Measure.pi fun _ : UnipotentIndex n => D.dx)
          (fun v => φ (unip v * M) * psiN D v) (ev1 i s)).symm
    _ = _ := by simp only [e1]; rw [integral_const_mul]

theorem F_zero_small (D : LocalCorrespondence.Ms x) {φ : Fn x n} {δ : ℝ}
    (hδ : ∀ X Y : Matrix (Fin n) (Fin n) x.K, (∀ i j, ‖X i j - Y i j‖ < δ) → φ X = φ Y)
    (hδ0 : 0 < δ) (M : Matrix (Fin n) (Fin n) x.K) (i : Fin n) (hi : 0 < i.val) (s : x.K)
    (hψ : (D.ψ s : ℂ) ≠ 1) (hs : ∀ b, ‖s * M i b‖ < δ) : PsiUnipotentIntegral D φ M = 0 := by
  have h := F_shift D hδ hδ0 M i hi s hs
  have : (1 - (D.ψ s : ℂ)) * PsiUnipotentIntegral D φ M = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (sub_eq_zero.1 h1).symm hψ
  · exact h1

theorem diag_le {D : LocalCorrespondence.Ms x} {φ : Fn x n} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ X, φ X ≠ 0 → ∀ i j, ‖X i j‖ ≤ R) (d : Fin n → x.K) (k : x.G n) (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n))
    (h : PsiUnipotentIntegral D φ (diagonal d * k.val) ≠ 0) (i : Fin n) : ‖d i‖ ≤ R := by
  obtain ⟨v, hv⟩ := F_ne h
  have e : unip v * (diagonal d * k.val) * (k⁻¹).val = unip v * diagonal d := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have hb := SymplecticTransfer.norm_mul_entry_le_nonarchimedean hR0 zero_le_one (hR _ hv) (SymplecticTransfer.mem_integralGLSubgroup.1 hk).2 i i
  rw [e, mul_one, mul_diagonal, unip_diag, one_mul] at hb
  exact hb

theorem diag_ge (D : LocalCorrespondence.Ms x) {φ : Fn x n} {δ : ℝ}
    (hδ : ∀ X Y : Matrix (Fin n) (Fin n) x.K, (∀ i j, ‖X i j - Y i j‖ < δ) → φ X = φ Y)
    (hδ0 : 0 < δ) (s : x.K) (hψ : (D.ψ s : ℂ) ≠ 1) (d : Fin n → x.K) (k : x.G n)
    (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) (h : PsiUnipotentIntegral D φ (diagonal d * k.val) ≠ 0) (i : Fin n) (hi : 0 < i.val) :
    δ ≤ ‖s‖ * ‖d i‖ := by
  by_contra hc
  push Not at hc
  refine h (F_zero_small D hδ hδ0 _ i hi s hψ fun b => ?_)
  rw [diagonal_mul, norm_mul, norm_mul, ← mul_assoc]
  refine lt_of_le_of_lt ?_ hc
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((SymplecticTransfer.mem_integralGLSubgroup.1 hk).1 i b)

end ArtinGaloisProofs.z6dec
