import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryDecomposition.CosetCount
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6dec
variable {x : LocalCorrespondence.LF} {n : ℕ}

def fE (D : LocalCorrespondence.Ms x) (φ : Fn x n) (C : x.G n) (N : ℂ) (t : x.K) : ℂ := PsiUnipotentIntegral D φ (dg t * C.val) / N

def ElementaryPiece (D : LocalCorrespondence.Ms x) (φ : Fn x n) (m : ℕ) (C : x.G n) (N : ℂ) (M : Matrix (Fin n) (Fin n) x.K) : ℂ :=
  if InElementarySupport m M then PsiUnipotentIntegral D φ (M * C.val) / N else 0

theorem unip_mul_diagonal_of_eq_zero (v : UnipotentIndex n → x.K) (d : Fin n → x.K) (hd : ∀ i : Fin n, i.val ≠ 0 → d i = 0) :
    unip v * diagonal d = diagonal d := by
  refine Matrix.ext fun a b => ?_
  rw [mul_diagonal]
  by_cases hb : b.val = 0
  · rcases lt_trichotomy a b with h | rfl | h
    · exact absurd h (by rw [Fin.lt_def]; omega)
    · rw [unip_diag, one_mul, diagonal_apply_eq]
    · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt v h, zero_mul, diagonal_apply_ne _ h.ne']
  · rw [hd b hb, mul_zero]
    by_cases hab : a = b
    · subst hab; rw [diagonal_apply_eq, hd a hb]
    · rw [diagonal_apply_ne _ hab]

theorem firstDiagonal_sub (t t' : x.K) : (dg t' : Matrix (Fin n) (Fin n) x.K) - dg t =
    diagonal fun i => if i.val = 0 then t' - t else 0 := by
  simp only [dg, diagonal_sub]; congr 1; funext i; split_ifs <;> simp

theorem diff_entry (v : UnipotentIndex n → x.K) (t t' : x.K) (C : Matrix (Fin n) (Fin n) x.K) (a b : Fin n) :
    (unip v * dg t' * C : Matrix (Fin n) (Fin n) x.K) a b - (unip v * dg t * C : Matrix (Fin n) (Fin n) x.K) a b =
      if a.val = 0 then (t' - t) * C a b else 0 := by
  rw [← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub, firstDiagonal_sub,
    unip_mul_diagonal_of_eq_zero v _ (fun i hi => if_neg hi), diagonal_mul]
  split_ifs <;> simp

theorem isLocallyConstant_fE (D : LocalCorrespondence.Ms x) {φ : Fn x n} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ X Y : Matrix (Fin n) (Fin n) x.K, (∀ i j, ‖X i j - Y i j‖ < δ) → φ X = φ Y)
    (C : x.G n) (N : ℂ) : IsLocallyConstant (fE D φ C N) := by
  set B : ℝ := ‖(show Fin n → Fin n → x.K from C.val)‖
  have hB : ∀ a b, ‖C.val a b‖ ≤ B := fun a b =>
    (norm_le_pi_norm _ b).trans (norm_le_pi_norm (show Fin n → Fin n → x.K from C.val) a)
  have hB0 : 0 ≤ B := norm_nonneg _
  rw [IsLocallyConstant.iff_exists_open]
  intro t
  refine ⟨Metric.ball t (δ / (B + 1)), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), fun t' ht' => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at ht'
  unfold fE PsiUnipotentIntegral
  congr 2; funext v
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine hδ _ _ fun a b => ?_
  rw [diff_entry]
  split_ifs
  · rw [norm_mul]
    calc ‖t' - t‖ * ‖C.val a b‖ ≤ ‖t' - t‖ * (B + 1) :=
          mul_le_mul_of_nonneg_left ((hB a b).trans (by linarith)) (norm_nonneg _)
      _ < δ / (B + 1) * (B + 1) := mul_lt_mul_of_pos_right ht' (by linarith)
      _ = δ := by field_simp
  · rw [norm_zero]; exact hδ0

theorem hasCompactSupport_fE (D : LocalCorrespondence.Ms x) {φ : Fn x n} {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ X, φ X ≠ 0 → ∀ i j, ‖X i j‖ ≤ R)
    (hn : 1 ≤ n) (C : x.G n) (N : ℂ) : HasCompactSupport (fE D φ C N) := by
  set B : ℝ := ‖(show Fin n → Fin n → x.K from (C⁻¹).val)‖
  have hB : ∀ a b, ‖(C⁻¹).val a b‖ ≤ B := fun a b =>
    (norm_le_pi_norm _ b).trans (norm_le_pi_norm (show Fin n → Fin n → x.K from (C⁻¹).val) a)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : x.K) (R * B)) fun t ht => ?_
  by_contra hne
  apply ht
  rw [mem_closedBall_zero_iff]
  have h1 : PsiUnipotentIntegral D φ (dg t * C.val) ≠ 0 := fun h => hne (by unfold fE; rw [h, zero_div])
  obtain ⟨v, hv⟩ := F_ne h1
  have i0 : Fin n := ⟨0, by omega⟩
  have e : unip v * (dg t * C.val) * (C⁻¹).val = unip v * dg t := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have hb := SymplecticTransfer.norm_mul_entry_le_nonarchimedean hR0 (norm_nonneg _) (hR _ hv) hB (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩
  rw [e] at hb
  have h00 : (unip v * dg t : Matrix (Fin n) (Fin n) x.K) ⟨0, by omega⟩ ⟨0, by omega⟩ = t := by
    simp [dg, mul_diagonal, unip_diag]
  rw [h00] at hb
  exact hb

theorem isEl_fE_PhiE (D : LocalCorrespondence.Ms x) {φ : Fn x n} (hφ : IsSchwartzVanishingIf false φ) {δ R : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ X Y : Matrix (Fin n) (Fin n) x.K, (∀ i j, ‖X i j - Y i j‖ < δ) → φ X = φ Y)
    (hR0 : 0 ≤ R) (hR : ∀ X, φ X ≠ 0 → ∀ i j, ‖X i j‖ ≤ R)
    {m1 : ℕ} (hm1 : R * (SymplecticTransfer.qv x.v)⁻¹ ^ m1 < δ) (hm1' : 1 ≤ m1) (hn : 1 ≤ n)
    {m : ℕ} (hm : 0 < m) (C : x.G n)
    (hC : ∀ j : Matrix (Fin n) (Fin n) x.K, SymplecticTransfer.Cong x.v m j → SymplecticTransfer.Cong x.v m1 ((C⁻¹).val * j * C.val))
    (N : ℂ) : IsElementaryFunction D (fE D φ C N) m (ElementaryPiece D φ m C N) := by
  refine ⟨hm, isLocallyConstant_fE D hδ0 hδ C N, hasCompactSupport_fE D hR0 hR hn C N, fun v t j ht hj => ?_, fun g hg => ?_⟩
  · have hP : InElementarySupport m (unip v * dg t * j) := ⟨v, t, j, ht, hj, rfl⟩
    unfold ElementaryPiece fE
    rw [if_pos hP, Matrix.mul_assoc, Matrix.mul_assoc, Fpsi_unipotent_mul D hφ, mul_div_assoc]
    congr 2
    have e : dg t * (j * C.val) = dg t * C.val * ((C⁻¹).val * j * C.val) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C.val, ← Matrix.mul_assoc C.val, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, Matrix.one_mul]
    rw [e, Fpsi_mul_congruence hR0 hR hδ hm1 hm1' (hC j ((inK_iff_congruent m j).1 hj))]
  · unfold ElementaryPiece at hg
    by_contra hc
    exact hg (if_neg hc)

theorem elementaryPiece_mul_inv (D : LocalCorrespondence.Ms x) (φ : Fn x n) (m : ℕ) (C g : x.G n) (N : ℂ) :
    ElementaryPiece D φ m C N (g * C⁻¹).val = if InElementarySupport m (g * C⁻¹).val then PsiUnipotentIntegral D φ g.val / N else 0 := by
  unfold ElementaryPiece
  rw [← Units.val_mul, inv_mul_cancel_right]

end ArtinGaloisProofs.z6dec
