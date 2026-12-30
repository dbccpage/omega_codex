import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryDecomposition.HessenbergIntegral
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6dec
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem phi_lc {φ : Fn x n} (hφ : IsSchwartzVanishingIf false φ) :
    ∃ δ > 0, ∀ X Y : Matrix (Fin n) (Fin n) x.K, (∀ i j, ‖X i j - Y i j‖ < δ) → φ X = φ Y := by
  have hφ1 : IsLocallyConstant φ ∧ HasCompactSupport φ := hφ.1
  obtain ⟨δ, hδ, h⟩ := ArtinGaloisProofs.HessenbergFourierIdentity.unif_lc (E := Fin n → Fin n → x.K) (f := φ) hφ1.1 hφ1.2
  refine ⟨δ, hδ, fun X Y hXY => h X Y ?_⟩
  exact (pi_norm_lt_iff hδ).2 fun i => (pi_norm_lt_iff hδ).2 fun j => hXY i j

theorem inv_residueCard_pow_pos₂ (m : ℕ) : 0 < (SymplecticTransfer.qv x.v)⁻¹ ^ m := pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ x.v)) m

theorem right_invariant_of_congruence {φ : Fn x n} {δ R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ X, φ X ≠ 0 → ∀ i j, ‖X i j‖ ≤ R)
    (hδ : ∀ X Y : Matrix (Fin n) (Fin n) x.K, (∀ i j, ‖X i j - Y i j‖ < δ) → φ X = φ Y)
    {m : ℕ} (hm : R * (SymplecticTransfer.qv x.v)⁻¹ ^ m < δ) (hm1 : 1 ≤ m) {j : Matrix (Fin n) (Fin n) x.K}
    (hj : SymplecticTransfer.Cong x.v m j) (X : Matrix (Fin n) (Fin n) x.K) : φ (X * j) = φ X := by
  have key : (∀ i k, ‖X i k‖ ≤ R) → φ (X * j) = φ X := fun hX => hδ _ _ fun i k => by
    have e : (X * j) i k - X i k = (X * (j - 1)) i k := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    rw [e]
    exact lt_of_le_of_lt (SymplecticTransfer.norm_mul_entry_le_nonarchimedean hR0 (inv_residueCard_pow_pos₂ m).le hX hj i k) hm
  by_cases h1 : φ X ≠ 0
  · exact key (hR X h1)
  by_cases h2 : φ (X * j) ≠ 0
  · refine key fun i k => ?_
    have hv := (hj.mono hm1).vec (x := X i) hR0 fun l => by
      have := hR _ h2 i l
      simpa [vecMul, dotProduct, mul_apply] using this
    exact (norm_le_pi_norm (X i) k).trans hv
  · push Not at h1 h2; rw [h1, h2]

theorem Fpsi_mul_congruence {D : LocalCorrespondence.Ms x} {φ : Fn x n} {δ R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ X, φ X ≠ 0 → ∀ i j, ‖X i j‖ ≤ R)
    (hδ : ∀ X Y : Matrix (Fin n) (Fin n) x.K, (∀ i j, ‖X i j - Y i j‖ < δ) → φ X = φ Y)
    {m : ℕ} (hm : R * (SymplecticTransfer.qv x.v)⁻¹ ^ m < δ) (hm1 : 1 ≤ m) {j : Matrix (Fin n) (Fin n) x.K}
    (hj : SymplecticTransfer.Cong x.v m j) (M : Matrix (Fin n) (Fin n) x.K) : PsiUnipotentIntegral D φ (M * j) = PsiUnipotentIntegral D φ M := by
  unfold PsiUnipotentIntegral
  congr 1; funext v
  rw [← Matrix.mul_assoc, right_invariant_of_congruence hR0 hR hδ hm hm1 hj]

theorem F_ne {D : LocalCorrespondence.Ms x} {φ : Fn x n} {M : Matrix (Fin n) (Fin n) x.K} (h : PsiUnipotentIntegral D φ M ≠ 0) :
    ∃ v, φ (unip v * M) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold PsiUnipotentIntegral
  simp [hc]

def pm (v w : UnipotentIndex n → x.K) : UnipotentIndex n → x.K := fun s => (unip v * unip w) s.1.1 s.1.2

theorem expand (v w : UnipotentIndex n → x.K) {i j : Fin n} (hij : i < j) :
    (unip v * unip w) i j = v ⟨(i, j), hij⟩ + w ⟨(i, j), hij⟩ +
      ∑ k, if i < k ∧ k < j then unip v i k * unip w k j else 0 := by
  rw [mul_apply]
  have : ∀ k, unip v i k * unip w k j = (if k = j then v ⟨(i, j), hij⟩ else 0) +
      (if k = i then w ⟨(i, j), hij⟩ else 0) + (if i < k ∧ k < j then unip v i k * unip w k j else 0) := by
    intro k
    rcases lt_trichotomy k i with h | rfl | h
    · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt v h]; simp [h.ne, (h.trans hij).ne, not_lt.2 h.le]
    · simp [hij.ne, unip_diag, ArtinGaloisProofs.HessenbergFourierIdentity.unip_lt w hij]
    · rcases lt_trichotomy k j with h' | rfl | h'
      · simp [h.ne', h'.ne, h, h']
      · simp [h.ne', unip_diag, ArtinGaloisProofs.HessenbergFourierIdentity.unip_lt v hij]
      · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt w h']; simp [h'.ne', h.ne', not_lt.2 h'.le]
  rw [Finset.sum_congr rfl (fun k _ => this k)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem unip_mulCoords (v w : UnipotentIndex n → x.K) : unip (pm v w) = unip v * unip w := by
  refine Matrix.ext fun i j => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_lt _ h]; rfl
  · rw [unip_diag, mul_apply, Finset.sum_eq_single i]
    · simp [unip_diag]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt v h, zero_mul]
      · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt w h, mul_zero]
    · simp
  · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt _ h, mul_apply, Finset.sum_eq_zero]
    intro k _
    rcases lt_or_ge k i with h1 | h1
    · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt v h1, zero_mul]
    · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_gt w (lt_of_lt_of_le h h1), mul_zero]

theorem measurePreserving_unipotent_mul (D : LocalCorrespondence.Ms x) (w : UnipotentIndex n → x.K) :
    MeasurePreserving (fun v => pm v w) (Measure.pi fun _ : UnipotentIndex n => D.dx) (Measure.pi fun _ : UnipotentIndex n => D.dx) := by
  have := D.haar
  have key := ArtinGaloisProofs.HessenbergFourierIdentity.tri_mp D.dx (fun s : UnipotentIndex n => ArtinGaloisProofs.HessenbergFourierIdentity.gap s) n
    (fun s v => w s + ∑ k, if s.1.1 < k ∧ k < s.1.2 then unip v s.1.1 k * unip w k s.1.2 else 0)
    (fun s => measurable_const.add (Finset.measurable_sum _ fun k _ => by
      split_ifs
      · exact ((ArtinGaloisProofs.HessenbergFourierIdentity.unip_cont s.1.1 k).measurable).mul_const _
      · exact measurable_const))
    (fun s v v' H => by
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h
      · rw [ArtinGaloisProofs.HessenbergFourierIdentity.unip_lt v h.1, ArtinGaloisProofs.HessenbergFourierIdentity.unip_lt v' h.1, H]
        simp only [ArtinGaloisProofs.HessenbergFourierIdentity.gap]; have := h.2; rw [Fin.lt_def] at this; omega
      · rfl)
    (fun s v h => by
      simp only [ArtinGaloisProofs.HessenbergFourierIdentity.gap] at h; have := s.1.2.isLt; omega)
  convert key using 1
  funext v s
  simp only [pm]
  rw [expand v w s.2, add_assoc]

theorem superdiagonal_sum_unip_mul (v w : UnipotentIndex n → x.K) :
    (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then unip (pm v w) i j else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then unip v i j else 0) +
        ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then unip w i j else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · have hij : i < j := by rw [Fin.lt_def]; omega
    rw [unip_mulCoords, expand v w hij, Finset.sum_eq_zero, add_zero, ArtinGaloisProofs.HessenbergFourierIdentity.unip_lt v hij,
      ArtinGaloisProofs.HessenbergFourierIdentity.unip_lt w hij]
    intro k _; rw [if_neg]; rw [Fin.lt_def, Fin.lt_def]; omega
  · simp

theorem unipotentCharacter_ne_zero₃ (D : LocalCorrespondence.Ms x) (v : UnipotentIndex n → x.K) : psiN D v ≠ 0 := by
  unfold psiN; exact Circle.coe_ne_zero _

theorem unipotentCharacter_mulCoords (D : LocalCorrespondence.Ms x) (v w : UnipotentIndex n → x.K) : psiN D (pm v w) = psiN D v * psiN D w := by
  unfold psiN; rw [superdiagonal_sum_unip_mul, ArtinGaloisProofs.HessenbergFourierIdentity.psi_add]

theorem unip_cont' : Continuous fun v : UnipotentIndex n → x.K => unip v :=
  continuous_pi fun i => continuous_pi fun j => ArtinGaloisProofs.HessenbergFourierIdentity.unip_cont i j

theorem continuous_unipotentCharacter (D : LocalCorrespondence.Ms x) : Continuous fun v : UnipotentIndex n → x.K => psiN D v := by
  unfold psiN
  exact (ArtinGaloisProofs.HessenbergFourierIdentity.psi_cont D).comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by
    split_ifs
    · exact ArtinGaloisProofs.HessenbergFourierIdentity.unip_cont i j
    · exact continuous_const)

theorem Fpsi_unipotent_mul (D : LocalCorrespondence.Ms x) {φ : Fn x n} (hφ : IsSchwartzVanishingIf false φ) (w : UnipotentIndex n → x.K)
    (M : Matrix (Fin n) (Fin n) x.K) : PsiUnipotentIntegral D φ (unip w * M) = (psiN D w)⁻¹ * PsiUnipotentIntegral D φ M := by
  have hφ1 : IsLocallyConstant φ ∧ HasCompactSupport φ := hφ.1
  have := D.haar
  set Hh : (UnipotentIndex n → x.K) → ℂ := fun u => φ (unip u * M) * psiN D u with hH
  have hHc : Continuous Hh :=
    (hφ1.1.continuous.comp (unip_cont'.matrix_mul continuous_const)).mul (continuous_unipotentCharacter D)
  have e1 : ∀ v, φ (unip v * (unip w * M)) * psiN D v = Hh (pm v w) * (psiN D w)⁻¹ := by
    intro v
    simp only [hH]
    rw [unip_mulCoords, Matrix.mul_assoc, unipotentCharacter_mulCoords, mul_assoc, mul_inv_cancel_right₀ (unipotentCharacter_ne_zero₃ D w)]
  have hp := measurePreserving_unipotent_mul D w
  unfold PsiUnipotentIntegral
  simp only [e1]
  rw [integral_mul_const, mul_comm]
  congr 1
  rw [← integral_map hp.measurable.aemeasurable (hp.map_eq ▸ hHc.aestronglyMeasurable), hp.map_eq]

end ArtinGaloisProofs.z6dec
