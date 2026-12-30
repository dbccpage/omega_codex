import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.GeneratorMatrix

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem productBasisMatrix_zero_block (TD : CyclotomicTiltData p Cb) {I : Type} [Nonempty I] {n : ℕ}
    (H1 : Subgroup (baseGaloisGroup p)) (U : baseGaloisGroup p → I → I → Cb)
    (hUm : ∀ σ ∈ H1, isNullColMatrix (U σ))
    (γ : baseGaloisGroup p) (hγk : ∀ k : ℕ, γ ^ (p ^ k) ∈ H1)
    (B : I → I → Cb) (hB : isNullColMatrix B) (hB3 : matrixSupNorm (B - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(3 : ℤ)))
    (e : Fin (n + 1) → Cb) (he0 : e 0 = 1)
    (g X : Fin (n + 1) × I → Fin (n + 1) × I → Cb) (hg : isNullColMatrix g) (hX : isNullColMatrix X)
    (hX1 : matrixSupNorm X < 1) (hW : isNullColMatrix (productBasisMatrix e B))
    (hW1 : matrixSupNorm (productBasisMatrix e B) ≤ 1)
    (hgW : g = tsumMatrixMul (productBasisMatrix e B) (infiniteIdentityMatrix + X))
    (hfix : ∀ τ ∈ H1 ⊓ cyclotomicCharKer p,
      tsumMatrixMul (blockDiagonalOf (U τ)) (tiltEntrywiseSmul p τ g) = g)
    (hdec : ∀ k : ℕ, matrixSupNorm (tsumMatrixMul (blockDiagonalOf (U (γ ^ (p ^ k))))
      (tiltEntrywiseSmul p (γ ^ (p ^ k)) g) - g) ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) :
    ∃ B2 B2' : I → I → Cb, isNullColMatrix B2 ∧ isNullColMatrix B2' ∧ tsumMatrixMul B2 B2' = infiniteIdentityMatrix ∧
      tsumMatrixMul B2' B2 = infiniteIdentityMatrix ∧ matrixSupNorm (B2 - infiniteIdentityMatrix) < 1 ∧
      matrixSupNorm (B2' - infiniteIdentityMatrix) < 1 ∧
      (∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tsumMatrixMul (U τ) (fun i j => τ • B2 i j) = B2) ∧
      ∀ k : ℕ, matrixSupNorm (tsumMatrixMul B2' (tsumMatrixMul (U (γ ^ (p ^ k)))
        (fun i j => γ ^ (p ^ k) • B2 i j)) - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-((p : ℝ) ^ k)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h3 : (p : ℝ) ^ (-(3 : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp1 (by norm_num)
  set B2 : I → I → Cb := fun k j => g (0, k) (0, j) with hyp91
  have hinj : Function.Injective (fun k : I => ((0 : Fin (n + 1)), k)) := fun x y h => by
    simpa using h
  have hB2 : isNullColMatrix B2 := by
    obtain ⟨C, hC⟩ := hg.1
    exact ⟨⟨C, fun k j => hC _ _⟩, fun j => (hg.2 (0, j)).comp hinj.tendsto_cofinite⟩
  have hgsplit : g = productBasisMatrix e B + tsumMatrixMul (productBasisMatrix e B) X := by
    rw [hgW, tsumMatrixMul_add hW isMat_one hX, tsumMatrixMul_infiniteIdentityMatrix]
  have hWblk : ∀ k j, productBasisMatrix e B (0, k) (0, j) = B k j := by
    intro k j; simp [productBasisMatrix, he0]
  have hXmax : ∀ r c, ‖tsumMatrixMul (productBasisMatrix e B) X r c‖ ≤ matrixSupNorm X := by
    intro r c
    have := norm_tsumMatrixMul_apply_le zero_le_one (matrixSupNorm_nonneg X)
      (fun i j => (norm_entry_le_matrixSupNorm hW i j).trans hW1) (fun i j => norm_entry_le_matrixSupNorm hX i j) r c
    simpa using this
  let bb : nullColMatrix Cb I := ⟨B, hB⟩
  have hBm1 : isNullColMatrix (B - (infiniteIdentityMatrix : I → I → Cb)) := (bb - 1).2
  set β := max ((p : ℝ) ^ (-(3 : ℤ))) (matrixSupNorm X) with hβ
  have hβ1 : β < 1 := max_lt h3 hX1
  have hB2n : matrixSupNorm (B2 - infiniteIdentityMatrix) ≤ β := by
    refine matrixSupNorm_le_of_forall_le (le_trans (matrixSupNorm_nonneg _) (le_max_right _ _)) fun k j => ?_
    have e1 : (B2 - (infiniteIdentityMatrix : I → I → Cb)) k j =
        (B - (infiniteIdentityMatrix : I → I → Cb)) k j + tsumMatrixMul (productBasisMatrix e B) X (0, k) (0, j) := by
      simp only [Pi.sub_apply, hyp91]
      rw [hgsplit, Pi.add_apply, Pi.add_apply, hWblk]
      ring
    rw [e1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max ((norm_entry_le_matrixSupNorm hBm1 k j).trans hB3) (hXmax _ _))
  let bM : nullColMatrix Cb I := ⟨B2, hB2⟩
  have hbM : ‖bM - 1‖ < 1 := by
    rw [nullColMatrix_norm_eq]; exact lt_of_le_of_lt hB2n hβ1
  let u := Units.oneSub (1 - bM) (by rwa [norm_sub_rev])
  have hu : (u : nullColMatrix Cb I) = bM := by
    simp only [u, Units.val_oneSub, sub_sub_cancel]
  let b'M : nullColMatrix Cb I := ((u⁻¹ : (nullColMatrix Cb I)ˣ) : nullColMatrix Cb I)
  have h1 : bM * b'M = 1 := by rw [← hu]; exact u.mul_inv
  have h2 : b'M * bM = 1 := by rw [← hu]; exact u.inv_mul
  have hb'le : ‖b'M‖ ≤ 1 := nullColMatrix_norm_inv_le_one bM b'M h2 hbM
  have hb'1 : ‖b'M - 1‖ < 1 := by
    have e2 : b'M - 1 = b'M * (1 - bM) := by rw [mul_sub, h2, mul_one]
    rw [e2]
    calc ‖b'M * (1 - bM)‖ ≤ ‖b'M‖ * ‖1 - bM‖ := norm_mul_le _ _
      _ ≤ 1 * ‖1 - bM‖ := mul_le_mul_of_nonneg_right hb'le (norm_nonneg _)
      _ < 1 := by rw [one_mul, norm_sub_rev]; exact hbM
  refine ⟨B2, b'M.1, hB2, b'M.2, ?_, ?_, lt_of_le_of_lt hB2n hβ1, ?_, ?_, ?_⟩
  · have h := congrArg Subtype.val h1
    rwa [nullColMatrix_val_mul, nullColMatrix_val_one] at h
  · have h := congrArg Subtype.val h2
    rwa [nullColMatrix_val_mul, nullColMatrix_val_one] at h
  · have h := hb'1
    rw [nullColMatrix_norm_eq] at h
    exact h
  · intro τ hτ
    funext k j
    have h := congrFun (congrFun (hfix τ hτ) (0, k)) (0, j)
    rw [blockDiagonalOf_mul] at h
    exact h
  · intro k
    have hσ : γ ^ (p ^ k) ∈ H1 := hγk k
    let uM : nullColMatrix Cb I := ⟨U (γ ^ (p ^ k)), hUm _ hσ⟩
    let maximalProLExtension : nullColMatrix Cb I :=
      ⟨fun i j => γ ^ (p ^ k) • B2 i j, tiltEntrywiseSmul_isMat TD (γ ^ (p ^ k)) hB2⟩
    let dM : nullColMatrix Cb (Fin (n + 1) × I) := ⟨blockDiagonalOf (U (γ ^ (p ^ k))),
      blockDiagonalOf_isMat (hUm _ hσ)⟩
    let aM : nullColMatrix Cb (Fin (n + 1) × I) :=
      ⟨tiltEntrywiseSmul p (γ ^ (p ^ k)) g, tiltEntrywiseSmul_isMat TD (γ ^ (p ^ k)) hg⟩
    let gM : nullColMatrix Cb (Fin (n + 1) × I) := ⟨g, hg⟩
    have norms_le_uniformBound : isNullColMatrix (tsumMatrixMul (blockDiagonalOf (U (γ ^ (p ^ k))))
        (tiltEntrywiseSmul p (γ ^ (p ^ k)) g) - g) := (dM * aM - gM).2
    have hbound : ‖uM * maximalProLExtension - bM‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ k)) := by
      rw [nullColMatrix_norm_eq]
      refine matrixSupNorm_le_of_forall_le (by positivity) fun a c => ?_
      have h := (norm_entry_le_matrixSupNorm norms_le_uniformBound (0, a) (0, c)).trans (hdec k)
      rw [Pi.sub_apply, Pi.sub_apply, blockDiagonalOf_mul] at h
      exact h
    have e3 : b'M * (uM * maximalProLExtension) - 1 = b'M * (uM * maximalProLExtension - bM) := by rw [mul_sub, h2]
    have h4 : ‖b'M * (uM * maximalProLExtension) - 1‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ k)) := by
      rw [e3]
      calc ‖b'M * (uM * maximalProLExtension - bM)‖ ≤ ‖b'M‖ * ‖uM * maximalProLExtension - bM‖ := norm_mul_le _ _
        _ ≤ 1 * (p : ℝ) ^ (-((p : ℝ) ^ k)) :=
          mul_le_mul hb'le hbound (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    rw [nullColMatrix_norm_eq] at h4
    exact h4

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
