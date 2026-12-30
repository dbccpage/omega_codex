import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.GeneratorRelation

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
variable {I : Type} {n : ℕ}

theorem blockDiagonalOf_mul_smul_productBasisMatrix (γ : baseGaloisGroup p) (Uγ : I → I → Cb) (e : Fin (n + 1) → Cb)
    (B V : I → I → Cb) (A : Fin (n + 1) × I → Fin (n + 1) × I → Cb) (hA : isNullColMatrix A)
    (hW1 : ∀ r c, ‖productBasisMatrix e B r c‖ ≤ 1)
    (hBV : tsumMatrixMul B V = tsumMatrixMul Uγ (tiltEntrywiseSmul p γ B))
    (hsum : ∀ i j j', ∑ i', e i' * A (i', j') (i, j) = γ • e i * V j' j) :
    tsumMatrixMul (blockDiagonalOf Uγ) (tiltEntrywiseSmul p γ (productBasisMatrix e B)) =
      tsumMatrixMul (productBasisMatrix e B) A := by
  funext r c
  obtain ⟨a, k⟩ := r
  obtain ⟨i, j⟩ := c
  rw [blockDiagonalOf_mul]
  by_cases ha : a = 0
  · subst ha
    have hL : ∑' k', Uγ k k' * tiltEntrywiseSmul p γ (productBasisMatrix e B) (0, k') (i, j) =
        γ • e i * tsumMatrixMul B V k j := by
      rw [hBV]
      simp only [tiltEntrywiseSmul, productBasisMatrix, if_true, tsumMatrixMul]
      rw [← tsum_mul_left]
      exact tsum_congr fun k' => by rw [smul_mul']; ring
    have hR : tsumMatrixMul (productBasisMatrix e B) A (0, k) (i, j) =
        ∑' j', B k j' * (γ • e i * V j' j) := by
      show ∑' r, productBasisMatrix e B (0, k) r * A r (i, j) = _
      rw [tsum_fin_prod_eq_tsum_sum _ (tendsto_cofinite_mul_zero_of_bounded (fun r => hW1 (0, k) r)
        (isNullColMatrix_tendsto_column hA (i, j)))]
      refine tsum_congr fun j' => ?_
      simp only [productBasisMatrix, if_true]
      rw [← hsum i j j', Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ => by ring
    rw [hL, hR]
    unfold tsumMatrixMul
    rw [← tsum_mul_left]
    exact tsum_congr fun j' => by ring
  · have hL : ∀ k', tiltEntrywiseSmul p γ (productBasisMatrix e B) (a, k') (i, j) = 0 := fun k' => by
      simp [tiltEntrywiseSmul, productBasisMatrix, ha]
    simp only [hL, mul_zero, tsum_zero]
    unfold tsumMatrixMul
    have : ∀ r, productBasisMatrix e B (a, k) r * A r (i, j) = 0 := fun r => by
      simp [productBasisMatrix, ha]
    simp only [this, tsum_zero]

omit [CharP Cb p] [PerfectRing Cb p] in
theorem blockDiagonalOf_mul_smul_productBasisMatrix_eq_self (τ : baseGaloisGroup p) (Uτ : I → I → Cb) (e : Fin (n + 1) → Cb)
    (B : I → I → Cb) (he : ∀ i, τ • e i = e i)
    (hB : tsumMatrixMul Uτ (fun i j => τ • B i j) = B) :
    tsumMatrixMul (blockDiagonalOf Uτ) (tiltEntrywiseSmul p τ (productBasisMatrix e B)) = productBasisMatrix e B := by
  funext r c
  obtain ⟨a, k⟩ := r
  obtain ⟨i, j⟩ := c
  rw [blockDiagonalOf_mul]
  by_cases ha : a = 0
  · subst ha
    simp only [tiltEntrywiseSmul, productBasisMatrix, if_true]
    have := congrFun (congrFun hB k) j
    unfold tsumMatrixMul at this
    rw [← this, ← tsum_mul_left]
    exact tsum_congr fun k' => by rw [smul_mul', he i]; ring
  · simp [tiltEntrywiseSmul, productBasisMatrix, ha]

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
