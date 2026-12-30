import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.BasisInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.FixedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.GeneratorPowerDecay
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.NumericalBounds

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

omit [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem matrixSupNorm_infiniteIdentityMatrix_le_one {J : Type} : matrixSupNorm (infiniteIdentityMatrix : J → J → Cb) ≤ 1 :=
  matrixSupNorm_le_of_forall_le zero_le_one fun i j => by unfold infiniteIdentityMatrix; split_ifs <;> simp

theorem tilt_decompletion_product_basis_construction (hp3 : 3 ≤ p) (TD : CyclotomicTiltData p Cb) (hEm : normFieldLevelProps p TD)
    (hT23 : TiltTateSenConditions p TD) (descentField2 : gammaActionOnNormField p TD) (hit : charPIterateSubOne p)
    {I : Type} [Nonempty I] (H1 : Subgroup (baseGaloisGroup p)) (U : baseGaloisGroup p → I → I → Cb)
    (hU : isIntegralContinuousCocycle p H1 U)
    (hU4 : ∀ σ ∈ H1, matrixSupNorm (U σ - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(4 : ℤ)))
    (B B' : I → I → Cb) (hB : isNullColMatrix B) (hB' : isNullColMatrix B')
    (hBB' : tsumMatrixMul B B' = infiniteIdentityMatrix) (hB'B : tsumMatrixMul B' B = infiniteIdentityMatrix)
    (hB3 : matrixSupNorm (B - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(3 : ℤ)))
    (hfix : ∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tsumMatrixMul (U τ) (fun i j => τ • B i j) = B)
    {d : ℕ} (e : Fin (d + 1) → Cb) (ep : ℝ) (m u : ℕ) (γ : baseGaloisGroup p)
    (he : ∀ i, ‖e i‖ ≤ 1 ∧ isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) (e i)) (hep0 : 0 ≤ ep)
    (hep : ep < 1 / 8)
    (hcrd : ∀ x : Cb, isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) x →
      ∃ a : Fin (d + 1) → Cb, (∀ i, a i ∈ (tiltKerChiFixed p : Set Cb)) ∧ x = ∑ i, a i * e i ∧
        ∀ i, ‖a i‖ ≤ (p : ℝ) ^ ep * ‖x‖)
    (hγ : γ ∈ H1) (hm : 2 ≤ m) (hu : ¬ p ∣ u)
    (hχ : cyclotomicCharPadicInt₂ p γ = ((1 + p ^ m * u : ℕ) : ℤ_[p]))
    (hγe : ∀ i, ‖γ • e i - e i‖ ≤ (p : ℝ) ^ (-(3 : ℤ))) :
    ∃ g X : Fin (d + 1) × I → Fin (d + 1) × I → Cb, isNullColMatrix g ∧ isNullColMatrix X ∧
      (∀ r c, X r c ∈ (tiltKerChiFixed p : Set Cb)) ∧ matrixSupNorm X < 1 ∧
      isNullColMatrix (productBasisMatrix e B) ∧ matrixSupNorm (productBasisMatrix e B) ≤ 1 ∧
      g = tsumMatrixMul (productBasisMatrix e B) (infiniteIdentityMatrix + X) ∧ matrixSupNorm g ≤ 1 ∧
      (∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tsumMatrixMul (blockDiagonalOf (U τ)) (tiltEntrywiseSmul p τ g) = g) ∧
      ∀ k : ℕ, matrixSupNorm (tsumMatrixMul (blockDiagonalOf (U (γ ^ (p ^ k))))
        (tiltEntrywiseSmul p (γ ^ (p ^ k)) g) - g) ≤ (p : ℝ) ^ (-((p : ℝ) ^ k)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hU' := hU
  obtain ⟨hUa, hUb, -⟩ := hU'
  choose! crd hcE hcS hcB using hcrd
  obtain ⟨hVm, hBV, hV3, hVf⟩ :=
    gammaMatrixInFixedBasis_spec TD H1 U hU hU4 B B' hB hB' hBB' hB'B hB3 hfix γ hγ
  obtain ⟨hAE, hAm, hA1, hAs⟩ := gammaProductMatrix_spec TD H1 γ hγ e (gammaMatrixInFixedBasis U B B' γ) ep crd
    hcE hcS hcB he hγe hVm hV3 hVf
  obtain ⟨hb1, hb2, hb3, hb0⟩ := decompletion_numerical_bounds hp3 m hm ep hep0 hep
  obtain ⟨X, Y, hXm, hYm, hXE, hYE, hXn, hYn, hPY⟩ :=
    exists_decompletion_tiltKerChiFixed_normFieldLevel p TD hEm hT23 m u γ hm hu hχ
      (gammaProductMatrix crd γ e (gammaMatrixInFixedBasis U B B' γ)) _ hAm hAE hb0 hb1 hA1
  set A := gammaProductMatrix crd γ e (gammaMatrixInFixedBasis U B B' γ) with hAdef
  have hBn : matrixSupNorm B ≤ 1 :=
    nullColMatrix_norm_le_one (⟨B, hB⟩ : nullColMatrix Cb I)
      (hB3.trans (zpow_lt_one_of_neg₀ hp1 (by norm_num)).le)
  obtain ⟨hWm, hW1⟩ := productBasisMatrix_isMat e B (fun i => (he i).1) hB hBn
  have hWe : ∀ r c, ‖productBasisMatrix e B r c‖ ≤ 1 := fun r c =>
    (norm_entry_le_matrixSupNorm hWm r c).trans hW1
  set W := productBasisMatrix e B with hWdef
  have hXlt : matrixSupNorm X < 1 := hXn.trans_lt hb3
  set P : Fin (d + 1) × I → Fin (d + 1) × I → Cb := infiniteIdentityMatrix + X with hPdef
  have hPm : isNullColMatrix P := isMat_add isMat_one hXm
  have hP1 : matrixSupNorm P ≤ 1 :=
    (matrixSupNorm_add_le_max isMat_one hXm).trans (max_le matrixSupNorm_infiniteIdentityMatrix_le_one hXlt.le)
  have hPE : ∀ r c, P r c ∈ (tiltKerChiFixed p : Set Cb) := fun r c σ hσ => by
    simp only [hPdef, Pi.add_apply]
    rw [smul_add, hXE r c σ hσ]
    congr 1
    unfold infiniteIdentityMatrix; split_ifs
    · exact smul_one σ
    · exact smul_zero σ
  have hgm : isNullColMatrix (tsumMatrixMul W P) := isMat_mul hWm hPm
  have hg1 : matrixSupNorm (tsumMatrixMul W P) ≤ 1 := by
    refine matrixSupNorm_le_of_forall_le zero_le_one fun r c => ?_
    have := norm_tsumMatrixMul_apply_le zero_le_one zero_le_one hWe
      (fun r c => (norm_entry_le_matrixSupNorm hPm r c).trans hP1) r c
    rwa [one_mul] at this
  have hDγ : isNullColMatrix (blockDiagonalOf (n := d) (U γ)) := blockDiagonalOf_isMat (hUa γ hγ).1
  have hrel : tsumMatrixMul (blockDiagonalOf (U γ)) (tiltEntrywiseSmul p γ (tsumMatrixMul W P)) =
      tsumMatrixMul (tsumMatrixMul W P) Y := by
    rw [tiltEntrywiseSmul_mul TD γ hWm hPm]
    calc tsumMatrixMul (blockDiagonalOf (U γ)) (tsumMatrixMul (tiltEntrywiseSmul p γ W) (tiltEntrywiseSmul p γ P))
        = tsumMatrixMul (tsumMatrixMul (blockDiagonalOf (U γ)) (tiltEntrywiseSmul p γ W))
            (tiltEntrywiseSmul p γ P) :=
          (tsumMatrixMul_assoc hDγ (tiltEntrywiseSmul_isMat TD γ hWm)
            (tiltEntrywiseSmul_isMat TD γ hPm)).symm
      _ = tsumMatrixMul (tsumMatrixMul W A) (tiltEntrywiseSmul p γ P) := by
          rw [blockDiagonalOf_mul_smul_productBasisMatrix γ (U γ) e B (gammaMatrixInFixedBasis U B B' γ) A hAm hWe hBV hAs]
      _ = tsumMatrixMul W (tsumMatrixMul A (tiltEntrywiseSmul p γ P)) :=
          tsumMatrixMul_assoc hWm hAm (tiltEntrywiseSmul_isMat TD γ hPm)
      _ = tsumMatrixMul W (tsumMatrixMul P Y) := by
          rw [show tiltEntrywiseSmul p γ P = fun i j => γ • P i j from rfl, hPdef, ← hPY]
      _ = tsumMatrixMul (tsumMatrixMul W P) Y := (tsumMatrixMul_assoc hWm hPm hYm).symm
  refine ⟨tsumMatrixMul W P, X, hgm, hXm, hXE, hXlt, hWm, hW1, rfl, hg1, fun τ hτ => ?_, ?_⟩
  · have hτP : tiltEntrywiseSmul p τ P = P := by
      funext r c; exact hPE r c τ hτ.2
    rw [tiltEntrywiseSmul_mul TD τ hWm hPm, hτP,
      ← tsumMatrixMul_assoc (blockDiagonalOf_isMat (hUa τ hτ.1).1) (tiltEntrywiseSmul_isMat TD τ hWm) hPm,
      blockDiagonalOf_mul_smul_productBasisMatrix_eq_self τ (U τ) e B (fun i => (he i).2 τ hτ) (hfix τ hτ)]
  · have hUt : ∀ k : ℕ, isNullColMatrix (blockDiagonalOf (n := d) (U (γ ^ k))) := fun k =>
      blockDiagonalOf_isMat (hUa _ (H1.pow_mem hγ k)).1
    have hU0 : blockDiagonalOf (n := d) (U 1) = infiniteIdentityMatrix := by
      rw [cocycle_one_eq_one_of_close H1 U hU hU4, blockDiagonalOf_one]
    have hcoc : ∀ k : ℕ, blockDiagonalOf (n := d) (U (γ ^ (k + 1))) =
        tsumMatrixMul (blockDiagonalOf (U γ)) (fun i j => γ • blockDiagonalOf (n := d) (U (γ ^ k)) i j) := by
      intro k
      rw [pow_succ', hUb γ hγ (γ ^ k) (H1.pow_mem hγ k), ← blockDiagonalOf_mulD]
      congr 1
      exact (tiltEntrywiseSmul_D γ (U (γ ^ k))).symm
    intro k
    exact matrixSupNorm_cocycle_pow_prime_pow_sub_le p TD hEm descentField2 hit m u γ (by omega) hχ
      (fun σ => blockDiagonalOf (n := d) (U σ)) hUt hU0 hcoc (tsumMatrixMul W P) Y hgm hg1 hYm hYE
      (hYn.trans hb2) hrel k

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
