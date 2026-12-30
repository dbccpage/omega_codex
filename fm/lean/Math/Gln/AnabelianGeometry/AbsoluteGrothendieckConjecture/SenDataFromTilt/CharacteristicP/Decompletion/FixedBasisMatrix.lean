import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.Matrices

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def gammaMatrixInFixedBasis {I : Type} (U : baseGaloisGroup p → I → I → Cb) (B B' : I → I → Cb) (γ : baseGaloisGroup p) :
    I → I → Cb :=
  tsumMatrixMul B' (tsumMatrixMul (U γ) (tiltEntrywiseSmul p γ B))

theorem conj_mem_inf_cyclotomicCharKer (H1 : Subgroup (baseGaloisGroup p)) (γ τ : baseGaloisGroup p) (hγ : γ ∈ H1)
    (hτ : τ ∈ H1 ⊓ cyclotomicCharKer p) : γ⁻¹ * τ * γ ∈ H1 ⊓ cyclotomicCharKer p := by
  refine ⟨H1.mul_mem (H1.mul_mem (H1.inv_mem hγ) hτ.1) hγ, ?_⟩
  have h2 : inertiaCyclotomicChar p τ = 1 := MonoidHom.mem_ker.1 hτ.2
  show inertiaCyclotomicChar p (γ⁻¹ * τ * γ) = 1
  rw [map_mul, map_mul, h2, mul_one, map_inv, inv_mul_cancel]

theorem gammaMatrixInFixedBasis_spec (TD : CyclotomicTiltData p Cb) {I : Type} [Nonempty I]
    (H1 : Subgroup (baseGaloisGroup p)) (U : baseGaloisGroup p → I → I → Cb) (hU : isIntegralContinuousCocycle p H1 U)
    (hU4 : ∀ σ ∈ H1, matrixSupNorm (U σ - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(4 : ℤ)))
    (B B' : I → I → Cb) (hB : isNullColMatrix B) (hB' : isNullColMatrix B')
    (hBB' : tsumMatrixMul B B' = infiniteIdentityMatrix) (hB'B : tsumMatrixMul B' B = infiniteIdentityMatrix)
    (hB3 : matrixSupNorm (B - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(3 : ℤ)))
    (hfix : ∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tsumMatrixMul (U τ) (fun i j => τ • B i j) = B)
    (γ : baseGaloisGroup p) (hγ : γ ∈ H1) :
    isNullColMatrix (gammaMatrixInFixedBasis U B B' γ) ∧
    tsumMatrixMul B (gammaMatrixInFixedBasis U B B' γ) = tsumMatrixMul (U γ) (tiltEntrywiseSmul p γ B) ∧
    matrixSupNorm (gammaMatrixInFixedBasis U B B' γ - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(3 : ℤ)) ∧
    ∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tiltEntrywiseSmul p τ (gammaMatrixInFixedBasis U B B' γ) = gammaMatrixInFixedBasis U B B' γ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let _ : MulSemiringAction (baseGaloisGroup p) (nullColMatrix Cb I) := nullColMatrixAction (baseGaloisGroup p) TD.isom
  have hsm : ∀ (σ : baseGaloisGroup p) (a : nullColMatrix Cb I), (σ • a).1 = tiltEntrywiseSmul p σ a.1 :=
    fun _ _ => rfl
  have hsn : ∀ (σ : baseGaloisGroup p) (a : nullColMatrix Cb I), ‖σ • a‖ = ‖a‖ := fun σ a =>
    nullColMatrixMap_norm (MulSemiringAction.toRingHom _ Cb σ) (TD.isom σ) a
  obtain ⟨hUa, hUb, -⟩ := hU
  have hUm : ∀ σ ∈ H1, isNullColMatrix (U σ) := fun σ h => (hUa σ h).1
  let uM : baseGaloisGroup p → nullColMatrix Cb I := fun σ =>
    ⟨if σ ∈ H1 then U σ else infiniteIdentityMatrix, by
      split_ifs with h
      · exact hUm σ h
      · exact isMat_one⟩
  have huM : ∀ σ ∈ H1, (uM σ).1 = U σ := fun σ h => if_pos h
  have hcoc : ∀ σ ∈ H1, ∀ τ ∈ H1, uM (σ * τ) = uM σ * σ • uM τ := fun σ hσ τ hτ => by
    apply Subtype.ext
    rw [huM _ (H1.mul_mem hσ hτ), nullColMatrix_val_mul, huM _ hσ, hsm, huM _ hτ]
    exact hUb σ hσ τ hτ
  let b : nullColMatrix Cb I := ⟨B, hB⟩
  let b' : nullColMatrix Cb I := ⟨B', hB'⟩
  have hbb' : b * b' = 1 := Subtype.ext hBB'
  have hb'b : b' * b = 1 := Subtype.ext hB'B
  have hb3 : ‖b - 1‖ ≤ (p : ℝ) ^ (-(3 : ℤ)) := hB3
  have hlt3 : (p : ℝ) ^ (-(3 : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp1 (by norm_num)
  have h43 : (p : ℝ) ^ (-(4 : ℤ)) ≤ (p : ℝ) ^ (-(3 : ℤ)) :=
    zpow_le_zpow_right₀ hp1.le (by norm_num)
  have hfixM : ∀ τ ∈ H1 ⊓ cyclotomicCharKer p, uM τ * τ • b = b := fun τ hτ => by
    apply Subtype.ext
    rw [nullColMatrix_val_mul, huM _ hτ.1]
    exact hfix τ hτ
  let v : nullColMatrix Cb I := b' * (uM γ * γ • b)
  have hv : v.1 = gammaMatrixInFixedBasis U B B' γ := by
    show tsumMatrixMul B' (tsumMatrixMul (uM γ).1 (tiltEntrywiseSmul p γ B)) = _
    rw [huM _ hγ]; rfl
  refine ⟨hv ▸ v.2, ?_, ?_, ?_⟩
  · rw [← hv]
    show (b * v).1 = _
    have : b * v = uM γ * γ • b := by
      show b * (b' * (uM γ * γ • b)) = _
      rw [← mul_assoc, hbb', one_mul]
    rw [this, nullColMatrix_val_mul, huM _ hγ]; rfl
  · rw [← hv]
    show ‖v - 1‖ ≤ _
    have hb'1 : ‖b'‖ ≤ 1 := nullColMatrix_norm_inv_le_one b b' hb'b (hb3.trans_lt hlt3)
    have hb1 : ‖b‖ ≤ 1 := nullColMatrix_norm_le_one b (hb3.trans hlt3.le)
    have e1 : v - 1 = b' * ((uM γ - 1) * γ • b + (γ • (b - 1) - (b - 1))) := by
      show b' * (uM γ * γ • b) - 1 = _
      rw [smul_sub, smul_one]
      have : b' * ((uM γ - 1) * γ • b + (γ • b - 1 - (b - 1))) = b' * (uM γ * γ • b) - b' * b := by
        noncomm_ring
      rw [this, hb'b]
    rw [e1]
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hb'1).trans ?_
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_mul_le _ _).trans ?_
      rw [hsn]
      have hu4 : ‖uM γ - 1‖ ≤ (p : ℝ) ^ (-(4 : ℤ)) := by
        show matrixSupNorm ((uM γ).1 - infiniteIdentityMatrix) ≤ _
        rw [huM _ hγ]; exact hU4 γ hγ
      calc ‖uM γ - 1‖ * ‖b‖ ≤ (p : ℝ) ^ (-(4 : ℤ)) * 1 :=
            mul_le_mul hu4 hb1 (norm_nonneg _) (by positivity)
        _ ≤ _ := by rw [mul_one]; exact h43
    · rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [hsn]; exact hb3
      · rw [norm_neg]; exact hb3
  · intro τ hτ
    rw [← hv, ← hsm]
    congr 1
    set τ' := γ⁻¹ * τ * γ with hτ'
    have hτ'm : τ' ∈ H1 ⊓ cyclotomicCharKer p := conj_mem_inf_cyclotomicCharKer H1 γ τ hγ hτ
    have hτγ : τ * γ = γ * τ' := by rw [hτ']; group
    have hb'τ : τ • b' = b' * uM τ := by
      have h1 : τ • b * τ • b' = 1 := by rw [← smul_mul', hbb', smul_one]
      calc τ • b' = (b' * uM τ * τ • b) * τ • b' := by
              rw [mul_assoc b', hfixM τ hτ, hb'b, one_mul]
        _ = b' * uM τ := by rw [mul_assoc, h1, mul_one]
    show τ • (b' * (uM γ * γ • b)) = b' * (uM γ * γ • b)
    rw [smul_mul', smul_mul', smul_smul, hb'τ, hτγ]
    calc b' * uM τ * (τ • uM γ * (γ * τ') • b)
        = b' * (uM τ * τ • uM γ) * (γ * τ') • b := by noncomm_ring
      _ = b' * uM (τ * γ) * (γ * τ') • b := by rw [hcoc τ hτ.1 γ hγ]
      _ = b' * (uM γ * γ • uM τ') * (γ • τ' • b) := by
          rw [hτγ, hcoc γ hγ τ' hτ'm.1, mul_smul]
      _ = b' * (uM γ * γ • (uM τ' * τ' • b)) := by rw [smul_mul']; noncomm_ring
      _ = b' * (uM γ * γ • b) := by rw [hfixM τ' hτ'm]

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
