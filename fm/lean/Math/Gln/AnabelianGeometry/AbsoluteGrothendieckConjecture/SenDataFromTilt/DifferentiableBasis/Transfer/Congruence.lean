import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.TwistedCocycle

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem isNullColMatrix_galois_smul_tilt (TD : CyclotomicTiltData p Cb) {I : Type} {B : I → I → Cb}
    (hB : isNullColMatrix B) (σ : baseGaloisGroup p) : isNullColMatrix (fun i j => σ • B i j) := by
  obtain ⟨C, hC⟩ := hB.1
  refine ⟨⟨C, fun i j => by rw [TD.isom]; exact hC i j⟩, fun j => ?_⟩
  have h := hB.2 j
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  simpa [TD.isom] using h

theorem isNullColMatrix_sharpRoot (TD : CyclotomicTiltData p Cb) (N : ℕ) {I : Type} {B : I → I → Cb}
    (hB : isNullColMatrix B) (hB1 : ∀ i j, ‖B i j‖ ≤ 1) :
    isNullColMatrix (fun i j => sharpRoot p TD N (B i j)) :=
  isMat_mk 1 (fun i j => sharpRoot_norm_le_one TD N (hB1 i j))
    (fun j => sharpRoot_tendsto TD N (hB.2 j))

theorem norm_tsumMatrixMul_smul_sharpRoot_sub_le (TD : CyclotomicTiltData p Cb) (N : ℕ) {I : Type} {Ub B : I → I → Cb}
    {Un : I → I → ℂ_[p]} (σ : baseGaloisGroup p)
    (hUb : isNullColMatrix Ub) (hUb1 : ∀ i j, ‖Ub i j‖ ≤ 1) (hUn : isNullColMatrix Un)
    (hB : isNullColMatrix B) (hB1 : ∀ i j, ‖B i j‖ ≤ 1)
    (hcong : ∀ i j, ‖Un i j - sharpRoot p TD N (Ub i j)‖ ≤ (p : ℝ)⁻¹)
    (hclose : ∀ i j, ‖tsumMatrixMul Ub (fun i j => σ • B i j) i j - B i j‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ N))) :
    ∀ i j, ‖tsumMatrixMul Un (fun i j => σ • sharpRoot p TD N (B i j)) i j - sharpRoot p TD N (B i j)‖ ≤
      (p : ℝ)⁻¹ := by
  intro i j
  have hp0 := cast_prime_pos_real p
  set Bs : I → I → Cb := fun i j => σ • B i j with hBs
  have hBsM : isNullColMatrix Bs := isNullColMatrix_galois_smul_tilt TD hB σ
  have hBs1 : ∀ i j, ‖Bs i j‖ ≤ 1 := fun i j => by rw [hBs]; simp only; rw [TD.isom]; exact hB1 i j
  have e0 : (fun i j => σ • sharpRoot p TD N (B i j)) = fun i j => sharpRoot p TD N (Bs i j) := by
    funext i j; rw [hBs]; simp only; rw [sharpRoot_smul]
  rw [e0]
  have hprBs := isNullColMatrix_sharpRoot TD N hBsM hBs1
  have hprUb := isNullColMatrix_sharpRoot TD N hUb hUb1
  have h1 : ‖tsumMatrixMul Un (fun i j => sharpRoot p TD N (Bs i j)) i j -
      tsumMatrixMul (fun i j => sharpRoot p TD N (Ub i j)) (fun i j => sharpRoot p TD N (Bs i j)) i j‖ ≤
      (p : ℝ)⁻¹ := by
    unfold tsumMatrixMul
    rw [← Summable.tsum_sub (summable_entry_mul_of_isNullColMatrix hUn hprBs i j) (summable_entry_mul_of_isNullColMatrix hprUb hprBs i j)]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) (fun k => ?_)
    rw [← sub_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (sharpRoot_norm_le_one TD N (hBs1 k j)) |>.trans
      (hcong i k)
  have h2 := sharpRoot_mul_matrix_congr_mod_p TD N Ub Bs hUb hBsM hUb1 hBs1 i j
  have h3 : ‖sharpRoot p TD N (tsumMatrixMul Ub Bs i j) - sharpRoot p TD N (B i j)‖ ≤ (p : ℝ)⁻¹ :=
    sharpRoot_close TD N (hB1 i j) (hclose i j)
  have e : tsumMatrixMul Un (fun i j => sharpRoot p TD N (Bs i j)) i j - sharpRoot p TD N (B i j) =
      (tsumMatrixMul Un (fun i j => sharpRoot p TD N (Bs i j)) i j -
        tsumMatrixMul (fun i j => sharpRoot p TD N (Ub i j)) (fun i j => sharpRoot p TD N (Bs i j)) i j) +
      (-(sharpRoot p TD N (tsumMatrixMul Ub Bs i j) -
        tsumMatrixMul (fun i j => sharpRoot p TD N (Ub i j)) (fun i j => sharpRoot p TD N (Bs i j)) i j) +
       (sharpRoot p TD N (tsumMatrixMul Ub Bs i j) - sharpRoot p TD N (B i j))) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h3)
  rw [norm_neg]; exact h2

theorem norm_entry_sub_le_of_inv_mul_sub_one_le {I : Type} [Nonempty I] {B B' X : I → I → Cb} (hB : isNullColMatrix B)
    (hB' : isNullColMatrix B') (hX : isNullColMatrix X) (hBB' : tsumMatrixMul B B' = infiniteIdentityMatrix)
    (hB1 : ∀ i j, ‖B i j‖ ≤ 1) {ε : ℝ} (h : matrixSupNorm (tsumMatrixMul B' X - infiniteIdentityMatrix) ≤ ε) :
    ∀ i j, ‖X i j - B i j‖ ≤ ε := by
  intro i j
  let b : nullColMatrix Cb I := ⟨B, hB⟩
  let b' : nullColMatrix Cb I := ⟨B', hB'⟩
  let x : nullColMatrix Cb I := ⟨X, hX⟩
  have hbb : b * b' = 1 := Subtype.ext hBB'
  have hb1 : ‖b‖ ≤ 1 := nullColMatrix_norm_le_of_forall_le b 1 zero_le_one hB1
  have hx : x - b = b * (b' * x - 1) := by rw [mul_sub, ← mul_assoc, hbb, one_mul, mul_one]
  have hn : ‖b' * x - 1‖ ≤ ε := by rw [nullColMatrix_norm_eq]; exact h
  have hxb : ‖x - b‖ ≤ ε := by
    rw [hx]
    calc ‖b * (b' * x - 1)‖ ≤ ‖b‖ * ‖b' * x - 1‖ := norm_mul_le _ _
      _ ≤ 1 * ε := mul_le_mul hb1 hn (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  exact (nullColMatrix_norm_entry_le (x - b) i j).trans hxb

end Tilt

theorem twistedCocycleElem_le {I : Type} [Nonempty I] {H : Subgroup (baseGaloisGroup p)}
    {Un : baseGaloisGroup p → I → I → ℂ_[p]} (hU : isIntegralContinuousCocycle p H Un) {bt bpp : nullColMatrix ℂ_[p] I}
    (hb : bpp * bt = 1) (hbpp : ‖bpp‖ ≤ 1) {σ : baseGaloisGroup p} (hσ : σ ∈ H) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, ‖tsumMatrixMul (Un σ) (fun i j => σ • bt.1 i j) i j - bt.1 i j‖ ≤ c) :
    ‖twistedCocycleElem H Un hU bt bpp σ - 1‖ ≤ c := by
  have e : twistedCocycleElem H Un hU bt bpp σ - 1 = bpp * (cocycleRingElem H Un hU σ * entrywiseGaloisRingHom σ bt - bt) := by
    unfold twistedCocycleElem; rw [mul_sub, hb]
  rw [e]
  have hn : ‖cocycleRingElem H Un hU σ * entrywiseGaloisRingHom σ bt - bt‖ ≤ c := by
    refine nullColMatrix_norm_le_of_forall_le _ c hc (fun i j => ?_)
    rw [nullColMatrix_val_sub, nullColMatrix_val_mul, cocycleRingElem_val hU hσ, entrywiseGaloisRingHom_val]
    exact h i j
  calc ‖bpp * (cocycleRingElem H Un hU σ * entrywiseGaloisRingHom σ bt - bt)‖ ≤ ‖bpp‖ * ‖_‖ := norm_mul_le _ _
    _ ≤ 1 * c := mul_le_mul hbpp hn (norm_nonneg _) zero_le_one
    _ = c := one_mul c

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
