import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.ComponentAction
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.AnalyticData
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MajorantNorms
section
open NumberField Matrix Complex
open MiddleDegreeVanishing
noncomputable section
namespace UniformisedCompactification.UniformizationStabilizerGroups
def tMat (A' : Matrix RankFourIndex RankFourIndex ℂ) (z : Matrix RankFourIndex (Fin 2) ℂ) : Matrix RankFourIndex RankFourIndex ℂ := fromBlocks (cMat A' z)ᵀ 0 0 1
theorem det_tMat (A' : Matrix RankFourIndex RankFourIndex ℂ) (z : Matrix RankFourIndex (Fin 2) ℂ) (t : ℂ) :
    (t • tMat A' z).det = t ^ 4 * (cMat A' z).det := by
  rw [det_smul, tMat, det_fromBlocks_zero₂₁, det_transpose, det_one, mul_one]
  simp [RankFourIndex]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem uni_place {A : GL (UnitaryLift.EvenUnitaryIndex 2) F} (ha : UniformisedCompactification.IsUni A) (w : InfinitePlace F) :
    (A.val.map w.embedding)ᵀ * Sfm ℂ * (A.val.map w.embedding).map (starRingEnd ℂ) = Sfm ℂ := by
  have h1 := congrArg (fun M => M.map w.embedding) ha
  simp only [Matrix.map_mul] at h1
  have hS : (Sfm F).map w.embedding = Sfm ℂ := MiddleDegreeVanishing.UniformisationExists₃.hyperbolicForm_map_ringHom _
  have hc : ((A.val.map (cmConj F))ᵀ).map w.embedding = ((A.val.map w.embedding).map (starRingEnd ℂ))ᵀ := by
    ext a b; exact UniformisedCompactification.MajorantStandardSequence.conj_place w _
  rw [hS, hc] at h1
  have h2 := congrArg (fun M => M.map (starRingEnd ℂ)) h1
  simp only [Matrix.map_mul, map_star_S] at h2
  have hm : (((A.val.map w.embedding).map (starRingEnd ℂ))ᵀ).map (starRingEnd ℂ) = (A.val.map w.embedding)ᵀ := by
    ext a b; simp
  rwa [hm] at h2
theorem q_act {A' : Matrix RankFourIndex RankFourIndex ℂ} (hS : A'ᵀ * Sfm ℂ * A'.map (starRingEnd ℂ) = Sfm ℂ)
    (z : Matrix RankFourIndex (Fin 2) ℂ) : qMat (A' * z) * A'.map (starRingEnd ℂ) = qMat z := by
  rw [qMat, qMat, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A'ᵀ, hS]
theorem left_act {A' : Matrix RankFourIndex RankFourIndex ℂ} {z : Matrix RankFourIndex (Fin 2) ℂ} (hz : IsUnit z.toRows₂.det)
    (hz' : IsUnit (A' * z).toRows₂.det) (t : ℂ) (v : RankFourIndex → ℂ) :
    pMat (A' * z) *ᵥ (t • (A' *ᵥ v)) = t • (cMat A' z *ᵥ (pMat z *ᵥ v)) := by
  rw [mulVec_smul, mulVec_mulVec, pMat_act hz hz', mulVec_mulVec]
theorem right_act {A' : Matrix RankFourIndex RankFourIndex ℂ} (hS : A'ᵀ * Sfm ℂ * A'.map (starRingEnd ℂ) = Sfm ℂ)
    (z : Matrix RankFourIndex (Fin 2) ℂ) (t : ℝ) (v : RankFourIndex → ℂ) :
    qMat (A' * z) *ᵥ star ((t : ℂ) • (A' *ᵥ v)) = (t : ℂ) • (qMat z *ᵥ star v) := by
  rw [star_smul, star_mv, mulVec_smul, mulVec_mulVec, q_act hS]
  simp
end UniformisedCompactification.UniformizationStabilizerGroups
end
end
section
open NumberField Matrix Complex
open MiddleDegreeVanishing
noncomputable section
namespace UniformisedCompactification.UniformizationStabilizerGroups
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem coFr_act {Z : UniformisedCompactification.Frame₃ F} {A : GL (UnitaryLift.EvenUnitaryIndex 2) F} (hZ : UniformisedCompactification.IsNeg Z) (ha : UniformisedCompactification.IsUni A) (t : ℝ)
    (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) (w : InfinitePlace F) (b : UnitaryLift.EvenUnitaryIndex 2) :
    coFr (UniformisedCompactification.actF A.val Z) (actV A (t : ℂ) v) (w, b) =
      ∑ a, coFr Z v (w, a) * ((t : ℂ) • tMat (A.val.map w.embedding) (Z w)) a b := by
  have hz := UniformisedCompactification.SchwarzPickHalfPlane.det_unit _ (hZ w)
  have hz' : IsUnit ((A.val.map w.embedding) * Z w).toRows₂.det := UniformisedCompactification.SchwarzPickHalfPlane.det_unit _ (UniformisedCompactification.HolomorphicFrames.neg_act ha hZ w)
  rw [Fintype.sum_sum_type]
  rcases b with s | s
  · rw [coFr_left]
    show (pMat ((A.val.map w.embedding) * Z w) *ᵥ (((t : ℂ)) • ((A.val.map w.embedding) *ᵥ v w))) s = _
    rw [left_act hz hz']
    simp only [coFr_left, tMat, Matrix.smul_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₁, transpose_apply,
      Matrix.zero_apply, smul_zero, mul_zero, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul]
    generalize pMat (Z w) *ᵥ v w = pv
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · rw [coFr_right]
    show (qMat ((A.val.map w.embedding) * Z w) *ᵥ star (((t : ℂ)) • ((A.val.map w.embedding) *ᵥ v w))) s = _
    rw [right_act (uni_place ha w)]
    simp only [coFr_right, tMat, Matrix.smul_apply, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.zero_apply,
      smul_zero, mul_zero, Finset.sum_const_zero, zero_add, Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
    generalize qMat (Z w) *ᵥ star (v w) = qv
    simp [mul_comm]
theorem coFrAct : CoFrAct := by
  intro F _ _ _ n ε Z A t v hZ ha
  classical
  set e' : Fin n ≃ UnitaryLift.EvenUnitaryIndex 2 × InfinitePlace F := ε.trans (Equiv.prodComm _ _) with he'
  set TT : InfinitePlace F → Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ :=
    fun w => (t : ℂ) • tMat (A.val.map w.embedding) (Z w) with hTT
  have hM : (Matrix.of fun r r' => coFr (UniformisedCompactification.actF A.val Z) (actV A (t : ℂ) (v r)) (ε r')) =
      (Matrix.of fun r r' => coFr Z (v r) (ε r')) * (blockDiagonal TT).submatrix e' e' := by
    ext r r'
    rw [Matrix.mul_apply]
    obtain ⟨w0, b0, hε⟩ : ∃ w0 b0, ε r' = (w0, b0) := ⟨_, _, rfl⟩
    have e1 : e' r' = (b0, w0) := by simp [he', hε]
    simp only [of_apply, submatrix_apply]
    rw [hε, coFr_act hZ ha, e1, show (∑ k, coFr Z (v r) (ε k) * blockDiagonal TT (e' k) (b0, w0)) =
      ∑ p : UnitaryLift.EvenUnitaryIndex 2 × InfinitePlace F, coFr Z (v r) (p.2, p.1) * blockDiagonal TT p (b0, w0) from
      Equiv.sum_comp e' (fun p => coFr Z (v r) (p.2, p.1) * blockDiagonal TT p (b0, w0)), Fintype.sum_prod_type]
    simp only [blockDiagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hdetB : ((blockDiagonal TT).submatrix e' e').det =
      ∏ w, (t : ℂ) ^ 4 * (cMat (A.val.map w.embedding) (Z w)).det := by
    rw [det_submatrix_equiv_self, det_blockDiagonal]
    exact Finset.prod_congr rfl fun w _ => det_tMat _ _ _
  have hn : n = 4 * Fintype.card (InfinitePlace F) := by
    have := Fintype.card_congr ε
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_sum] at this
    omega
  have hpl : ∀ w, ((UniformisedCompactification.actF A.val Z w).toRows₂).det * (cMat (A.val.map w.embedding) (Z w)).det =
      (A.val.map w.embedding).det * (Z w).toRows₂.det := fun w =>
    det_cMat (UniformisedCompactification.SchwarzPickHalfPlane.det_unit _ (UniformisedCompactification.HolomorphicFrames.neg_act ha hZ w))
  have hprod := Finset.prod_congr (rfl : (Finset.univ : Finset (InfinitePlace F)) = _) (fun w _ => hpl w)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  have hpw : (t : ℂ) ^ n = ((t : ℂ) ^ 4) ^ Fintype.card (InfinitePlace F) := by rw [← pow_mul, ← hn]
  unfold periodDeterminantProduct
  rw [hM, det_mul, hdetB, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hpw]
  linear_combination ((Matrix.of fun r r' => coFr Z (v r) (ε r')).det * ((t : ℂ) ^ 4) ^ Fintype.card (InfinitePlace F)) * hprod
end UniformisedCompactification.UniformizationStabilizerGroups
end
end
