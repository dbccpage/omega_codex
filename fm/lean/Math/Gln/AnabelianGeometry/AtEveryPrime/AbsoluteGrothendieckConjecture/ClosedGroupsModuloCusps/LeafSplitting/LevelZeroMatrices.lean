import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.LevelZeroMatrices
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.EquivariantTranslation

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.S
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Z : LeafData₂AtEveryPrime p m} {lam ζ : Fin Z.M.h → ℂ_[p]} (hd : IsFixedTorsionPointAtEveryPrime Z lam ζ)

def leafMatrixDataAtEveryPrime : vectorRelationData (PS m Z.G.CC) Z.M.R Z.M.f := (iwasawaAlgebraRelationDataAtEveryPrime Z.M Z.r0).map (iwasawaToTranslatedLeafAtEveryPrime hd)

def leafBoundaryCofactorAtEveryPrime : PS m Z.G.CC := iwasawaToTranslatedLeafAtEveryPrime hd (∑ k ∈ Finset.range (p ^ Z.j), th p (Z.M.δ Z.r0) ^ k)

def leafBoundaryQuotientAtEveryPrime : PS m Z.G.CC := MvPowerSeries.X 0 * leafBoundaryCofactorAtEveryPrime hd

def leafConnectionMatrixAtEveryPrime (_ : IsFixedTorsionPointAtEveryPrime Z lam ζ) : Matrix (Fin Z.M.R) (Fin Z.M.R) (PS m Z.G.CC) :=
  (Z.M.T.map fun g => onL Z.G.io Z.β (shift p ζ g)) + diagonal fun _ => lambdaOnLeafAtEveryPrime Z lam

def leafActionMatrix₂AtEveryPrime (σ : Z.Y.Γ) : Matrix (Fin Z.M.R) (Fin Z.M.R) (PS m Z.G.CC) := (Z.M.U (Z.Y.res σ)).map (iwasawaToTranslatedLeafAtEveryPrime hd)

def leafActionMatrixInvAtEveryPrime (σ : Z.Y.Γ) : Matrix (Fin Z.M.R) (Fin Z.M.R) (PS m Z.G.CC) :=
  ((Z.M.U (Z.Y.res σ)⁻¹).map (iwasawaToTranslatedLeafAtEveryPrime hd)).map (m0_τ_atEveryPrime Z σ)

theorem leafActionMatrixInv_mul_atEveryPrime (σ : Z.Y.Γ) : leafActionMatrixInvAtEveryPrime hd σ * leafActionMatrix₂AtEveryPrime hd σ = 1 := by
  have h := Z.M.mod.2.1 _ (m0_res_mem_atEveryPrime Z σ) _ (inv_mem (m0_res_mem_atEveryPrime Z σ))
  rw [mul_inv_cancel, Z.M.mod.1] at h
  have h2 := congrArg (fun N : Matrix _ _ _ => N.map (iwasawaToTranslatedLeafAtEveryPrime hd)) h
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h2
  rw [mul_eq_one_comm, h2, leafActionMatrix₂AtEveryPrime, leafActionMatrixInvAtEveryPrime]
  congr 1
  ext1 i j
  exact (iwasawaToTranslatedLeaf_act_eq_tau_atEveryPrime hd σ _).symm

theorem leafActionMatrix_transpose_mulVec_boundary_atEveryPrime (σ : Z.Y.Γ) : (leafActionMatrix₂AtEveryPrime hd σ)ᵀ *ᵥ (leafMatrixDataAtEveryPrime hd).d = fun r => m0_τ_atEveryPrime Z σ ((leafMatrixDataAtEveryPrime hd).d r) := by
  funext r
  have h := congrArg (iwasawaToTranslatedLeafAtEveryPrime hd) (Z.M.d_act _ (m0_res_mem_atEveryPrime Z σ) (Pi.single r 1))
  have e : (fun l => openActionSubst p Z.M.act (Z.Y.res σ) ((Pi.single r 1 : Fin Z.M.R → padicIntMvPowerSeries p Z.M.h) l)) =
      Pi.single r 1 := by
    funext l
    by_cases hl : l = r <;> simp [hl, OpenGroupFoxCalculus.openActionSubst_map_one, OpenGroupFoxCalculus.openActionSubst_map_zero]
  rw [iwasawaToTranslatedLeaf_act_eq_tau_atEveryPrime, auxiliaryActionDatum, e] at h
  simpa [dZ, Pi.single_apply, mulVec, dotProduct, leafActionMatrix₂AtEveryPrime, leafMatrixDataAtEveryPrime, vectorRelationData.map, iwasawaAlgebraRelationDataAtEveryPrime] using h

theorem exists_leafActionMatrix_cusp_eq_mul_atEveryPrime (σ : Z.Y.Γ) (k : Fin Z.M.f) :
    ∃ c, ∀ r, ∑ l, leafActionMatrix₂AtEveryPrime hd σ r l * m0_τ_atEveryPrime Z σ ((leafMatrixDataAtEveryPrime hd).ρ k l) = c * (leafMatrixDataAtEveryPrime hd).ρ k r := by
  obtain ⟨c, hc⟩ := Z.M.ρ_act _ (m0_res_mem_atEveryPrime Z σ) k
  refine ⟨iwasawaToTranslatedLeafAtEveryPrime hd c, fun r => ?_⟩
  have h := congrArg (iwasawaToTranslatedLeafAtEveryPrime hd) (congrFun hc r)
  simpa [auxiliaryActionDatum, mulVec, dotProduct, leafActionMatrix₂AtEveryPrime, leafMatrixDataAtEveryPrime, vectorRelationData.map, iwasawaAlgebraRelationDataAtEveryPrime, iwasawaToTranslatedLeaf_act_eq_tau_atEveryPrime] using h

theorem leafBoundaryCofactor_mul_D_atEveryPrime : leafBoundaryCofactorAtEveryPrime hd * (leafMatrixDataAtEveryPrime hd).D = br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1 := by
  have e2 : (leafMatrixDataAtEveryPrime hd).D = iwasawaToTranslatedLeafAtEveryPrime hd (th p (Z.M.δ Z.r0) - 1) := rfl
  rw [e2, leafBoundaryCofactorAtEveryPrime, ← map_mul, geom_sum_mul, map_sub, map_one, map_pow, iwasawaToTranslatedLeaf_th_pow_atEveryPrime]

theorem eq_leafBoundaryQuotient_mul_D_atEveryPrime : Z.q = leafBoundaryQuotientAtEveryPrime hd * (leafMatrixDataAtEveryPrime hd).D := by rw [leafBoundaryQuotientAtEveryPrime, mul_assoc, leafBoundaryCofactor_mul_D_atEveryPrime, LeafData₂AtEveryPrime.q]

theorem leafMatrixData_D_ne_zero_atEveryPrime : (leafMatrixDataAtEveryPrime hd).D ≠ 0 := fun h0 => m0_q_ne_atEveryPrime Z 0 (by rw [specialize_zero, eq_leafBoundaryQuotient_mul_D_atEveryPrime hd, h0, mul_zero])

theorem leafBoundaryCofactor_mem_atEveryPrime : leafBoundaryCofactorAtEveryPrime hd ∈ m0_S_atEveryPrime Z := iwasawaToTranslatedLeaf_mem_S_atEveryPrime hd _

theorem leafBoundaryQuotient_mem_atEveryPrime : leafBoundaryQuotientAtEveryPrime hd ∈ m0_S_atEveryPrime Z := mul_mem (X_mem_genericCharacterSums (m0_add_atEveryPrime Z) (Set.mem_univ _) 0) (leafBoundaryCofactor_mem_atEveryPrime hd)

theorem leafMatrixData_D_mem_atEveryPrime : (leafMatrixDataAtEveryPrime hd).D ∈ m0_S_atEveryPrime Z := iwasawaToTranslatedLeaf_mem_S_atEveryPrime hd _

theorem leafMatrixData_P_mem_atEveryPrime (i j : Fin Z.M.R) : (leafMatrixDataAtEveryPrime hd).P i j ∈ m0_S_atEveryPrime Z := by
  rw [leafMatrixDataAtEveryPrime, vectorRelationData.map_P]; exact iwasawaToTranslatedLeaf_mem_S_atEveryPrime hd _

theorem leafConnectionMatrix_mem_atEveryPrime (i j : Fin Z.M.R) : leafConnectionMatrixAtEveryPrime hd i j ∈ m0_S_atEveryPrime Z := by
  refine add_mem (onL_shift_mem_S_atEveryPrime hd fun r hr => Z.M.T_hol r hr i j) ?_
  rw [diagonal_apply]
  split_ifs
  exacts [lambdaOnLeaf_mem_S_atEveryPrime Z lam, zero_mem _]

theorem map_leafBoundaryQuotient_sq_smul_e_atEveryPrime (σ : Z.Y.Γ) : (leafBoundaryQuotientAtEveryPrime hd ^ 2 • (leafMatrixDataAtEveryPrime hd).e).map (Z.Y.act Z.B.wt σ) =
    m0_τ_atEveryPrime Z σ (leafBoundaryQuotientAtEveryPrime hd) ^ 2 • (leafMatrixDataAtEveryPrime hd).e.map (m0_τ_atEveryPrime Z σ) := by
  ext1 i j
  simp [← m0_τ_apply_atEveryPrime]

def levelZeroLeafModuleAtEveryPrime : Z.M0 where
  N := 2
  e := leafBoundaryQuotientAtEveryPrime hd ^ 2 • (leafMatrixDataAtEveryPrime hd).e
  A := (-(Z.q * leafBoundaryCofactorAtEveryPrime hd)) • ((leafMatrixDataAtEveryPrime hd).P * (leafConnectionMatrixAtEveryPrime hd)ᵀ)
  e_mem := fun i j => (m0_S_atEveryPrime Z).mul_mem (pow_mem (leafBoundaryQuotient_mem_atEveryPrime hd) 2) (by rw [leafMatrixDataAtEveryPrime, vectorRelationData.map_e]; exact iwasawaToTranslatedLeaf_mem_S_atEveryPrime hd _)
  A_mem := fun i j => (m0_S_atEveryPrime Z).mul_mem (neg_mem (mul_mem (m0_q_mem_atEveryPrime Z) (leafBoundaryCofactor_mem_atEveryPrime hd)))
    (by rw [mul_apply]; exact sum_mem fun l _ => mul_mem (leafMatrixData_P_mem_atEveryPrime hd i l) (leafConnectionMatrix_mem_atEveryPrime hd j l))
  e_idem := by
    rw [Matrix.smul_mul, Matrix.mul_smul, vectorRelationData.e_e, eq_leafBoundaryQuotient_mul_D_atEveryPrime hd, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  e_tr := by rw [trace_smul, (leafMatrixDataAtEveryPrime hd).e_tr Z.M.rk, eq_leafBoundaryQuotient_mul_D_atEveryPrime hd, smul_eq_mul]; ring
  J := fun σ => (Z.q * leafBoundaryQuotientAtEveryPrime hd) • ((leafMatrixDataAtEveryPrime hd).P * (leafActionMatrixInvAtEveryPrime hd σ)ᵀ)
  J' := fun σ => m0_τ_atEveryPrime Z σ (Z.q * leafBoundaryQuotientAtEveryPrime hd) • ((leafMatrixDataAtEveryPrime hd).P.map (m0_τ_atEveryPrime Z σ) * (leafActionMatrix₂AtEveryPrime hd σ)ᵀ)
  J_mem := fun σ i j => ⟨(m0_S_atEveryPrime Z).mul_mem (mul_mem (m0_q_mem_atEveryPrime Z) (leafBoundaryQuotient_mem_atEveryPrime hd))
      (by rw [mul_apply]; exact sum_mem fun l _ => mul_mem (leafMatrixData_P_mem_atEveryPrime hd i l) (m0_τ_mem_atEveryPrime Z σ (iwasawaToTranslatedLeaf_mem_S_atEveryPrime hd _))),
    (m0_S_atEveryPrime Z).mul_mem (m0_τ_mem_atEveryPrime Z σ (mul_mem (m0_q_mem_atEveryPrime Z) (leafBoundaryQuotient_mem_atEveryPrime hd)))
      (by rw [mul_apply]; exact sum_mem fun l _ => mul_mem (m0_τ_mem_atEveryPrime Z σ (leafMatrixData_P_mem_atEveryPrime hd i l)) (iwasawaToTranslatedLeaf_mem_S_atEveryPrime hd _))⟩
  J_e := fun σ => by
    have h := (leafMatrixDataAtEveryPrime hd).e_fix ((leafMatrixDataAtEveryPrime hd).ρ_V (m0_τ_atEveryPrime Z σ) (leafActionMatrixInv_mul_atEveryPrime hd σ) (m0_τ_ne_atEveryPrime Z σ (leafMatrixData_D_ne_zero_atEveryPrime hd)) (exists_leafActionMatrix_cusp_eq_mul_atEveryPrime hd σ)
      (Y := (leafMatrixDataAtEveryPrime hd).e.map (m0_τ_atEveryPrime Z σ)) (by rw [← vectorRelationData.map_e]; exact ((leafMatrixDataAtEveryPrime hd).map (m0_τ_atEveryPrime Z σ)).ρ_e))
    simp only [map_leafBoundaryQuotient_sq_smul_e_atEveryPrime, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h, smul_smul]
    congr 1; rw [eq_leafBoundaryQuotient_mul_D_atEveryPrime hd]; ring
  J_inv := fun σ => ⟨2, by
    have h := (leafMatrixDataAtEveryPrime hd).J_inv (m0_τ_atEveryPrime Z σ) (leafActionMatrixInv_mul_atEveryPrime hd σ) (leafActionMatrix_transpose_mulVec_boundary_atEveryPrime hd σ)
    simp only [map_leafBoundaryQuotient_sq_smul_e_atEveryPrime, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]
    congr 1; rw [← m0_τ_apply_atEveryPrime, eq_leafBoundaryQuotient_mul_D_atEveryPrime hd]; simp only [map_mul]; ring⟩

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.S
