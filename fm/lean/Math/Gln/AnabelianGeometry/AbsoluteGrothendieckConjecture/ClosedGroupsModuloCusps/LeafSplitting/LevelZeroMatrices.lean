import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.EquivariantTranslation

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.S
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Z : LeafData₂ p m} {lam ζ : Fin Z.M.h → ℂ_[p]} (hd : IsFixedTorsionPoint Z lam ζ)

def leafMatrixData : vectorRelationData (PS m Z.G.CC) Z.M.R Z.M.f := (iwasawaAlgebraRelationData Z.M Z.r0).map (iwasawaToTranslatedLeaf hd)
def leafBoundaryCofactor : PS m Z.G.CC := iwasawaToTranslatedLeaf hd (∑ k ∈ Finset.range (p ^ Z.j), th p (Z.M.δ Z.r0) ^ k)
def leafBoundaryQuotient : PS m Z.G.CC := MvPowerSeries.X 0 * leafBoundaryCofactor hd
def leafConnectionMatrix (_ : IsFixedTorsionPoint Z lam ζ) : Matrix (Fin Z.M.R) (Fin Z.M.R) (PS m Z.G.CC) :=
  (Z.M.T.map fun g => onL Z.G.io Z.β (shift p ζ g)) + diagonal fun _ => lambdaOnLeaf Z lam
def leafActionMatrix₂ (σ : Z.Y.Γ) : Matrix (Fin Z.M.R) (Fin Z.M.R) (PS m Z.G.CC) := (Z.M.U (Z.Y.res σ)).map (iwasawaToTranslatedLeaf hd)
def leafActionMatrixInv (σ : Z.Y.Γ) : Matrix (Fin Z.M.R) (Fin Z.M.R) (PS m Z.G.CC) :=
  ((Z.M.U (Z.Y.res σ)⁻¹).map (iwasawaToTranslatedLeaf hd)).map (m0_τ Z σ)

theorem leafActionMatrixInv_mul (σ : Z.Y.Γ) : leafActionMatrixInv hd σ * leafActionMatrix₂ hd σ = 1 := by
  have h := Z.M.mod.2.1 _ (m0_res_mem Z σ) _ (inv_mem (m0_res_mem Z σ))
  rw [mul_inv_cancel, Z.M.mod.1] at h
  have h2 := congrArg (fun N : Matrix _ _ _ => N.map (iwasawaToTranslatedLeaf hd)) h
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h2
  rw [mul_eq_one_comm, h2, leafActionMatrix₂, leafActionMatrixInv]
  congr 1
  ext1 i j
  exact (iwasawaToTranslatedLeaf_act_eq_tau hd σ _).symm

theorem leafActionMatrix_transpose_mulVec_boundary (σ : Z.Y.Γ) : (leafActionMatrix₂ hd σ)ᵀ *ᵥ (leafMatrixData hd).d = fun r => m0_τ Z σ ((leafMatrixData hd).d r) := by
  funext r
  have h := congrArg (iwasawaToTranslatedLeaf hd) (Z.M.d_act _ (m0_res_mem Z σ) (Pi.single r 1))
  have e : (fun l => openActionSubst p Z.M.act (Z.Y.res σ) ((Pi.single r 1 : Fin Z.M.R → padicIntMvPowerSeries p Z.M.h) l)) =
      Pi.single r 1 := by
    funext l
    by_cases hl : l = r <;> simp [hl, OpenGroupFoxCalculus.openActionSubst_map_one, OpenGroupFoxCalculus.openActionSubst_map_zero]
  rw [iwasawaToTranslatedLeaf_act_eq_tau, auxiliaryActionDatum, e] at h
  simpa [dZ, Pi.single_apply, mulVec, dotProduct, leafActionMatrix₂, leafMatrixData, vectorRelationData.map, iwasawaAlgebraRelationData] using h

theorem exists_leafActionMatrix_cusp_eq_mul (σ : Z.Y.Γ) (k : Fin Z.M.f) :
    ∃ c, ∀ r, ∑ l, leafActionMatrix₂ hd σ r l * m0_τ Z σ ((leafMatrixData hd).ρ k l) = c * (leafMatrixData hd).ρ k r := by
  obtain ⟨c, hc⟩ := Z.M.ρ_act _ (m0_res_mem Z σ) k
  refine ⟨iwasawaToTranslatedLeaf hd c, fun r => ?_⟩
  have h := congrArg (iwasawaToTranslatedLeaf hd) (congrFun hc r)
  simpa [auxiliaryActionDatum, mulVec, dotProduct, leafActionMatrix₂, leafMatrixData, vectorRelationData.map, iwasawaAlgebraRelationData, iwasawaToTranslatedLeaf_act_eq_tau] using h

theorem leafBoundaryCofactor_mul_D : leafBoundaryCofactor hd * (leafMatrixData hd).D = br Z.β ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1 := by
  have e2 : (leafMatrixData hd).D = iwasawaToTranslatedLeaf hd (th p (Z.M.δ Z.r0) - 1) := rfl
  rw [e2, leafBoundaryCofactor, ← map_mul, geom_sum_mul, map_sub, map_one, map_pow, iwasawaToTranslatedLeaf_th_pow]

theorem eq_leafBoundaryQuotient_mul_D : Z.q = leafBoundaryQuotient hd * (leafMatrixData hd).D := by rw [leafBoundaryQuotient, mul_assoc, leafBoundaryCofactor_mul_D, LeafData₂.q]

theorem leafMatrixData_D_ne_zero : (leafMatrixData hd).D ≠ 0 := fun h0 => m0_q_ne Z 0 (by rw [specialize_zero, eq_leafBoundaryQuotient_mul_D hd, h0, mul_zero])

theorem leafBoundaryCofactor_mem : leafBoundaryCofactor hd ∈ m0_S Z := iwasawaToTranslatedLeaf_mem_S hd _
theorem leafBoundaryQuotient_mem : leafBoundaryQuotient hd ∈ m0_S Z := mul_mem (X_mem_genericCharacterSums (m0_add Z) (Set.mem_univ _) 0) (leafBoundaryCofactor_mem hd)
theorem leafMatrixData_D_mem : (leafMatrixData hd).D ∈ m0_S Z := iwasawaToTranslatedLeaf_mem_S hd _
theorem leafMatrixData_P_mem (i j : Fin Z.M.R) : (leafMatrixData hd).P i j ∈ m0_S Z := by
  rw [leafMatrixData, vectorRelationData.map_P]; exact iwasawaToTranslatedLeaf_mem_S hd _
theorem leafConnectionMatrix_mem (i j : Fin Z.M.R) : leafConnectionMatrix hd i j ∈ m0_S Z := by
  refine add_mem (onL_shift_mem_S hd fun r hr => Z.M.T_hol r hr i j) ?_
  rw [diagonal_apply]
  split_ifs
  exacts [lambdaOnLeaf_mem_S Z lam, zero_mem _]

theorem map_leafBoundaryQuotient_sq_smul_e (σ : Z.Y.Γ) : (leafBoundaryQuotient hd ^ 2 • (leafMatrixData hd).e).map (Z.Y.act Z.B.wt σ) =
    m0_τ Z σ (leafBoundaryQuotient hd) ^ 2 • (leafMatrixData hd).e.map (m0_τ Z σ) := by
  ext1 i j
  simp [← m0_τ_apply]

def levelZeroLeafModule : Z.M0 where
  N := 2
  e := leafBoundaryQuotient hd ^ 2 • (leafMatrixData hd).e
  A := (-(Z.q * leafBoundaryCofactor hd)) • ((leafMatrixData hd).P * (leafConnectionMatrix hd)ᵀ)
  e_mem := fun i j => (m0_S Z).mul_mem (pow_mem (leafBoundaryQuotient_mem hd) 2) (by rw [leafMatrixData, vectorRelationData.map_e]; exact iwasawaToTranslatedLeaf_mem_S hd _)
  A_mem := fun i j => (m0_S Z).mul_mem (neg_mem (mul_mem (m0_q_mem Z) (leafBoundaryCofactor_mem hd)))
    (by rw [mul_apply]; exact sum_mem fun l _ => mul_mem (leafMatrixData_P_mem hd i l) (leafConnectionMatrix_mem hd j l))
  e_idem := by
    rw [Matrix.smul_mul, Matrix.mul_smul, vectorRelationData.e_e, eq_leafBoundaryQuotient_mul_D hd, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  e_tr := by rw [trace_smul, (leafMatrixData hd).e_tr Z.M.rk, eq_leafBoundaryQuotient_mul_D hd, smul_eq_mul]; ring
  J := fun σ => (Z.q * leafBoundaryQuotient hd) • ((leafMatrixData hd).P * (leafActionMatrixInv hd σ)ᵀ)
  J' := fun σ => m0_τ Z σ (Z.q * leafBoundaryQuotient hd) • ((leafMatrixData hd).P.map (m0_τ Z σ) * (leafActionMatrix₂ hd σ)ᵀ)
  J_mem := fun σ i j => ⟨(m0_S Z).mul_mem (mul_mem (m0_q_mem Z) (leafBoundaryQuotient_mem hd))
      (by rw [mul_apply]; exact sum_mem fun l _ => mul_mem (leafMatrixData_P_mem hd i l) (m0_τ_mem Z σ (iwasawaToTranslatedLeaf_mem_S hd _))),
    (m0_S Z).mul_mem (m0_τ_mem Z σ (mul_mem (m0_q_mem Z) (leafBoundaryQuotient_mem hd)))
      (by rw [mul_apply]; exact sum_mem fun l _ => mul_mem (m0_τ_mem Z σ (leafMatrixData_P_mem hd i l)) (iwasawaToTranslatedLeaf_mem_S hd _))⟩
  J_e := fun σ => by
    have h := (leafMatrixData hd).e_fix ((leafMatrixData hd).ρ_V (m0_τ Z σ) (leafActionMatrixInv_mul hd σ) (m0_τ_ne Z σ (leafMatrixData_D_ne_zero hd)) (exists_leafActionMatrix_cusp_eq_mul hd σ)
      (Y := (leafMatrixData hd).e.map (m0_τ Z σ)) (by rw [← vectorRelationData.map_e]; exact ((leafMatrixData hd).map (m0_τ Z σ)).ρ_e))
    simp only [map_leafBoundaryQuotient_sq_smul_e, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h, smul_smul]
    congr 1; rw [eq_leafBoundaryQuotient_mul_D hd]; ring
  J_inv := fun σ => ⟨2, by
    have h := (leafMatrixData hd).J_inv (m0_τ Z σ) (leafActionMatrixInv_mul hd σ) (leafActionMatrix_transpose_mulVec_boundary hd σ)
    simp only [map_leafBoundaryQuotient_sq_smul_e, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]
    congr 1; rw [← m0_τ_apply, eq_leafBoundaryQuotient_mul_D hd]; simp only [map_mul]; ring⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.S
