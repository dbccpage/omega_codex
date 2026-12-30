import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.FractionFieldModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.LeafComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.FractionField

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.S
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Z : LeafData₂AtEveryPrime p m} {lam ζ : Fin Z.M.h → ℂ_[p]} (hd : IsFixedTorsionPointAtEveryPrime Z lam ζ)
variable (a : Fin m → ℕ∞)

def fractionFieldLevelZeroDataAtEveryPrime : vectorRelationData (LeafSeriesFractionField m Z.G.CC) Z.M.R Z.M.f := (leafMatrixDataAtEveryPrime hd).map (m0_φ_atEveryPrime Z a)

theorem fractionFieldLevelZeroData_d_atEveryPrime : (fractionFieldLevelZeroDataAtEveryPrime hd a).d = (LcAtEveryPrime Z lam ζ a).dK := funext fun r => by
  rw [LeafModule₂.dK, leafWithCorrection_d_atEveryPrime hd, ← m0_φ_apply_atEveryPrime]; rfl

theorem fractionFieldLevelZeroData_rho_atEveryPrime (k : Fin Z.M.f) (r : Fin Z.M.R) : (fractionFieldLevelZeroDataAtEveryPrime hd a).ρ k r = ik ((LcAtEveryPrime Z lam ζ a).ρ k r) := by
  rw [leafWithCorrection_rho_atEveryPrime hd, ← m0_φ_apply_atEveryPrime]; rfl

theorem mem_W1_iff_rho_mulVec_eq_zero_atEveryPrime (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : ψ ∈ (LcAtEveryPrime Z lam ζ a).W1 ↔ (fractionFieldLevelZeroDataAtEveryPrime hd a).ρ *ᵥ ψ = 0 := by
  rw [mem_W1, funext_iff]
  refine forall_congr' fun k => ?_
  simp only [mulVec, dotProduct, fractionFieldLevelZeroData_rho_atEveryPrime hd, mul_comm, Pi.zero_apply]

theorem phi_q_eq_sK_mul_phi_G_mul_D_atEveryPrime : m0_φ_atEveryPrime Z a Z.q = sK m Z.G.CC * m0_φ_atEveryPrime Z a (leafBoundaryCofactorAtEveryPrime hd) * (fractionFieldLevelZeroDataAtEveryPrime hd a).D := by
  rw [eq_leafBoundaryQuotient_mul_D_atEveryPrime hd, leafBoundaryQuotientAtEveryPrime, map_mul, map_mul, m0_φ_apply_atEveryPrime Z a (MvPowerSeries.X 0), specialize_X_zero₂]; rfl

theorem fractionFieldLevelZeroData_D_ne_zero_atEveryPrime : (fractionFieldLevelZeroDataAtEveryPrime hd a).D ≠ 0 := fun h0 => m0_φq_ne_atEveryPrime Z a (by rw [phi_q_eq_sK_mul_phi_G_mul_D_atEveryPrime hd, h0, mul_zero])

theorem phi_G_ne_zero_atEveryPrime : m0_φ_atEveryPrime Z a (leafBoundaryCofactorAtEveryPrime hd) ≠ 0 := fun h0 => m0_φq_ne_atEveryPrime Z a (by rw [phi_q_eq_sK_mul_phi_G_mul_D_atEveryPrime hd, h0, mul_zero, zero_mul])

theorem phi_c_eq_sK_mul_phi_G_atEveryPrime : m0_φ_atEveryPrime Z a (leafBoundaryQuotientAtEveryPrime hd) = sK m Z.G.CC * m0_φ_atEveryPrime Z a (leafBoundaryCofactorAtEveryPrime hd) := by
  rw [leafBoundaryQuotientAtEveryPrime, map_mul, m0_φ_apply_atEveryPrime Z a (MvPowerSeries.X 0), specialize_X_zero₂]; rfl

theorem mK_smul_eq_div_sq_smul_map_atEveryPrime (x : PS m Z.G.CC) (N : Matrix (Fin Z.M.R) (Fin Z.M.R) (PS m Z.G.CC)) :
    (levelZeroLeafModuleAtEveryPrime hd).mK a (x • N) = (m0_φ_atEveryPrime Z a x / m0_φ_atEveryPrime Z a Z.q ^ 2) • N.map (m0_φ_atEveryPrime Z a) := by
  ext1 i j
  show ik (sp a (x * N i j)) / ik (sp a Z.q) ^ 2 = m0_φ_atEveryPrime Z a x / m0_φ_atEveryPrime Z a Z.q ^ 2 * m0_φ_atEveryPrime Z a (N i j)
  rw [← m0_φ_apply_atEveryPrime, ← m0_φ_apply_atEveryPrime, map_mul]; ring

def projAlongDAtEveryPrime (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC := (fractionFieldLevelZeroDataAtEveryPrime hd a).D⁻¹ • ((fractionFieldLevelZeroDataAtEveryPrime hd a).P *ᵥ y)

theorem projAlongD_eq_sub_smul_dK_atEveryPrime (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    projAlongDAtEveryPrime hd a y = y - ((fractionFieldLevelZeroDataAtEveryPrime hd a).D⁻¹ * y Z.r0) • (LcAtEveryPrime Z lam ζ a).dK := by
  rw [projAlongDAtEveryPrime, vectorRelationData.P_vec, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ (fractionFieldLevelZeroData_D_ne_zero_atEveryPrime hd a), one_smul, fractionFieldLevelZeroData_d_atEveryPrime hd]; rfl

theorem projAlongD_sub_self_mem_W0_atEveryPrime (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : projAlongDAtEveryPrime hd a y - y ∈ (LcAtEveryPrime Z lam ζ a).W0 := by
  rw [projAlongD_eq_sub_smul_dK_atEveryPrime, sub_sub_cancel_left]
  exact neg_mem (Submodule.smul_mem _ _ (dK_mem_W0 _))

theorem projAlongD_eq_of_sub_mem_W0_atEveryPrime {y z : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (h : y - z ∈ (LcAtEveryPrime Z lam ζ a).W0) : projAlongDAtEveryPrime hd a y = projAlongDAtEveryPrime hd a z := by
  obtain ⟨c, hc⟩ := (mem_leafCoboundaries_iff _ _).mp h
  rw [eq_add_of_sub_eq hc.symm, projAlongDAtEveryPrime, projAlongDAtEveryPrime, mulVec_add, mulVec_smul, ← fractionFieldLevelZeroData_d_atEveryPrime hd, vectorRelationData.P_d, smul_zero, zero_add]

theorem projAlongD_smul_atEveryPrime (c : LeafSeriesFractionField m Z.G.CC) (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : projAlongDAtEveryPrime hd a (c • y) = c • projAlongDAtEveryPrime hd a y := by
  rw [projAlongDAtEveryPrime, projAlongDAtEveryPrime, mulVec_smul, smul_comm]

theorem projAlongD_apply_r0_atEveryPrime (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : projAlongDAtEveryPrime hd a y Z.r0 = 0 := by
  have : (LcAtEveryPrime Z lam ζ a).dK Z.r0 = (fractionFieldLevelZeroDataAtEveryPrime hd a).D := (congrFun (fractionFieldLevelZeroData_d_atEveryPrime hd a) _).symm
  have h := fractionFieldLevelZeroData_D_ne_zero_atEveryPrime hd a
  rw [projAlongD_eq_sub_smul_dK_atEveryPrime, Pi.sub_apply, Pi.smul_apply, this, smul_eq_mul]
  field_simp
  ring

theorem in_iff_mem_W1_and_apply_r0_eq_zero_atEveryPrime (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : (levelZeroLeafModuleAtEveryPrime hd).In a ψ ↔ ψ ∈ (LcAtEveryPrime Z lam ζ a).W1 ∧ ψ Z.r0 = 0 := by
  have h1 := fractionFieldLevelZeroData_D_ne_zero_atEveryPrime hd a
  have h2 := phi_G_ne_zero_atEveryPrime hd a
  have h3 : sK m Z.G.CC ≠ 0 := sK_ne
  have e : m0_φ_atEveryPrime Z a (leafBoundaryQuotientAtEveryPrime hd ^ 2) / m0_φ_atEveryPrime Z a Z.q ^ 2 = ((fractionFieldLevelZeroDataAtEveryPrime hd a).D ^ 2)⁻¹ := by
    rw [map_pow, phi_c_eq_sK_mul_phi_G_atEveryPrime, phi_q_eq_sK_mul_phi_G_mul_D_atEveryPrime hd]; field_simp
  rw [mem_W1_iff_rho_mulVec_eq_zero_atEveryPrime hd]
  refine Iff.trans ?_ ((fractionFieldLevelZeroDataAtEveryPrime hd a).e_iff h1 ψ)
  show (levelZeroLeafModuleAtEveryPrime hd).mK a (leafBoundaryQuotientAtEveryPrime hd ^ 2 • (leafMatrixDataAtEveryPrime hd).e) *ᵥ ψ = ψ ↔ _
  rw [mK_smul_eq_div_sq_smul_map_atEveryPrime, e, ← vectorRelationData.map_e, smul_mulVec, inv_smul_eq_iff₀ (pow_ne_zero _ h1)]
  rfl

theorem in_projAlongD_of_mem_W1_atEveryPrime {y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (hy : y ∈ (LcAtEveryPrime Z lam ζ a).W1) : (levelZeroLeafModuleAtEveryPrime hd).In a (projAlongDAtEveryPrime hd a y) := by
  refine (in_iff_mem_W1_and_apply_r0_eq_zero_atEveryPrime hd a _).mpr ⟨?_, projAlongD_apply_r0_atEveryPrime hd a y⟩
  simpa using add_mem (leafWithCorrection_W0_le_W1_atEveryPrime hd a (projAlongD_sub_self_mem_W0_atEveryPrime hd a y)) hy

theorem leafWithCorrection_Th_eq_EK_sub_transpose_mulVec_atEveryPrime (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    (LcAtEveryPrime Z lam ζ a).LeafThetaConnection ψ = (fun r => EulerDerivationFractionField Z.B.wt (ψ r)) - ((leafConnectionMatrixAtEveryPrime hd).map (m0_φ_atEveryPrime Z a))ᵀ *ᵥ ψ := by
  funext r
  simp only [LeafModule₂.LeafThetaConnection, leafWithCorrection_T_atEveryPrime hd, ← m0_φ_apply_atEveryPrime, Pi.sub_apply, mulVec, dotProduct, mul_comm (ψ _)]
  rfl

theorem na_eq_projAlongD_na_atEveryPrime {ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (h0 : ψ Z.r0 = 0) :
    (levelZeroLeafModuleAtEveryPrime hd).na Z.B.wt a ψ = projAlongDAtEveryPrime hd a ((LcAtEveryPrime Z lam ζ a).na ψ) := by
  have h1 := fractionFieldLevelZeroData_D_ne_zero_atEveryPrime hd a
  have h2 := phi_G_ne_zero_atEveryPrime hd a
  have h3 : sK m Z.G.CC ≠ 0 := sK_ne
  have e : m0_φ_atEveryPrime Z a (-(Z.q * leafBoundaryCofactorAtEveryPrime hd)) / m0_φ_atEveryPrime Z a Z.q ^ 2 = -((sK m Z.G.CC)⁻¹ * (fractionFieldLevelZeroDataAtEveryPrime hd a).D⁻¹) := by
    rw [map_neg, map_mul, phi_q_eq_sK_mul_phi_G_mul_D_atEveryPrime hd]; field_simp
  have e2 : projAlongDAtEveryPrime hd a (fun r => EulerDerivationFractionField Z.B.wt (ψ r)) = fun r => EulerDerivationFractionField Z.B.wt (ψ r) := by
    rw [projAlongD_eq_sub_smul_dK_atEveryPrime, h0, fractionEuler_zero, mul_zero, zero_smul, sub_zero]
  rw [LeafModule₂.na, projAlongD_smul_atEveryPrime, leafWithCorrection_Th_eq_EK_sub_transpose_mulVec_atEveryPrime hd, projAlongDAtEveryPrime, mulVec_sub, smul_sub, ← projAlongDAtEveryPrime, e2, smul_sub, smul_smul, sub_eq_add_neg,
    ← neg_smul, ← e, mulVec_mulVec]
  show _ + (levelZeroLeafModuleAtEveryPrime hd).mK a ((-(Z.q * leafBoundaryCofactorAtEveryPrime hd)) • ((leafMatrixDataAtEveryPrime hd).P * (leafConnectionMatrixAtEveryPrime hd)ᵀ)) *ᵥ ψ = _
  rw [mK_smul_eq_div_sq_smul_map_atEveryPrime, smul_mulVec, Matrix.map_mul, ← vectorRelationData.map_P]
  rfl

theorem mK_J_mulVec_eq_projAlongD_atEveryPrime (σ : Z.Y.Γ) (z : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    (levelZeroLeafModuleAtEveryPrime hd).mK a ((levelZeroLeafModuleAtEveryPrime hd).J σ) *ᵥ z = projAlongDAtEveryPrime hd a (((leafActionMatrixInvAtEveryPrime hd σ).map (m0_φ_atEveryPrime Z a))ᵀ *ᵥ z) := by
  have h1 := fractionFieldLevelZeroData_D_ne_zero_atEveryPrime hd a
  have h2 := phi_G_ne_zero_atEveryPrime hd a
  have h3 : sK m Z.G.CC ≠ 0 := sK_ne
  have e : m0_φ_atEveryPrime Z a (Z.q * leafBoundaryQuotientAtEveryPrime hd) / m0_φ_atEveryPrime Z a Z.q ^ 2 = (fractionFieldLevelZeroDataAtEveryPrime hd a).D⁻¹ := by
    rw [map_mul, phi_c_eq_sK_mul_phi_G_atEveryPrime, phi_q_eq_sK_mul_phi_G_mul_D_atEveryPrime hd]; field_simp
  show (levelZeroLeafModuleAtEveryPrime hd).mK a ((Z.q * leafBoundaryQuotientAtEveryPrime hd) • ((leafMatrixDataAtEveryPrime hd).P * (leafActionMatrixInvAtEveryPrime hd σ)ᵀ)) *ᵥ z = _
  rw [mK_smul_eq_div_sq_smul_map_atEveryPrime, e, smul_mulVec, Matrix.map_mul, ← vectorRelationData.map_P, projAlongDAtEveryPrime, mulVec_mulVec]
  rfl

theorem in_na_and_na_sub_na_mem_W0_atEveryPrime (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) (h : (levelZeroLeafModuleAtEveryPrime hd).In a ψ) :
    (levelZeroLeafModuleAtEveryPrime hd).In a ((levelZeroLeafModuleAtEveryPrime hd).na Z.B.wt a ψ) ∧ (levelZeroLeafModuleAtEveryPrime hd).na Z.B.wt a ψ - (LcAtEveryPrime Z lam ζ a).na ψ ∈ (LcAtEveryPrime Z lam ζ a).W0 := by
  obtain ⟨h1, h0⟩ := (in_iff_mem_W1_and_apply_r0_eq_zero_atEveryPrime hd a ψ).mp h
  rw [na_eq_projAlongD_na_atEveryPrime hd a h0]
  exact ⟨in_projAlongD_of_mem_W1_atEveryPrime hd a (leafWithCorrection_na_mem_W1_atEveryPrime hd a _ h1), projAlongD_sub_self_mem_W0_atEveryPrime hd a _⟩

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.S
