import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.LeafComparison

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.S
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Z : LeafData₂ p m} {lam ζ : Fin Z.M.h → ℂ_[p]} (hd : IsFixedTorsionPoint Z lam ζ)
variable (a : Fin m → ℕ∞)

def fractionFieldLevelZeroData : vectorRelationData (LeafSeriesFractionField m Z.G.CC) Z.M.R Z.M.f := (leafMatrixData hd).map (m0_φ Z a)

theorem fractionFieldLevelZeroData_d : (fractionFieldLevelZeroData hd a).d = (Lc Z lam ζ a).dK := funext fun r => by
  rw [LeafModule₂.dK, leafWithCorrection_d hd, ← m0_φ_apply]; rfl
theorem fractionFieldLevelZeroData_rho (k : Fin Z.M.f) (r : Fin Z.M.R) : (fractionFieldLevelZeroData hd a).ρ k r = ik ((Lc Z lam ζ a).ρ k r) := by
  rw [leafWithCorrection_rho hd, ← m0_φ_apply]; rfl
theorem mem_W1_iff_rho_mulVec_eq_zero (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : ψ ∈ (Lc Z lam ζ a).W1 ↔ (fractionFieldLevelZeroData hd a).ρ *ᵥ ψ = 0 := by
  rw [mem_W1, funext_iff]
  refine forall_congr' fun k => ?_
  simp only [mulVec, dotProduct, fractionFieldLevelZeroData_rho hd, mul_comm, Pi.zero_apply]

theorem phi_q_eq_sK_mul_phi_G_mul_D : m0_φ Z a Z.q = sK m Z.G.CC * m0_φ Z a (leafBoundaryCofactor hd) * (fractionFieldLevelZeroData hd a).D := by
  rw [eq_leafBoundaryQuotient_mul_D hd, leafBoundaryQuotient, map_mul, map_mul, m0_φ_apply Z a (MvPowerSeries.X 0), specialize_X_zero₂]; rfl
theorem fractionFieldLevelZeroData_D_ne_zero : (fractionFieldLevelZeroData hd a).D ≠ 0 := fun h0 => m0_φq_ne Z a (by rw [phi_q_eq_sK_mul_phi_G_mul_D hd, h0, mul_zero])
theorem phi_G_ne_zero : m0_φ Z a (leafBoundaryCofactor hd) ≠ 0 := fun h0 => m0_φq_ne Z a (by rw [phi_q_eq_sK_mul_phi_G_mul_D hd, h0, mul_zero, zero_mul])
theorem phi_c_eq_sK_mul_phi_G : m0_φ Z a (leafBoundaryQuotient hd) = sK m Z.G.CC * m0_φ Z a (leafBoundaryCofactor hd) := by
  rw [leafBoundaryQuotient, map_mul, m0_φ_apply Z a (MvPowerSeries.X 0), specialize_X_zero₂]; rfl

theorem mK_smul_eq_div_sq_smul_map (x : PS m Z.G.CC) (N : Matrix (Fin Z.M.R) (Fin Z.M.R) (PS m Z.G.CC)) :
    (levelZeroLeafModule hd).mK a (x • N) = (m0_φ Z a x / m0_φ Z a Z.q ^ 2) • N.map (m0_φ Z a) := by
  ext1 i j
  show ik (sp a (x * N i j)) / ik (sp a Z.q) ^ 2 = m0_φ Z a x / m0_φ Z a Z.q ^ 2 * m0_φ Z a (N i j)
  rw [← m0_φ_apply, ← m0_φ_apply, map_mul]; ring

def projAlongD (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC := (fractionFieldLevelZeroData hd a).D⁻¹ • ((fractionFieldLevelZeroData hd a).P *ᵥ y)

theorem projAlongD_eq_sub_smul_dK (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    projAlongD hd a y = y - ((fractionFieldLevelZeroData hd a).D⁻¹ * y Z.r0) • (Lc Z lam ζ a).dK := by
  rw [projAlongD, vectorRelationData.P_vec, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ (fractionFieldLevelZeroData_D_ne_zero hd a), one_smul, fractionFieldLevelZeroData_d hd]; rfl
theorem projAlongD_sub_self_mem_W0 (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : projAlongD hd a y - y ∈ (Lc Z lam ζ a).W0 := by
  rw [projAlongD_eq_sub_smul_dK, sub_sub_cancel_left]
  exact neg_mem (Submodule.smul_mem _ _ (dK_mem_W0 _))
theorem projAlongD_eq_of_sub_mem_W0 {y z : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (h : y - z ∈ (Lc Z lam ζ a).W0) : projAlongD hd a y = projAlongD hd a z := by
  obtain ⟨c, hc⟩ := (mem_leafCoboundaries_iff _ _).mp h
  rw [eq_add_of_sub_eq hc.symm, projAlongD, projAlongD, mulVec_add, mulVec_smul, ← fractionFieldLevelZeroData_d hd, vectorRelationData.P_d, smul_zero, zero_add]
theorem projAlongD_smul (c : LeafSeriesFractionField m Z.G.CC) (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : projAlongD hd a (c • y) = c • projAlongD hd a y := by
  rw [projAlongD, projAlongD, mulVec_smul, smul_comm]
theorem projAlongD_apply_r0 (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : projAlongD hd a y Z.r0 = 0 := by
  have : (Lc Z lam ζ a).dK Z.r0 = (fractionFieldLevelZeroData hd a).D := (congrFun (fractionFieldLevelZeroData_d hd a) _).symm
  have h := fractionFieldLevelZeroData_D_ne_zero hd a
  rw [projAlongD_eq_sub_smul_dK, Pi.sub_apply, Pi.smul_apply, this, smul_eq_mul]
  field_simp
  ring

theorem in_iff_mem_W1_and_apply_r0_eq_zero (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : (levelZeroLeafModule hd).In a ψ ↔ ψ ∈ (Lc Z lam ζ a).W1 ∧ ψ Z.r0 = 0 := by
  have h1 := fractionFieldLevelZeroData_D_ne_zero hd a
  have h2 := phi_G_ne_zero hd a
  have h3 : sK m Z.G.CC ≠ 0 := sK_ne
  have e : m0_φ Z a (leafBoundaryQuotient hd ^ 2) / m0_φ Z a Z.q ^ 2 = ((fractionFieldLevelZeroData hd a).D ^ 2)⁻¹ := by
    rw [map_pow, phi_c_eq_sK_mul_phi_G, phi_q_eq_sK_mul_phi_G_mul_D hd]; field_simp
  rw [mem_W1_iff_rho_mulVec_eq_zero hd]
  refine Iff.trans ?_ ((fractionFieldLevelZeroData hd a).e_iff h1 ψ)
  show (levelZeroLeafModule hd).mK a (leafBoundaryQuotient hd ^ 2 • (leafMatrixData hd).e) *ᵥ ψ = ψ ↔ _
  rw [mK_smul_eq_div_sq_smul_map, e, ← vectorRelationData.map_e, smul_mulVec, inv_smul_eq_iff₀ (pow_ne_zero _ h1)]
  rfl

theorem in_projAlongD_of_mem_W1 {y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (hy : y ∈ (Lc Z lam ζ a).W1) : (levelZeroLeafModule hd).In a (projAlongD hd a y) := by
  refine (in_iff_mem_W1_and_apply_r0_eq_zero hd a _).mpr ⟨?_, projAlongD_apply_r0 hd a y⟩
  simpa using add_mem (leafWithCorrection_W0_le_W1 hd a (projAlongD_sub_self_mem_W0 hd a y)) hy

theorem leafWithCorrection_Th_eq_EK_sub_transpose_mulVec (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    (Lc Z lam ζ a).LeafThetaConnection ψ = (fun r => EulerDerivationFractionField Z.B.wt (ψ r)) - ((leafConnectionMatrix hd).map (m0_φ Z a))ᵀ *ᵥ ψ := by
  funext r
  simp only [LeafModule₂.LeafThetaConnection, leafWithCorrection_T hd, ← m0_φ_apply, Pi.sub_apply, mulVec, dotProduct, mul_comm (ψ _)]
  rfl

theorem na_eq_projAlongD_na {ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (h0 : ψ Z.r0 = 0) :
    (levelZeroLeafModule hd).na Z.B.wt a ψ = projAlongD hd a ((Lc Z lam ζ a).na ψ) := by
  have h1 := fractionFieldLevelZeroData_D_ne_zero hd a
  have h2 := phi_G_ne_zero hd a
  have h3 : sK m Z.G.CC ≠ 0 := sK_ne
  have e : m0_φ Z a (-(Z.q * leafBoundaryCofactor hd)) / m0_φ Z a Z.q ^ 2 = -((sK m Z.G.CC)⁻¹ * (fractionFieldLevelZeroData hd a).D⁻¹) := by
    rw [map_neg, map_mul, phi_q_eq_sK_mul_phi_G_mul_D hd]; field_simp
  have e2 : projAlongD hd a (fun r => EulerDerivationFractionField Z.B.wt (ψ r)) = fun r => EulerDerivationFractionField Z.B.wt (ψ r) := by
    rw [projAlongD_eq_sub_smul_dK, h0, fractionEuler_zero, mul_zero, zero_smul, sub_zero]
  rw [LeafModule₂.na, projAlongD_smul, leafWithCorrection_Th_eq_EK_sub_transpose_mulVec hd, projAlongD, mulVec_sub, smul_sub, ← projAlongD, e2, smul_sub, smul_smul, sub_eq_add_neg,
    ← neg_smul, ← e, mulVec_mulVec]
  show _ + (levelZeroLeafModule hd).mK a ((-(Z.q * leafBoundaryCofactor hd)) • ((leafMatrixData hd).P * (leafConnectionMatrix hd)ᵀ)) *ᵥ ψ = _
  rw [mK_smul_eq_div_sq_smul_map, smul_mulVec, Matrix.map_mul, ← vectorRelationData.map_P]
  rfl

theorem mK_J_mulVec_eq_projAlongD (σ : Z.Y.Γ) (z : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    (levelZeroLeafModule hd).mK a ((levelZeroLeafModule hd).J σ) *ᵥ z = projAlongD hd a (((leafActionMatrixInv hd σ).map (m0_φ Z a))ᵀ *ᵥ z) := by
  have h1 := fractionFieldLevelZeroData_D_ne_zero hd a
  have h2 := phi_G_ne_zero hd a
  have h3 : sK m Z.G.CC ≠ 0 := sK_ne
  have e : m0_φ Z a (Z.q * leafBoundaryQuotient hd) / m0_φ Z a Z.q ^ 2 = (fractionFieldLevelZeroData hd a).D⁻¹ := by
    rw [map_mul, phi_c_eq_sK_mul_phi_G, phi_q_eq_sK_mul_phi_G_mul_D hd]; field_simp
  show (levelZeroLeafModule hd).mK a ((Z.q * leafBoundaryQuotient hd) • ((leafMatrixData hd).P * (leafActionMatrixInv hd σ)ᵀ)) *ᵥ z = _
  rw [mK_smul_eq_div_sq_smul_map, e, smul_mulVec, Matrix.map_mul, ← vectorRelationData.map_P, projAlongD, mulVec_mulVec]
  rfl

theorem in_na_and_na_sub_na_mem_W0 (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) (h : (levelZeroLeafModule hd).In a ψ) :
    (levelZeroLeafModule hd).In a ((levelZeroLeafModule hd).na Z.B.wt a ψ) ∧ (levelZeroLeafModule hd).na Z.B.wt a ψ - (Lc Z lam ζ a).na ψ ∈ (Lc Z lam ζ a).W0 := by
  obtain ⟨h1, h0⟩ := (in_iff_mem_W1_and_apply_r0_eq_zero hd a ψ).mp h
  rw [na_eq_projAlongD_na hd a h0]
  exact ⟨in_projAlongD_of_mem_W1 hd a (leafWithCorrection_na_mem_W1 hd a _ h1), projAlongD_sub_self_mem_W0 hd a _⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.S
