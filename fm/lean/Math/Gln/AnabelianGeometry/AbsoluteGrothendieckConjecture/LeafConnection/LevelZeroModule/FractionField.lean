import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.Defs

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m) (a : Fin m → ℕ∞)

def m0_φ : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC := ik.comp (specializeRingHom a)
theorem m0_φ_apply (f : PS m Z.G.CC) : m0_φ Z a f = ik (sp a f) := congrArg ik (specializeRingHom_apply a f)
theorem m0_φ_zero (f : PS m Z.G.CC) : m0_φ Z 0 f = ik f := by rw [m0_φ_apply, specialize_zero]
def fractionFieldRelationData : vectorRelationData (LeafSeriesFractionField m Z.G.CC) Z.M.R Z.M.f := (m0_X Z).map (m0_φ Z a)

theorem m0_L_d (r : Fin Z.M.R) : (Z.L a).d r = sp a ((Z.M.lf Z.G.io Z.β Z.B.wt).d r) := (specialize_leafRestriction _ _ a _).symm
theorem m0_L_ρ (k : Fin Z.M.f) (r : Fin Z.M.R) : (Z.L a).ρ k r = sp a ((Z.M.lf Z.G.io Z.β Z.B.wt).ρ k r) :=
  (specialize_leafRestriction _ _ a _).symm
theorem m0_L_T (l r : Fin Z.M.R) : (Z.L a).T l r = sp a ((Z.M.lf Z.G.io Z.β Z.B.wt).T l r) :=
  (specialize_leafRestriction _ _ a _).symm

theorem fractionFieldRelationData_d : (fractionFieldRelationData Z a).d = (Z.L a).dK := funext fun r => by
  rw [LeafModule₂.dK, m0_L_d, ← m0_φ_apply]
  exact congrArg (m0_φ Z a) (m0_Φ_apply Z _)
theorem fractionFieldRelationData_rho (k : Fin Z.M.f) (r : Fin Z.M.R) : (fractionFieldRelationData Z a).ρ k r = ik ((Z.L a).ρ k r) := by
  rw [m0_L_ρ, ← m0_φ_apply]
  exact congrArg (m0_φ Z a) (m0_Φ_apply Z _)
theorem m0_W1_iff (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : ψ ∈ (Z.L a).W1 ↔ (fractionFieldRelationData Z a).ρ *ᵥ ψ = 0 := by
  rw [mem_W1, funext_iff]
  refine forall_congr' fun k => ?_
  simp only [mulVec, dotProduct, fractionFieldRelationData_rho, mul_comm, Pi.zero_apply]

theorem m0_φq : m0_φ Z a Z.q = sK m Z.G.CC * m0_φ Z a (m0_G Z) * (fractionFieldRelationData Z a).D := by
  rw [m0_q_eq, m0_c, map_mul, map_mul, m0_φ_apply Z a (MvPowerSeries.X 0), specialize_X_zero₂]; rfl
theorem m0_φq_ne : m0_φ Z a Z.q ≠ 0 := by rw [m0_φ_apply]; exact toFraction_ne_zero (m0_q_ne Z a)
theorem fractionFieldRelationData_D_ne_zero : (fractionFieldRelationData Z a).D ≠ 0 := fun h0 => m0_φq_ne Z a (by rw [m0_φq, h0, mul_zero])
theorem levelZero_map_G_ne_zero : m0_φ Z a (m0_G Z) ≠ 0 := fun h0 => m0_φq_ne Z a (by rw [m0_φq, h0, mul_zero, zero_mul])
theorem m0_φc : m0_φ Z a (m0_c Z) = sK m Z.G.CC * m0_φ Z a (m0_G Z) := by
  rw [m0_c, map_mul, m0_φ_apply Z a (MvPowerSeries.X 0), specialize_X_zero₂]; rfl

theorem leafCompatibility_levelZero : leafCompatibility (Z.L a) := by
  have h := leafCompatibility_leafModule Z.M (m0_hT Z)
  refine ⟨h.w0, fun r => ?_, fun k => ?_, fun k => ?_, ⟨Z.r0, fun h0 => fractionFieldRelationData_D_ne_zero Z a ?_⟩, fun r k => ?_⟩
  · have := congrArg (specializeRingHom a) (h.d_th r)
    simp only [map_sum, map_mul, specializeRingHom_apply, specialize_euler] at this
    simp only [m0_L_d, m0_L_T]; exact this
  · have := congrArg (specializeRingHom a) (h.d_ρ k)
    simp only [map_sum, map_mul, map_zero, specializeRingHom_apply] at this
    simp only [m0_L_d, m0_L_ρ]; exact this
  · obtain ⟨y, hy⟩ := h.ρ_th k
    refine ⟨fun i => y i * specializationFactors a i, fun r => ?_⟩
    have e : specializeRingHom a (1 + ∑ i, MvPowerSeries.C (y i) * MvPowerSeries.X i : PS m Z.G.CC) =
        1 + ∑ i, MvPowerSeries.C (y i * specializationFactors a i) * MvPowerSeries.X i := by
      simp only [map_add, map_one, map_sum, map_mul, specializeRingHom, seriesTwistRingHom_apply, seriesTwist_C, seriesTwist_X, RingHom.id_apply,
        mul_assoc]
    have := congrArg (specializeRingHom a) (hy r)
    rw [map_mul, e] at this
    simp only [map_add, map_sum, map_mul (specializeRingHom a), specializeRingHom_apply, specialize_euler] at this
    simp only [m0_L_ρ, m0_L_T]; exact this
  · show (fractionFieldRelationData Z a).d Z.r0 = 0
    rw [fractionFieldRelationData_d, LeafModule₂.dK, h0, map_zero]
  · obtain ⟨u, hu⟩ := h.uni r k
    refine ⟨fun i => sp a (u i), fun l => ?_⟩
    have := congrArg (specializeRingHom a) (hu l)
    simp only [map_sum, map_mul, apply_ite (specializeRingHom a), map_zero, specializeRingHom_apply] at this
    simp only [m0_L_d, m0_L_ρ]; exact this

theorem levelZero_fractionMatrix_smul (x : PS m Z.G.CC) (N : Matrix (Fin Z.M.R) (Fin Z.M.R) (PS m Z.G.CC)) :
    (m0_W Z).mK a (x • N) = (m0_φ Z a x / m0_φ Z a Z.q ^ 2) • N.map (m0_φ Z a) := by
  ext1 i j
  show ik (sp a (x * N i j)) / ik (sp a Z.q) ^ 2 = m0_φ Z a x / m0_φ Z a Z.q ^ 2 * m0_φ Z a (N i j)
  rw [← m0_φ_apply, ← m0_φ_apply, map_mul]; ring

def projectionAlongVector (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC := (fractionFieldRelationData Z a).D⁻¹ • ((fractionFieldRelationData Z a).P *ᵥ y)

theorem projectionAlongVector_eq (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    projectionAlongVector Z a y = y - ((fractionFieldRelationData Z a).D⁻¹ * y Z.r0) • (Z.L a).dK := by
  rw [projectionAlongVector, vectorRelationData.P_vec, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ (fractionFieldRelationData_D_ne_zero Z a), one_smul, fractionFieldRelationData_d]; rfl
theorem projectionAlongVector_sub_mem_coboundaries (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : projectionAlongVector Z a y - y ∈ (Z.L a).W0 := by
  rw [projectionAlongVector_eq, sub_sub_cancel_left]
  exact neg_mem (Submodule.smul_mem _ _ (dK_mem_W0 _))
theorem projectionAlongVector_congr {y z : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (h : y - z ∈ (Z.L a).W0) : projectionAlongVector Z a y = projectionAlongVector Z a z := by
  obtain ⟨c, hc⟩ := (mem_leafCoboundaries_iff _ _).mp h
  rw [eq_add_of_sub_eq hc.symm, projectionAlongVector, projectionAlongVector, mulVec_add, mulVec_smul, ← fractionFieldRelationData_d, vectorRelationData.P_d, smul_zero, zero_add]
theorem projectionAlongVector_smul (c : LeafSeriesFractionField m Z.G.CC) (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : projectionAlongVector Z a (c • y) = c • projectionAlongVector Z a y := by
  rw [projectionAlongVector, projectionAlongVector, mulVec_smul, smul_comm]
theorem projectionAlongVector_apply_base_index (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : projectionAlongVector Z a y Z.r0 = 0 := by
  have : (Z.L a).dK Z.r0 = (fractionFieldRelationData Z a).D := (congrFun (fractionFieldRelationData_d Z a) _).symm
  have h := fractionFieldRelationData_D_ne_zero Z a
  rw [projectionAlongVector_eq, Pi.sub_apply, Pi.smul_apply, this, smul_eq_mul]
  field_simp
  ring

theorem m0_In_iff (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : (m0_W Z).In a ψ ↔ ψ ∈ (Z.L a).W1 ∧ ψ Z.r0 = 0 := by
  have h1 := fractionFieldRelationData_D_ne_zero Z a
  have h2 := levelZero_map_G_ne_zero Z a
  have h3 : sK m Z.G.CC ≠ 0 := sK_ne
  have e : m0_φ Z a (m0_c Z ^ 2) / m0_φ Z a Z.q ^ 2 = ((fractionFieldRelationData Z a).D ^ 2)⁻¹ := by
    rw [map_pow, m0_φc, m0_φq]; field_simp
  rw [m0_W1_iff]
  refine Iff.trans ?_ ((fractionFieldRelationData Z a).e_iff h1 ψ)
  show (m0_W Z).mK a (m0_c Z ^ 2 • (m0_X Z).e) *ᵥ ψ = ψ ↔ _
  rw [levelZero_fractionMatrix_smul, e, ← vectorRelationData.map_e, smul_mulVec, inv_smul_eq_iff₀ (pow_ne_zero _ h1)]
  rfl

theorem projectionAlongVector_mem_of_cocycle {y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (hy : y ∈ (Z.L a).W1) : (m0_W Z).In a (projectionAlongVector Z a y) := by
  refine (m0_In_iff Z a _).mpr ⟨?_, projectionAlongVector_apply_base_index Z a y⟩
  simpa using add_mem (W0_le_W1 (leafCompatibility_levelZero Z a) (projectionAlongVector_sub_mem_coboundaries Z a y)) hy

theorem m0_Th_eq (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    (Z.L a).LeafThetaConnection ψ = (fun r => EulerDerivationFractionField Z.B.wt (ψ r)) - ((m0_T Z).map (m0_φ Z a))ᵀ *ᵥ ψ := by
  funext r
  simp only [LeafModule₂.LeafThetaConnection, m0_L_T, ← m0_φ_apply, Pi.sub_apply, mulVec, dotProduct, mul_comm (ψ _)]
  rfl

theorem connection_eq_projectionAlongVector {ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (h0 : ψ Z.r0 = 0) :
    (m0_W Z).na Z.B.wt a ψ = projectionAlongVector Z a ((Z.L a).na ψ) := by
  have h1 := fractionFieldRelationData_D_ne_zero Z a
  have h2 := levelZero_map_G_ne_zero Z a
  have h3 : sK m Z.G.CC ≠ 0 := sK_ne
  have e : m0_φ Z a (-(Z.q * m0_G Z)) / m0_φ Z a Z.q ^ 2 = -((sK m Z.G.CC)⁻¹ * (fractionFieldRelationData Z a).D⁻¹) := by
    rw [map_neg, map_mul, m0_φq]; field_simp
  have e2 : projectionAlongVector Z a (fun r => EulerDerivationFractionField Z.B.wt (ψ r)) = fun r => EulerDerivationFractionField Z.B.wt (ψ r) := by
    rw [projectionAlongVector_eq, h0, fractionEuler_zero, mul_zero, zero_smul, sub_zero]
  rw [LeafModule₂.na, projectionAlongVector_smul, m0_Th_eq, projectionAlongVector, mulVec_sub, smul_sub, ← projectionAlongVector, e2, smul_sub, smul_smul, sub_eq_add_neg,
    ← neg_smul, ← e, mulVec_mulVec]
  show _ + (m0_W Z).mK a ((-(Z.q * m0_G Z)) • ((m0_X Z).P * (m0_T Z)ᵀ)) *ᵥ ψ = _
  rw [levelZero_fractionMatrix_smul, smul_mulVec, Matrix.map_mul, ← vectorRelationData.map_P]
  rfl

theorem m0_J_eq (σ : Z.Y.Γ) (z : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    (m0_W Z).mK a ((m0_W Z).J σ) *ᵥ z = projectionAlongVector Z a (((m0_V Z σ).map (m0_φ Z a))ᵀ *ᵥ z) := by
  have h1 := fractionFieldRelationData_D_ne_zero Z a
  have h2 := levelZero_map_G_ne_zero Z a
  have h3 : sK m Z.G.CC ≠ 0 := sK_ne
  have e : m0_φ Z a (Z.q * m0_c Z) / m0_φ Z a Z.q ^ 2 = (fractionFieldRelationData Z a).D⁻¹ := by
    rw [map_mul, m0_φc, m0_φq]; field_simp
  show (m0_W Z).mK a ((Z.q * m0_c Z) • ((m0_X Z).P * (m0_V Z σ)ᵀ)) *ᵥ z = _
  rw [levelZero_fractionMatrix_smul, e, smul_mulVec, Matrix.map_mul, ← vectorRelationData.map_P, projectionAlongVector, mulVec_mulVec]
  rfl

theorem m0_link (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) (h : (m0_W Z).In a ψ) :
    (m0_W Z).In a ((m0_W Z).na Z.B.wt a ψ) ∧ (m0_W Z).na Z.B.wt a ψ - (Z.L a).na ψ ∈ (Z.L a).W0 := by
  obtain ⟨h1, h0⟩ := (m0_In_iff Z a ψ).mp h
  rw [connection_eq_projectionAlongVector Z a h0]
  exact ⟨projectionAlongVector_mem_of_cocycle Z a (nabla_mem_W1 (leafCompatibility_levelZero Z a) _ h1), projectionAlongVector_sub_mem_coboundaries Z a _⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
