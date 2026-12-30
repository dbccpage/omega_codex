import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.FractionField

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m) (σ : Z.Y.Γ)

theorem m0_τK_φ (f : PS m Z.G.CC) : Z.τK σ (m0_φ Z 0 f) = m0_φ Z 0 (m0_τ Z σ f) := by
  rw [m0_φ_zero, m0_φ_zero, Z.fieldAction_embedding, m0_τ_apply]

def m0_g (x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC :=
  ((m0_V Z σ).map (m0_φ Z 0))ᵀ *ᵥ fun i => Z.τK σ (x i)

theorem map_V_mul_map_U_eq_one : (m0_V Z σ).map (m0_φ Z 0) * (m0_U Z σ).map (m0_φ Z 0) = 1 := by
  rw [← Matrix.map_mul, levelZero_V_mul_U_eq_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem m0_g_eq {x y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (h : ((m0_U Z σ).map (m0_φ Z 0))ᵀ *ᵥ y = fun i => Z.τK σ (x i)) :
    m0_g Z σ x = y := by
  rw [m0_g, ← h, mulVec_mulVec, ← transpose_mul, mul_eq_one_comm.mp (map_V_mul_map_U_eq_one Z σ), transpose_one, one_mulVec]

theorem m0_U_g (x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    ((m0_U Z σ).map (m0_φ Z 0))ᵀ *ᵥ m0_g Z σ x = fun i => Z.τK σ (x i) := by
  rw [m0_g, mulVec_mulVec, ← transpose_mul, map_V_mul_map_U_eq_one, transpose_one, one_mulVec]

theorem m0_g_d : m0_g Z σ (Z.L 0).dK = (Z.L 0).dK := by
  refine m0_g_eq Z σ (funext fun r => ?_)
  have := congrArg (m0_φ Z 0) (congrFun (m0_U_d Z σ) r)
  rw [← m0_τK_φ] at this
  rw [← fractionFieldRelationData_d]
  simpa [mulVec, dotProduct, fractionFieldRelationData, vectorRelationData.map] using this

theorem m0_g_smul (c : LeafSeriesFractionField m Z.G.CC) (x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    m0_g Z σ (c • x) = Z.τK σ c • m0_g Z σ x := by
  rw [m0_g, m0_g, ← mulVec_smul]
  congr 1
  funext i
  simp

theorem m0_g_sub (x y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : m0_g Z σ (x - y) = m0_g Z σ x - m0_g Z σ y := by
  rw [m0_g, m0_g, m0_g, ← mulVec_sub]
  congr 1
  funext i
  simp

theorem galoisAction_mem_coboundaries {x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (hx : x ∈ (Z.L 0).W0) : m0_g Z σ x ∈ (Z.L 0).W0 := by
  obtain ⟨c, rfl⟩ := (mem_leafCoboundaries_iff _ _).mp hx
  rw [m0_g_smul, m0_g_d]
  exact Submodule.smul_mem _ _ (dK_mem_W0 _)

theorem m0_g_W1 {x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (hx : x ∈ (Z.L 0).W1) : m0_g Z σ x ∈ (Z.L 0).W1 := by
  rw [m0_W1_iff] at hx ⊢
  have h := (fractionFieldRelationData Z 0).ρ_V (Z.τK σ : LeafSeriesFractionField m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC) (map_V_mul_map_U_eq_one Z σ)
    ((map_ne_zero_iff _ (Z.τK σ).injective).mpr (fractionFieldRelationData_D_ne_zero Z 0)) (fun k => by
      obtain ⟨c, hc⟩ := m0_U_ρ Z σ k
      refine ⟨m0_φ Z 0 c, fun r => ?_⟩
      have := congrArg (m0_φ Z 0) (hc r)
      simp only [map_sum, map_mul, ← m0_τK_φ] at this
      exact this)
    (Y := Matrix.of fun r (_ : Unit) => Z.τK σ (x r)) (by
      ext1 k u
      have := congrArg (Z.τK σ) (congrFun hx k)
      simpa [mulVec, dotProduct, mul_apply] using this)
  funext k
  exact congrFun (congrFun h k) ()

theorem m0_T_eq : m0_U Z σ * (m0_T Z).map (m0_τ Z σ) = (m0_U Z σ).map (WeightedEulerOperator Z.B.wt) + m0_T Z * m0_U Z σ := by
  ext1 i j
  have := congrArg (leafRestrictionRingHom Z.G.io Z.β) (congrFun (congrFun (Z.M.T_eq _ (m0_res_mem Z σ)) i) j)
  simp only [mul_apply, Matrix.add_apply, map_apply, map_sum, map_mul, map_add, leafRestrictionRingHom_apply, cocycleOverPadicComplex, W71.Du.rankOneBaseCp_iota_eq,
    leafRestriction_galoisAction, leafRestriction_discEuler_of_tangent Z.M (m0_hT Z)] at this
  simpa only [mul_apply, Matrix.add_apply, map_apply, m0_U, m0_T, m0_Φ_apply] using this

theorem m0_g_Th (x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : m0_g Z σ ((Z.L 0).LeafThetaConnection x) = (Z.L 0).LeafThetaConnection (m0_g Z σ x) := by
  refine m0_g_eq Z σ (funext fun r => ?_)
  have hx := m0_U_g Z σ x
  generalize m0_g Z σ x = y at hx ⊢
  have hx' : ∀ i, Z.τK σ (x i) = ∑ l, m0_φ Z 0 (m0_U Z σ l i) * y l := fun i => (congrFun hx i).symm
  have hT : ∀ k, ∑ l, m0_φ Z 0 (m0_U Z σ k l) * m0_φ Z 0 (m0_τ Z σ (m0_T Z l r)) =
      EulerDerivationFractionField Z.B.wt (m0_φ Z 0 (m0_U Z σ k r)) + ∑ l, m0_φ Z 0 (m0_T Z k l) * m0_φ Z 0 (m0_U Z σ l r) := fun k => by
    have := congrArg (m0_φ Z 0) (congrFun (congrFun (m0_T_eq Z σ) k) r)
    simp only [mul_apply, Matrix.add_apply, map_apply, map_sum, map_mul, map_add] at this
    rw [this, m0_φ_zero Z (m0_U Z σ k r), fractionEuler_toFraction, m0_φ_zero]
  have hE : Z.τK σ (EulerDerivationFractionField Z.B.wt (x r)) = EulerDerivationFractionField Z.B.wt (Z.τK σ (x r)) :=
    fractionEuler_comm_of_extends_twist Z.B.wt _ _ (Z.τK σ : LeafSeriesFractionField m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC) (Z.fieldAction_embedding σ) _
  have h1 : ∑ l, m0_φ Z 0 (m0_τ Z σ (m0_T Z l r)) * ∑ k, m0_φ Z 0 (m0_U Z σ k l) * y k =
      ∑ k, (∑ l, m0_φ Z 0 (m0_U Z σ k l) * m0_φ Z 0 (m0_τ Z σ (m0_T Z l r))) * y k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ l, m0_φ Z 0 (m0_U Z σ l r) * ∑ k, m0_φ Z 0 (m0_T Z k l) * y k =
      ∑ k, (∑ l, m0_φ Z 0 (m0_T Z k l) * m0_φ Z 0 (m0_U Z σ l r)) * y k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [m0_Th_eq, Pi.sub_apply, mulVec, dotProduct, transpose_apply, map_apply, map_sub, map_sum, map_mul, hE,
    m0_τK_φ, hx', mul_sub, Finset.sum_sub_distrib, fractionEuler_sum, fractionEuler_mul, Finset.sum_add_distrib]
  rw [h1, h2]
  simp only [hT, add_mul, Finset.sum_add_distrib]
  ring

theorem galoisAction_connection (x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : m0_g Z σ ((Z.L 0).na x) =
    (ik (MvPowerSeries.C (Z.v σ)) : LeafSeriesFractionField m Z.G.CC) • (Z.L 0).na (m0_g Z σ x) := by
  rw [LeafModule₂.na, LeafModule₂.na, m0_g_smul, m0_g_Th, smul_smul, map_inv₀, fractionCoord_eq_X_zero, Z.fieldAction_embedding, Gal.act, seriesTwist_X, map_mul, mul_inv]
  congr 2
  have h : Z.G.io (chi p ((Z.Y.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ≠ 0 := by
    rw [← norm_ne_zero_iff, Z.G.io_norm, W71.Ch.norm_chi_eq_one]; exact one_ne_zero
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← map_mul, ← map_mul, LeafData₂.v, Gal.ch, Gal.ch, ← zpow_add₀ h]
  simp [LatticeWithFormBasis.wt]

theorem m0_conn : (m0_W Z).Conn Z.B.wt Z.τK Z.v := by
  refine ⟨fun x hx => (m0_link Z 0 x hx).1, fun σ x hx => ?_⟩
  obtain ⟨h1, -⟩ := (m0_In_iff Z 0 x).mp hx
  rw [m0_J_eq, m0_J_eq, ← m0_g, ← m0_g, connection_eq_projectionAlongVector Z 0 (projectionAlongVector_apply_base_index Z 0 _), ← projectionAlongVector_smul]
  refine projectionAlongVector_congr Z 0 ?_
  have a1 := galoisAction_mem_coboundaries Z σ (m0_link Z 0 x hx).2
  have a2 := Submodule.smul_mem _ (ik (MvPowerSeries.C (Z.v σ)) : LeafSeriesFractionField m Z.G.CC)
    (nabla_mem_W0 (leafCompatibility_levelZero Z 0) _ (projectionAlongVector_sub_mem_coboundaries Z 0 (m0_g Z σ x)))
  rw [m0_g_sub, galoisAction_connection] at a1
  rw [nabla_row_sub, smul_sub] at a2
  simpa using sub_mem a1 a2

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
