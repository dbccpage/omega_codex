import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.FractionFieldModule

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.S
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Z : LeafData₂ p m} {lam ζ : Fin Z.M.h → ℂ_[p]} (hd : IsFixedTorsionPoint Z lam ζ)
variable (σ : Z.Y.Γ)

def twistedLeafAction (x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC :=
  ((leafActionMatrixInv hd σ).map (m0_φ Z 0))ᵀ *ᵥ fun i => Z.τK σ (x i)

theorem map_inverse_mul_map_cocycle_eq_one : (leafActionMatrixInv hd σ).map (m0_φ Z 0) * (leafActionMatrix₂ hd σ).map (m0_φ Z 0) = 1 := by
  rw [← Matrix.map_mul, leafActionMatrixInv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

theorem twistedLeafAction_eq_of_mulVec {x y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (h : ((leafActionMatrix₂ hd σ).map (m0_φ Z 0))ᵀ *ᵥ y = fun i => Z.τK σ (x i)) :
    twistedLeafAction hd σ x = y := by
  rw [twistedLeafAction, ← h, mulVec_mulVec, ← transpose_mul, mul_eq_one_comm.mp (map_inverse_mul_map_cocycle_eq_one hd σ), transpose_one, one_mulVec]

theorem mulVec_twistedLeafAction (x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    ((leafActionMatrix₂ hd σ).map (m0_φ Z 0))ᵀ *ᵥ twistedLeafAction hd σ x = fun i => Z.τK σ (x i) := by
  rw [twistedLeafAction, mulVec_mulVec, ← transpose_mul, map_inverse_mul_map_cocycle_eq_one, transpose_one, one_mulVec]

theorem twistedLeafAction_boundary : twistedLeafAction hd σ (Lc Z lam ζ 0).dK = (Lc Z lam ζ 0).dK := by
  refine twistedLeafAction_eq_of_mulVec hd σ (funext fun r => ?_)
  have := congrArg (m0_φ Z 0) (congrFun (leafActionMatrix_transpose_mulVec_boundary hd σ) r)
  rw [← m0_τK_φ] at this
  rw [← fractionFieldLevelZeroData_d hd]
  simpa [mulVec, dotProduct, fractionFieldLevelZeroData, vectorRelationData.map] using this

theorem twistedLeafAction_smul (c : LeafSeriesFractionField m Z.G.CC) (x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) :
    twistedLeafAction hd σ (c • x) = Z.τK σ c • twistedLeafAction hd σ x := by
  rw [twistedLeafAction, twistedLeafAction, ← mulVec_smul]
  congr 1
  funext i
  simp

theorem twistedLeafAction_sub (x y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : twistedLeafAction hd σ (x - y) = twistedLeafAction hd σ x - twistedLeafAction hd σ y := by
  rw [twistedLeafAction, twistedLeafAction, twistedLeafAction, ← mulVec_sub]
  congr 1
  funext i
  simp

theorem twistedLeafAction_mem_W0 {x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (hx : x ∈ (Lc Z lam ζ 0).W0) : twistedLeafAction hd σ x ∈ (Lc Z lam ζ 0).W0 := by
  obtain ⟨c, rfl⟩ := (mem_leafCoboundaries_iff _ _).mp hx
  rw [twistedLeafAction_smul, twistedLeafAction_boundary]
  exact Submodule.smul_mem _ _ (dK_mem_W0 _)

theorem twistedLeafAction_mem_W1 {x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC} (hx : x ∈ (Lc Z lam ζ 0).W1) : twistedLeafAction hd σ x ∈ (Lc Z lam ζ 0).W1 := by
  rw [mem_W1_iff_rho_mulVec_eq_zero hd] at hx ⊢
  have h := (fractionFieldLevelZeroData hd 0).ρ_V (Z.τK σ : LeafSeriesFractionField m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC) (map_inverse_mul_map_cocycle_eq_one hd σ)
    ((map_ne_zero_iff _ (Z.τK σ).injective).mpr (fractionFieldLevelZeroData_D_ne_zero hd 0)) (fun k => by
      obtain ⟨c, hc⟩ := exists_leafActionMatrix_cusp_eq_mul hd σ k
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

theorem leafActionMatrix_mul_map_leafConnectionMatrix : leafActionMatrix₂ hd σ * (leafConnectionMatrix hd).map (m0_τ Z σ) = (leafActionMatrix₂ hd σ).map (WeightedEulerOperator Z.B.wt) + leafConnectionMatrix hd * leafActionMatrix₂ hd σ := by
  have hH : ∀ i j, Z.M.T i j ∈ openDiscConvergentSubring p Z.M.h := fun i j s hs => Z.M.T_hol s hs i j
  have hA : ∀ i j, semilinearSeriesAction₂ p Z.M.act (Z.Y.res σ) (Z.M.T i j) ∈ openDiscConvergentSubring p Z.M.h := fun i j =>
    TransportRankOne.Res.Hd_pshC _ (openActionMatrixEntry p Z.M.act (Z.Y.res σ)) (hH i j)
  have h1 : leafActionMatrix₂ hd σ * (Z.M.T.map fun g => onL Z.G.io Z.β (shift p ζ g)).map (m0_τ Z σ) =
      (leafActionMatrix₂ hd σ).map (WeightedEulerOperator Z.B.wt) + (Z.M.T.map fun g => onL Z.G.io Z.β (shift p ζ g)) * leafActionMatrix₂ hd σ := by
    ext1 i j
    have := congrArg (fun g => onL Z.G.io Z.β (shift p ζ g)) (congrFun (congrFun (Z.M.T_eq _ (m0_res_mem Z σ)) i) j)
    simp only [mul_apply, Matrix.add_apply, map_apply, cocycleOverPadicComplex, W71.Du.rankOneBaseCp_iota_eq] at this
    rw [shift_sum_of_mem_openDisc (torsion_exists_pow_prime_pow_eq_one hd) _ fun l => mul_mem (zA_mem_H _) (hA l j),
      shift_add_of_mem_openDisc (torsion_exists_pow_prime_pow_eq_one hd) (discEuler_mem_H _ (zA_mem_H _)) (sum_mem fun l _ => mul_mem (hH i l) (zA_mem_H _)),
      shift_sum_of_mem_openDisc (torsion_exists_pow_prime_pow_eq_one hd) _ fun l => mul_mem (hH i l) (zA_mem_H _), onL_add,
      leafRestriction_shift_discEuler Z.M (m0_hT Z) (torsion_exists_pow_prime_pow_eq_one hd) (zA_mem_H _), onL_sum, onL_sum] at this
    simp only [shift_mul_of_mem_openDisc (torsion_exists_pow_prime_pow_eq_one hd) (zA_mem_H _) (hA _ _), shift_mul_of_mem_openDisc (torsion_exists_pow_prime_pow_eq_one hd) (hH _ _) (zA_mem_H _),
      onL_mul, onL_shift_actA_eq_tau hd σ (hH _ _)] at this
    simpa only [mul_apply, Matrix.add_apply, map_apply, leafActionMatrix₂, iwasawaToTranslatedLeaf_apply] using this
  rw [leafConnectionMatrix, Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul, h1, diagonal_map (map_zero _), add_assoc]
  congr 2
  ext1 i j
  rw [mul_diagonal, diagonal_mul, tau_lambdaOnLeaf hd, mul_comm]

theorem twistedLeafAction_theta (x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : twistedLeafAction hd σ ((Lc Z lam ζ 0).LeafThetaConnection x) = (Lc Z lam ζ 0).LeafThetaConnection (twistedLeafAction hd σ x) := by
  refine twistedLeafAction_eq_of_mulVec hd σ (funext fun r => ?_)
  have hx := mulVec_twistedLeafAction hd σ x
  generalize twistedLeafAction hd σ x = y at hx ⊢
  have hx' : ∀ i, Z.τK σ (x i) = ∑ l, m0_φ Z 0 (leafActionMatrix₂ hd σ l i) * y l := fun i => (congrFun hx i).symm
  have hT : ∀ k, ∑ l, m0_φ Z 0 (leafActionMatrix₂ hd σ k l) * m0_φ Z 0 (m0_τ Z σ (leafConnectionMatrix hd l r)) =
      EulerDerivationFractionField Z.B.wt (m0_φ Z 0 (leafActionMatrix₂ hd σ k r)) + ∑ l, m0_φ Z 0 (leafConnectionMatrix hd k l) * m0_φ Z 0 (leafActionMatrix₂ hd σ l r) := fun k => by
    have := congrArg (m0_φ Z 0) (congrFun (congrFun (leafActionMatrix_mul_map_leafConnectionMatrix hd σ) k) r)
    simp only [mul_apply, Matrix.add_apply, map_apply, map_sum, map_mul, map_add] at this
    rw [this, m0_φ_zero Z (leafActionMatrix₂ hd σ k r), fractionEuler_toFraction, m0_φ_zero]
  have hE : Z.τK σ (EulerDerivationFractionField Z.B.wt (x r)) = EulerDerivationFractionField Z.B.wt (Z.τK σ (x r)) :=
    fractionEuler_comm_of_extends_twist Z.B.wt _ _ (Z.τK σ : LeafSeriesFractionField m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC) (Z.fieldAction_embedding σ) _
  have h1 : ∑ l, m0_φ Z 0 (m0_τ Z σ (leafConnectionMatrix hd l r)) * ∑ k, m0_φ Z 0 (leafActionMatrix₂ hd σ k l) * y k =
      ∑ k, (∑ l, m0_φ Z 0 (leafActionMatrix₂ hd σ k l) * m0_φ Z 0 (m0_τ Z σ (leafConnectionMatrix hd l r))) * y k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ l, m0_φ Z 0 (leafActionMatrix₂ hd σ l r) * ∑ k, m0_φ Z 0 (leafConnectionMatrix hd k l) * y k =
      ∑ k, (∑ l, m0_φ Z 0 (leafConnectionMatrix hd k l) * m0_φ Z 0 (leafActionMatrix₂ hd σ l r)) * y k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [leafWithCorrection_Th_eq_EK_sub_transpose_mulVec hd, Pi.sub_apply, mulVec, dotProduct, transpose_apply, map_apply, map_sub, map_sum, map_mul, hE,
    m0_τK_φ, hx', mul_sub, Finset.sum_sub_distrib, fractionEuler_sum, fractionEuler_mul, Finset.sum_add_distrib]
  rw [h1, h2]
  simp only [hT, add_mul, Finset.sum_add_distrib]
  ring

theorem twistedLeafAction_nabla (x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : twistedLeafAction hd σ ((Lc Z lam ζ 0).na x) =
    (ik (MvPowerSeries.C (Z.v σ)) : LeafSeriesFractionField m Z.G.CC) • (Lc Z lam ζ 0).na (twistedLeafAction hd σ x) := by
  rw [LeafModule₂.na, LeafModule₂.na, twistedLeafAction_smul, twistedLeafAction_theta, smul_smul, map_inv₀, fractionCoord_eq_X_zero, Z.fieldAction_embedding, Gal.act, seriesTwist_X, map_mul, mul_inv]
  congr 2
  have h : Z.G.io (chi p ((Z.Y.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ≠ 0 := by
    rw [← norm_ne_zero_iff, Z.G.io_norm, W71.Ch.norm_chi_eq_one]; exact one_ne_zero
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← map_mul, ← map_mul, LeafData₂.v, Gal.ch, Gal.ch, ← zpow_add₀ h]
  simp [LatticeWithFormBasis.wt]

theorem levelZeroLeafModule_connection_equivariant : (levelZeroLeafModule hd).Conn Z.B.wt Z.τK Z.v := by
  refine ⟨fun x hx => (in_na_and_na_sub_na_mem_W0 hd 0 x hx).1, fun σ x hx => ?_⟩
  obtain ⟨h1, -⟩ := (in_iff_mem_W1_and_apply_r0_eq_zero hd 0 x).mp hx
  rw [mK_J_mulVec_eq_projAlongD, mK_J_mulVec_eq_projAlongD, ← twistedLeafAction, ← twistedLeafAction, na_eq_projAlongD_na hd 0 (projAlongD_apply_r0 hd 0 _), ← projAlongD_smul]
  refine projAlongD_eq_of_sub_mem_W0 hd 0 ?_
  have a1 := twistedLeafAction_mem_W0 hd σ (in_na_and_na_sub_na_mem_W0 hd 0 x hx).2
  have a2 := Submodule.smul_mem _ (ik (MvPowerSeries.C (Z.v σ)) : LeafSeriesFractionField m Z.G.CC)
    (leafWithCorrection_na_mem_W0 hd 0 _ (projAlongD_sub_self_mem_W0 hd 0 (twistedLeafAction hd σ x)))
  rw [twistedLeafAction_sub, twistedLeafAction_nabla] at a1
  rw [nabla_row_sub, smul_sub] at a2
  simpa using sub_mem a1 a2

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.S
