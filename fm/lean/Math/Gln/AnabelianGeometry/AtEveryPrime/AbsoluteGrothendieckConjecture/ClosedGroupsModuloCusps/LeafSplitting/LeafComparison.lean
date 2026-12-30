import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.LeafComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.LevelZeroMatrices

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.S
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Z : LeafData₂AtEveryPrime p m} {lam ζ : Fin Z.M.h → ℂ_[p]} (hd : IsFixedTorsionPointAtEveryPrime Z lam ζ)
variable (a : Fin m → ℕ∞)

omit hd in
theorem leafWithoutCorrection_d_atEveryPrime (r : Fin Z.M.R) : (LeafWithoutCorrectionAtEveryPrime Z ζ a).d r = sp a ((Z.M.lfF (shift p ζ) Z.G.io Z.β Z.B.wt).d r) :=
  (specialize_leafRestriction _ _ a _).symm

omit hd in
theorem leafWithoutCorrection_rho_atEveryPrime (k : Fin Z.M.f) (r : Fin Z.M.R) :
    (LeafWithoutCorrectionAtEveryPrime Z ζ a).ρ k r = sp a ((Z.M.lfF (shift p ζ) Z.G.io Z.β Z.B.wt).ρ k r) := (specialize_leafRestriction _ _ a _).symm

omit hd in
theorem leafWithoutCorrection_T_atEveryPrime (l r : Fin Z.M.R) : (LeafWithoutCorrectionAtEveryPrime Z ζ a).T l r = sp a ((Z.M.lfF (shift p ζ) Z.G.io Z.β Z.B.wt).T l r) :=
  (specialize_leafRestriction _ _ a _).symm

theorem leafWithCorrection_d_atEveryPrime (r : Fin Z.M.R) : (LcAtEveryPrime Z lam ζ a).d r = sp a ((leafMatrixDataAtEveryPrime hd).d r) :=
  (leafWithoutCorrection_d_atEveryPrime a r).trans (congrArg (sp a) (iwasawaToTranslatedLeaf_apply_atEveryPrime hd _).symm)

theorem leafWithCorrection_rho_atEveryPrime (k : Fin Z.M.f) (r : Fin Z.M.R) : (LcAtEveryPrime Z lam ζ a).ρ k r = sp a ((leafMatrixDataAtEveryPrime hd).ρ k r) :=
  (leafWithoutCorrection_rho_atEveryPrime a k r).trans (congrArg (sp a) (iwasawaToTranslatedLeaf_apply_atEveryPrime hd _).symm)

theorem leafWithCorrection_T_atEveryPrime (l r : Fin Z.M.R) : (LcAtEveryPrime Z lam ζ a).T l r = sp a (leafConnectionMatrixAtEveryPrime hd l r) := by
  show onL _ _ _ + diagonal (fun _ => onL Z.G.io (zb a Z.β) (OpenSubgroupModule.lg p lam)) l r = sp a (onL _ _ _ + diagonal _ l r)
  rw [specialize_add, specialize_leafRestriction, diagonal_apply, diagonal_apply]
  congr 1
  split_ifs
  · exact (specialize_leafRestriction _ _ a _).symm
  · rw [← specializeRingHom_apply, map_zero]
include hd

theorem leafWithCorrection_d_r0_ne_zero_atEveryPrime : (LcAtEveryPrime Z lam ζ a).d Z.r0 ≠ 0 := fun h0 => m0_q_ne_atEveryPrime Z a (by
  rw [eq_leafBoundaryQuotient_mul_D_atEveryPrime hd, specialize_mul, show sp a (leafMatrixDataAtEveryPrime hd).D = 0 from (leafWithCorrection_d_atEveryPrime hd a _).symm.trans h0, mul_zero])

theorem leaf_admissible_atEveryPrime : leafCompatibility (LeafWithoutCorrectionAtEveryPrime Z ζ a) := by
  have h := leafCompatibility_lfF_shift_atEveryPrime Z.M (m0_hT_atEveryPrime Z) (torsion_exists_pow_prime_pow_eq_one_atEveryPrime hd)
  refine ⟨h.w0, fun r => ?_, fun k => ?_, fun k => ?_, ⟨Z.r0, leafWithCorrection_d_r0_ne_zero_atEveryPrime hd a⟩, fun r k => ?_⟩
  · have := congrArg (specializeRingHom a) (h.d_th r)
    simp only [map_sum, map_mul, specializeRingHom_apply, specialize_euler] at this
    simp only [leafWithoutCorrection_d_atEveryPrime, leafWithoutCorrection_T_atEveryPrime]; exact this
  · have := congrArg (specializeRingHom a) (h.d_ρ k)
    simp only [map_sum, map_mul, map_zero, specializeRingHom_apply] at this
    simp only [leafWithoutCorrection_d_atEveryPrime, leafWithoutCorrection_rho_atEveryPrime]; exact this
  · obtain ⟨y, hy⟩ := h.ρ_th k
    refine ⟨fun i => y i * specializationFactors a i, fun r => ?_⟩
    have e : specializeRingHom a (1 + ∑ i, MvPowerSeries.C (y i) * MvPowerSeries.X i : PS m Z.G.CC) =
        1 + ∑ i, MvPowerSeries.C (y i * specializationFactors a i) * MvPowerSeries.X i := by
      simp only [map_add, map_one, map_sum, map_mul, specializeRingHom, seriesTwistRingHom_apply, seriesTwist_C, seriesTwist_X, RingHom.id_apply,
        mul_assoc]
    have := congrArg (specializeRingHom a) (hy r)
    rw [map_mul, e] at this
    simp only [map_add, map_sum, map_mul (specializeRingHom a), specializeRingHom_apply, specialize_euler] at this
    simp only [leafWithoutCorrection_rho_atEveryPrime, leafWithoutCorrection_T_atEveryPrime]; exact this
  · obtain ⟨u, hu⟩ := h.uni r k
    refine ⟨fun i => sp a (u i), fun l => ?_⟩
    have := congrArg (specializeRingHom a) (hu l)
    simp only [map_sum, map_mul, apply_ite (specializeRingHom a), map_zero, specializeRingHom_apply] at this
    simp only [leafWithoutCorrection_d_atEveryPrime, leafWithoutCorrection_rho_atEveryPrime]; exact this

omit hd in
theorem leafWithCorrection_na_eq_na_sub_smul_atEveryPrime (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : (LcAtEveryPrime Z lam ζ a).na ψ =
    (LeafWithoutCorrectionAtEveryPrime Z ζ a).na ψ - ((sK m Z.G.CC)⁻¹ * ik (sp a (lambdaOnLeafAtEveryPrime Z lam))) • ψ := by
  funext r
  have e : ∑ l, ψ l * ik ((LcAtEveryPrime Z lam ζ a).T l r) = ∑ l, ψ l * ik ((LeafWithoutCorrectionAtEveryPrime Z ζ a).T l r) + ik (sp a (lambdaOnLeafAtEveryPrime Z lam)) * ψ r := by
    show ∑ l, ψ l * ik ((LeafWithoutCorrectionAtEveryPrime Z ζ a).T l r + diagonal (fun _ => onL Z.G.io (zb a Z.β) (OpenSubgroupModule.lg p lam)) l r) = _
    simp only [map_add, mul_add, Finset.sum_add_distrib, diagonal_apply, apply_ite (ik : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC),
      map_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, lambdaOnLeafAtEveryPrime, specialize_leafRestriction, mul_comm]
  simp only [LeafModule₂.na, LeafModule₂.LeafThetaConnection, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e]
  show _ * (EulerDerivationFractionField Z.B.wt _ - _) = _ * (EulerDerivationFractionField Z.B.wt _ - _) - _
  ring

theorem leafWithCorrection_na_mem_W0_atEveryPrime : ∀ ψ ∈ (LcAtEveryPrime Z lam ζ a).W0, (LcAtEveryPrime Z lam ζ a).na ψ ∈ (LcAtEveryPrime Z lam ζ a).W0 := fun ψ hψ => by
  rw [leafWithCorrection_na_eq_na_sub_smul_atEveryPrime]
  exact sub_mem (nabla_mem_W0 (leaf_admissible_atEveryPrime hd a) ψ hψ) (Submodule.smul_mem _ _ hψ)

theorem leafWithCorrection_na_mem_W1_atEveryPrime : ∀ ψ ∈ (LcAtEveryPrime Z lam ζ a).W1, (LcAtEveryPrime Z lam ζ a).na ψ ∈ (LcAtEveryPrime Z lam ζ a).W1 := fun ψ hψ => by
  rw [leafWithCorrection_na_eq_na_sub_smul_atEveryPrime]
  exact sub_mem (nabla_mem_W1 (leaf_admissible_atEveryPrime hd a) ψ hψ) (Submodule.smul_mem _ _ hψ)

theorem leafWithCorrection_W0_le_W1_atEveryPrime : (LcAtEveryPrime Z lam ζ a).W0 ≤ (LcAtEveryPrime Z lam ζ a).W1 := W0_le_W1 (L := LeafWithoutCorrectionAtEveryPrime Z ζ a) (leaf_admissible_atEveryPrime hd a)

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.S
