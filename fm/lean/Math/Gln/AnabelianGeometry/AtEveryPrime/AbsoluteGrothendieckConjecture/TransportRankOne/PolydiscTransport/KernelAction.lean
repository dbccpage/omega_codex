import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.KernelAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.ConjugationDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportedBasis


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)
  {D' : X1.F → Fin (M.R + 0) → padicIntMvPowerSeries p M.h}
  {U'' : padicInertiaSubgroup p → Matrix (Fin (M.R + 0)) (Fin (M.R + 0)) (padicIntMvPowerSeries p M.h)}
  (hF' : IsFoxDerivationMatrix p X1.ρ M1.V M1.V (conjugatedAction₃AtEveryPrime y act act1) (transportedLatticeMap₃AtEveryPrime y) (transportedBasis₃AtEveryPrime y) Fin.elim0 D' U'')

include hF' in
theorem transported_foxDerivation_symmetry_atEveryPrime {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)} (hD : DataAtEveryPrime p M act c up U) :
    ∀ v ∈ M.V, D' (y.φ v) = M.D v := by
  obtain ⟨hP, hF, -⟩ := hD
  have hb : IsFreeProPBasis p M.V M.R M.b := M.ex.2.1
  have hab := hP.2.2.1
  intro v hv
  funext r
  refine crossedMap_ext_of_basis (p := p) (h := M.h) hb (a := fun v : M.V => M.ab v)
    (fun v w => abelianCoords_mul hab v.2 w.2) (isLocallyConstant_toZModPow_of_isHom₂ hab)
    (E1 := fun v : M.V => D' (y.φ v) r) (E2 := fun v : M.V => M.D v r)
    (fun v w => by
      show D' (y.φ ((v : X.F) * w)) r = _
      rw [y.mul _ v.2 _ w.2, hF'.1 _ (y.bij.mapsTo v.2) _ (y.bij.mapsTo w.2), transportedLatticeMap_symmetry₃_atEveryPrime y v.2]; rfl)
    (fun v w => by
      show M.D ((v : X.F) * w) r = _
      rw [hF.1 _ v.2 _ w.2]; rfl)
    (fun k => (hF'.2.2.2.1 k r).comp_continuous (continuous_symmetry_restrict₃_atEveryPrime y))
    (fun k => hF.2.2.2.1 k r)
    (fun r' => by
      show D' ((transportedBasis₃AtEveryPrime y r' : M1.V) : X1.F) r = M.D ((M.b r' : M.V) : X.F) r
      rw [hF'.2.1 r', hF.2.1 r'])
    ⟨v, hv⟩

def transportedActionMatrixAtEveryPrime (U'' : padicInertiaSubgroup p → Matrix (Fin (M.R + 0)) (Fin (M.R + 0)) (padicIntMvPowerSeries p M.h)) :
    padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h) := fun τ => U'' (inertiaConjEquiv y.σ τ)

include hF' in
theorem omv_transported_foxDerivation_atEveryPrime {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)} (hD : DataAtEveryPrime p M act c up U)
    {τ : padicInertiaSubgroup p} (hτ : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) {v : X.F} (hv : v ∈ M.V) :
    auxiliaryActionDatum p act (transportedActionMatrixAtEveryPrime y U'') τ (M.D v) = M.D (y.u τ * X.ρ ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 hτ⟩ v * (y.u τ)⁻¹) := by
  have hw : y.u τ * X.ρ ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 hτ⟩ v * (y.u τ)⁻¹ ∈ M.V :=
    M.V.mul_mem (M.V.mul_mem (symmetry_twist_mem_atEveryPrime y act act1 hτ)
      ((hD.1.2.1 ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 hτ⟩ (mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 hτ) _).mpr hv)) (M.V.inv_mem (symmetry_twist_mem_atEveryPrime y act act1 hτ))
  rw [← transported_foxDerivation_symmetry_atEveryPrime y act act1 hF' hD _ hw, ← rho_inertiaConj_symmetry_eq_atEveryPrime y act act1 hτ hv,
    hF'.2.2.2.2 ⟨inertiaConjEquiv y.σ τ, inertiaConj_mem_H0_atEveryPrime y act act1 hτ⟩ (inertiaConj_mem_conjugatedTwistSubgroup_atEveryPrime y act act1 hτ) _ (y.bij.mapsTo hv),
    transported_foxDerivation_symmetry_atEveryPrime y act act1 hF' hD _ hv]
  unfold auxiliaryActionDatum
  rw [subst_conjugatedAction_inertiaConj_atEveryPrime y act act1 hτ]
  rfl

include hF' in
theorem omv_transportedActionMatrix_eq_atEveryPrime {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)} (hD : DataAtEveryPrime p M act c up U)
    {τ : padicInertiaSubgroup p} (hτ : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) (m : Fin M.R → padicIntMvPowerSeries p M.h) :
    auxiliaryActionDatum p act (transportedActionMatrixAtEveryPrime y U'') τ m = th p (M.ab (y.u τ)) • auxiliaryActionDatum p act U τ m -
      dZ p (delAtEveryPrime p M) (auxiliaryActionDatum p act U τ m) • M.D (y.u τ) := by
  have hG := mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 hτ
  have hu := symmetry_twist_mem_atEveryPrime y act act1 hτ
  have col : ∀ r, (fun i => transportedActionMatrixAtEveryPrime y U'' τ i r) = th p (M.ab (y.u τ)) • (fun i => U τ i r) -
      dZ p (delAtEveryPrime p M) (fun i => U τ i r) • M.D (y.u τ) := by
    intro r
    have hρ := (hD.1.2.1 ⟨τ, hD.1.1 hG⟩ hG _).mpr (M.b r).2
    rw [← omv_single_eq_column, ← foxDerivation_basis_eq_single₂_atEveryPrime M act c up U hD r, omv_transported_foxDerivation_atEveryPrime y act act1 hF' hD hτ (M.b r).2,
      foxDerivation_conj_atEveryPrime M act c up U hD hu hρ, col_eq_foxDerivation_rho_basis_atEveryPrime M act c up U hD hG r]
  rw [omv_eq_sum_smul_col, omv_eq_sum_smul_col, dZ_sum_smul]
  funext i
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := congrFun (col r) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this]; ring

include hF' in
theorem omv_transportedActionMatrix_of_ker_atEveryPrime {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)} (hD : DataAtEveryPrime p M act c up U)
    {τ : padicInertiaSubgroup p} (hτ : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) (m : Fin M.R → padicIntMvPowerSeries p M.h) (hm : dZ p (delAtEveryPrime p M) m = 0) :
    auxiliaryActionDatum p act (transportedActionMatrixAtEveryPrime y U'') τ m = th p (M.ab (y.u τ)) • auxiliaryActionDatum p act U τ m := by
  rw [omv_transportedActionMatrix_eq_atEveryPrime y act act1 hF' hD hτ m, dZ_omv_eq_atEveryPrime M act c up U hD (mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 hτ), hm, openActionSubst_map_zero,
    zero_smul, sub_zero]

end
