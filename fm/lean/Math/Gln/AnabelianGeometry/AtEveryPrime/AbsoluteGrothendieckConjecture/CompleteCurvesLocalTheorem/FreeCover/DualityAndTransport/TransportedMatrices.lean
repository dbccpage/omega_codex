import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.TransportedMatrices
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.TwistGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.SenMatrixOfCocycle


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)
  {D' : X1.F → Fin (M.R + 0) → padicIntMvPowerSeries p M.h}
  {U'' : padicInertiaSubgroup p → Matrix (Fin (M.R + 0)) (Fin (M.R + 0)) (padicIntMvPowerSeries p M.h)}
  (hF' : IsFoxDerivationMatrix p X1.ρ M1.V M1.V (conjTransportedActionAtEveryPrime y act act1) (transportedLatticeMap₂AtEveryPrime y) (transportedBasis₂AtEveryPrime y) Fin.elim0 D' U'')

include hF' in
theorem foxDerivation_transport_apply_atEveryPrime {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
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
      rw [y.mul _ v.2 _ w.2, hF'.1 _ (y.bij.mapsTo v.2) _ (y.bij.mapsTo w.2), transportedLatticeMap_symmetry₂_atEveryPrime y v.2]; rfl)
    (fun v w => by
      show M.D ((v : X.F) * w) r = _
      rw [hF.1 _ v.2 _ w.2]; rfl)
    (fun k => (hF'.2.2.2.1 k r).comp_continuous (continuous_symmetry_restrict₂_atEveryPrime y))
    (fun k => hF.2.2.2.1 k r)
    (fun r' => by
      show D' ((transportedBasis₂AtEveryPrime y r' : M1.V) : X1.F) r = M.D ((M.b r' : M.V) : X.F) r
      rw [hF'.2.1 r', hF.2.1 r'])
    ⟨v, hv⟩

def transportedMatrices₂AtEveryPrime (U'' : padicInertiaSubgroup p → Matrix (Fin (M.R + 0)) (Fin (M.R + 0)) (padicIntMvPowerSeries p M.h)) :
    padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h) := fun τ => U'' (inertiaConjEquiv y.σ τ)

include hF' in
theorem transportedMatrices_act_foxDerivation_eq_conj_atEveryPrime {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)} (hD : DataAtEveryPrime p M act c up U)
    {τ : padicInertiaSubgroup p} (hτ : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) {v : X.F} (hv : v ∈ M.V) :
    auxiliaryActionDatum p act (transportedMatrices₂AtEveryPrime y U'') τ (M.D v) = M.D (y.u τ * X.ρ ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ⟩ v * (y.u τ)⁻¹) := by
  have hw : y.u τ * X.ρ ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ⟩ v * (y.u τ)⁻¹ ∈ M.V :=
    M.V.mul_mem (M.V.mul_mem (twisting_element_mem_V_atEveryPrime y act act1 hτ)
      ((hD.1.2.1 ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ⟩ (mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hτ) _).mpr hv)) (M.V.inv_mem (twisting_element_mem_V_atEveryPrime y act act1 hτ))
  rw [← foxDerivation_transport_apply_atEveryPrime y act act1 hF' hD _ hw, ← rho_conj_symmetry_eq₂_atEveryPrime y act act1 hτ hv,
    hF'.2.2.2.2 ⟨inertiaConjEquiv y.σ τ, conj_mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ⟩ (conj_mem_twistImageSubgroup_atEveryPrime y act act1 hτ) _ (y.bij.mapsTo hv),
    foxDerivation_transport_apply_atEveryPrime y act act1 hF' hD _ hv]
  unfold auxiliaryActionDatum
  rw [subst_conjTransportedAction_conj_atEveryPrime y act act1 hτ]
  rfl

include hF' in
theorem transportedMatrices_act_eq_twist_sub_atEveryPrime {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)} (hD : DataAtEveryPrime p M act c up U)
    {τ : padicInertiaSubgroup p} (hτ : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) (m : Fin M.R → padicIntMvPowerSeries p M.h) :
    auxiliaryActionDatum p act (transportedMatrices₂AtEveryPrime y U'') τ m = th p (M.ab (y.u τ)) • auxiliaryActionDatum p act U τ m -
      dZ p (delAtEveryPrime p M) (auxiliaryActionDatum p act U τ m) • M.D (y.u τ) := by
  have hG := mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hτ
  have hu := twisting_element_mem_V_atEveryPrime y act act1 hτ
  have col : ∀ r, (fun i => transportedMatrices₂AtEveryPrime y U'' τ i r) = th p (M.ab (y.u τ)) • (fun i => U τ i r) -
      dZ p (delAtEveryPrime p M) (fun i => U τ i r) • M.D (y.u τ) := by
    intro r
    have hρ := (hD.1.2.1 ⟨τ, hD.1.1 hG⟩ hG _).mpr (M.b r).2
    rw [← omv_single_eq_column, ← foxDerivative_basis_atEveryPrime M act c up U hD r, transportedMatrices_act_foxDerivation_eq_conj_atEveryPrime y act act1 hF' hD hτ (M.b r).2,
      foxDerivative_conj₂_atEveryPrime M act c up U hD hu hρ, column_eq_foxDerivative_act_basis_atEveryPrime M act c up U hD hG r]
  rw [omv_eq_sum_smul_col, omv_eq_sum_smul_col, dZ_sum_smul]
  funext i
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := congrFun (col r) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this]; ring

include hF' in
theorem transportedMatrices_act_of_mem_ker_differential_atEveryPrime {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)} (hD : DataAtEveryPrime p M act c up U)
    {τ : padicInertiaSubgroup p} (hτ : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) (m : Fin M.R → padicIntMvPowerSeries p M.h) (hm : dZ p (delAtEveryPrime p M) m = 0) :
    auxiliaryActionDatum p act (transportedMatrices₂AtEveryPrime y U'') τ m = th p (M.ab (y.u τ)) • auxiliaryActionDatum p act U τ m := by
  rw [transportedMatrices_act_eq_twist_sub_atEveryPrime y act act1 hF' hD hτ m, dZ_omv_eq_act_atEveryPrime M act c up U hD (mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hτ), hm, openActionSubst_map_zero,
    zero_smul, sub_zero]

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)
  (hP : Pair p X.ρ M.V act M.ab) (hP1 : Pair p X1.ρ M1.V act1 M1.ab)
include hP hP1

theorem transport_intertwines_actions_atEveryPrime : IntertwinesAlong₂ p act act1 (inertiaConjEquiv y.σ) (latticeMapMatrix₂ p y.q) (twistDomainSubgroupAtEveryPrime y act act1) := by
  refine ⟨isOpen_twistDomainSubgroup_atEveryPrime y act act1, fun τ hτ => ⟨mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hτ, conj_mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hτ, fun a => ?_⟩⟩
  have hL : (act1 (inertiaConjEquiv y.σ τ)).toLinearMap ∘ₗ rowCombinationLinearMap (latticeMapMatrix₂ p y.q) =
      rowCombinationLinearMap (latticeMapMatrix₂ p y.q) ∘ₗ (act τ).toLinearMap := by
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    obtain ⟨v, hv, hab⟩ := hP.2.2.2.1 (Pi.single i 1)
    have hρ := (hP.2.1 ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ⟩ (mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hτ) _).mpr hv
    have hu := twisting_element_mem_V_atEveryPrime y act act1 hτ
    have he : (LinearMap.single ℚ_[p] (fun _ : Fin M.h => ℚ_[p]) i) 1 = fun k => ((M.ab v k : ℤ_[p]) : ℚ_[p]) := by
      rw [hab, coe_pi_single_one]; rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he]
    show act1 (inertiaConjEquiv y.σ τ) (vM p (latticeMapMatrix₂ p y.q) _) = vM p (latticeMapMatrix₂ p y.q) (act τ _)
    have e1 : act τ (fun k => ((M.ab v k : ℤ_[p]) : ℚ_[p])) =
        fun k => ((M.ab (X.ρ ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ⟩ v) k : ℤ_[p]) : ℚ_[p]) :=
      funext fun k => (hP.2.2.2.2 ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ⟩ (mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hτ) v hv k).symm
    rw [e1, vM_qM_padicInt_cast, vM_qM_padicInt_cast, ← y.hq v hv]
    have e2 := fun k => hP1.2.2.2.2 ⟨inertiaConjEquiv y.σ τ, conj_mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ⟩ (conj_mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hτ) _
      (y.bij.mapsTo hv) k
    rw [← funext e2, rho_conj_symmetry_eq₂_atEveryPrime y act act1 hτ hv, y.hq _ (M.V.mul_mem (M.V.mul_mem hu hρ) (M.V.inv_mem hu)),
      ab_conj_eq_of_isHom (ab := M.ab) hP.2.2.1 hu hρ]
  exact LinearMap.congr_fun hL a

end

section
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)
  {D' : X1.F → Fin (M.R + 0) → padicIntMvPowerSeries p M.h}
  {U'' : padicInertiaSubgroup p → Matrix (Fin (M.R + 0)) (Fin (M.R + 0)) (padicIntMvPowerSeries p M.h)}
  (hF' : IsFoxDerivationMatrix p X1.ρ M1.V M1.V (conjTransportedActionAtEveryPrime y act act1) (transportedLatticeMap₂AtEveryPrime y) (transportedBasis₂AtEveryPrime y) Fin.elim0 D' U'')
include hF'

theorem transport_matrix_mul_transportedMatrices_atEveryPrime {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)} (hD : DataAtEveryPrime p M act c up U)
    {c1 : Fin (M1.d + 1) → (padicRationalSpace p M1.h →+ ℂ_[p])} {up1 : Fin M1.e → (padicRationalSpace p M1.h →+ ℂ_[p])}
    {U1 : padicInertiaSubgroup p → Matrix (Fin M1.R) (Fin M1.R) (padicIntMvPowerSeries p M1.h)} (hD1 : DataAtEveryPrime p M1 act1 c1 up1 U1)
    {τ : padicInertiaSubgroup p} (hτ : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) :
    symmetryFoxMatrixAtEveryPrime M M1 y * (transportedMatrices₂AtEveryPrime y U'' τ).map (psh p (latticeMapMatrix₂ p y.q)) =
      U1 (inertiaConjEquiv y.σ τ) * (symmetryFoxMatrixAtEveryPrime M M1 y).map (openActionSubst p act1 (inertiaConjEquiv y.σ τ)) := by
  refine Matrix.ext fun i r => ?_
  have hu := twisting_element_mem_V_atEveryPrime y act act1 hτ
  have hρ := (hD.1.2.1 ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ⟩ (mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hτ) _).mpr (M.b r).2
  have hw := M.V.mul_mem (M.V.mul_mem hu hρ) (M.V.inv_mem hu)
  have col : (fun j => transportedMatrices₂AtEveryPrime y U'' τ j r) = M.D (y.u τ * X.ρ ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ⟩ (M.b r : X.F) * (y.u τ)⁻¹) := by
    rw [← transportedMatrices_act_foxDerivation_eq_conj_atEveryPrime y act act1 hF' hD hτ (M.b r).2, foxDerivative_basis_atEveryPrime M act c up U hD r, omv_single_eq_column]
  have k1 := congrFun (foxDerivative_symmetry_eq_mulVec₂_atEveryPrime M M1 y act c up U act1 c1 up1 U1 hD hD1 _ hw) i
  rw [← col, ← rho_conj_symmetry_eq₂_atEveryPrime y act act1 hτ (M.b r).2,
    hD1.2.1.2.2.2.2 ⟨inertiaConjEquiv y.σ τ, conj_mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ⟩ (conj_mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hτ) _ (y.bij.mapsTo (M.b r).2)] at k1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.map_apply]
  have k2 : ∑ j, symmetryFoxMatrixAtEveryPrime M M1 y i j * psh p (latticeMapMatrix₂ p y.q) (transportedMatrices₂AtEveryPrime y U'' τ j r) =
      (symmetryFoxMatrixAtEveryPrime M M1 y).mulVec (fun j => psh p (latticeMapMatrix₂ p y.q) (transportedMatrices₂AtEveryPrime y U'' τ j r)) i := rfl
  rw [k2, ← k1]
  rfl

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem transportedActionReduction_holds₂_atEveryPrime : TransportedActionReductionAtEveryPrime p := by
  intro _ hEqvG X X1 M M1 y act c up U act1 c1 up1 U1 hD hD1
  have h3 : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le; have h2 : 2 ≤ p := X.hyp.1.1; omega
  refine ⟨dZ_foxDerivative_eq_th_sub_one₃_atEveryPrime M act c up U hD, fun Ψ Ψ' hΨ => matrix_eq_of_mulVec_foxDerivative_eq_atEveryPrime M M1 y Ψ Ψ' hΨ (foxDerivative_basis_atEveryPrime M act c up U hD), ?_⟩
  obtain ⟨D', U'', hF', hG''⟩ := exists_isFoxDerivationMatrix_transportedBasis_atEveryPrime y act act1 hD.1 hD1.1
  have hGal : ClosedSurfaceClasses.GalQ p act (twistDomainSubgroupAtEveryPrime y act act1) (transportedMatrices₂AtEveryPrime y U'') True :=
    galois_cocycle_comp_conjugation y.σ act (conjTransportedActionAtEveryPrime y act act1) (twistDomainSubgroupAtEveryPrime y act act1) (isOpen_twistDomainSubgroup_atEveryPrime y act act1)
      (fun _ h => mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 h) (fun _ h => conj_mem_twistImageSubgroup_atEveryPrime y act act1 h) (fun _ h => matrix_conjTransportedAction_conj_atEveryPrime y act act1 h)
      U'' hG''
  have hHT := hD.2.2.1
  obtain ⟨H1, T', n1, c', hSen⟩ := exists_sen_matrix_of_cocycle_atEveryPrime h3 hHT hGal
  have hBare : ClosedSurfaceClasses.IsFreeSenModule p M.d M.e M.R act c up (transportedMatrices₂AtEveryPrime y U'') T' :=
    ⟨hHT, twistDomainSubgroupAtEveryPrime y act act1, H1, n1, c', hGal, hSen⟩
  obtain ⟨hHT1, H0', H1', n1', c1', -, hSen1⟩ := hD1.2.2
  have hinv := symmetryFoxMatrix_mul_inverse_atEveryPrime M M1 y act c up U act1 c1 up1 U1 hD hD1
  refine ⟨symmetryFoxMatrixAtEveryPrime M M1 y, inverseSymmetryFoxMatrixAtEveryPrime M M1 y, transportedMatrices₂AtEveryPrime y U'', T', twistDomainSubgroupAtEveryPrime y act act1, hinv.1, hinv.2,
    foxDerivative_symmetry_eq_mulVec₂_atEveryPrime M M1 y act c up U act1 c1 up1 U1 hD hD1, fun r => sum_symmetryFoxMatrix_mul_th_sub_one_atEveryPrime M M1 y act c up U act1 c1 up1 U1 hD hD1 r,
    hBare, isOpen_twistDomainSubgroup_atEveryPrime y act act1, fun σ hσ m => dZ_omv_eq_act_atEveryPrime M act c up U hD (mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hσ) m,
    fun σ hσ m hm => transportedMatrices_act_of_mem_ker_differential_atEveryPrime y act act1 hF' hD hσ m hm, fun t1 u1 hL => ?_⟩
  refine hEqvG h3 M.d M.e M1.d M1.e act act1 c up c1 up1 hHT hHT1 y.σ (inertiaConjEquiv y.σ) (latticeMapMatrix₂ p y.q) (twistDomainSubgroupAtEveryPrime y act act1)
    (isCj_kappa y.σ) (transport_intertwines_actions_atEveryPrime M M1 y act act1 hD.1 hD1.1) M.R M1.R (twistDomainSubgroupAtEveryPrime y act act1) H1 H0' H1' (transportedMatrices₂AtEveryPrime y U'') U1 T'
    M1.T n1 n1' c' c1' hSen hSen1 0 ((symmetryFoxMatrixAtEveryPrime M M1 y).map (iA p))
    (fun i j => AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.map_padicInt_mem_tateAlgebraEqualRadius _ (AbsoluteGrothendieck.AbelRelationTateTwists.U.levelRadius_pos₃ 0).le (AbsoluteGrothendieck.AbelRelationTateTwists.U.levelRadius_lt_one 0))
    (fun τ hτ => ?_) t1 u1 hL
  have e1 : ((symmetryFoxMatrixAtEveryPrime M M1 y).map (iA p)).map (semilinearSeriesAction₂ p act1 (inertiaConjEquiv y.σ τ)) =
      ((symmetryFoxMatrixAtEveryPrime M M1 y).map (openActionSubst p act1 (inertiaConjEquiv y.σ τ))).map (iA p) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, iA_eq_mvPowerSeries_map]
    exact AbsoluteGrothendieck.SenSplittingMarkedGroup.O.semilinearSeriesAction_map_iota act1 _ _
  rw [e1]
  unfold cocycleOverPadicComplex
  rw [iA_eq_mvPowerSeries_map, ← Matrix.map_mul, ← Matrix.map_mul,
    transport_matrix_mul_transportedMatrices_atEveryPrime y act act1 hF' hD hD1 hτ]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra

end
