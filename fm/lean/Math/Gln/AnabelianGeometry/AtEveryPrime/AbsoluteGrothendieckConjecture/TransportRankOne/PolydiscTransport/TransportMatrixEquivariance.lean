import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportMatrixEquivariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.KernelAction


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)
  (hP : Pair p X.ρ M.V act M.ab) (hP1 : Pair p X1.ρ M1.V act1 M1.ab)
include hP hP1

theorem intertwines_commonTwistSubgroup_atEveryPrime : IntertwinesAlong₂ p act act1 (inertiaConjEquiv y.σ) (latticeMapMatrix₂ p y.q) (commonTwistSubgroupAtEveryPrime y act act1) := by
  refine ⟨isOpen_commonTwistSubgroup_atEveryPrime y act act1, fun τ hτ => ⟨mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 hτ, inertiaConj_mem_actionGroup_atEveryPrime y act act1 hτ, fun a => ?_⟩⟩
  have hL : (act1 (inertiaConjEquiv y.σ τ)).toLinearMap ∘ₗ rowCombinationLinearMap (latticeMapMatrix₂ p y.q) =
      rowCombinationLinearMap (latticeMapMatrix₂ p y.q) ∘ₗ (act τ).toLinearMap := by
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    obtain ⟨v, hv, hab⟩ := hP.2.2.2.1 (Pi.single i 1)
    have hρ := (hP.2.1 ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 hτ⟩ (mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 hτ) _).mpr hv
    have hu := symmetry_twist_mem_atEveryPrime y act act1 hτ
    have he : (LinearMap.single ℚ_[p] (fun _ : Fin M.h => ℚ_[p]) i) 1 = fun k => ((M.ab v k : ℤ_[p]) : ℚ_[p]) := by
      rw [hab, coe_pi_single_one]; rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he]
    show act1 (inertiaConjEquiv y.σ τ) (vM p (latticeMapMatrix₂ p y.q) _) = vM p (latticeMapMatrix₂ p y.q) (act τ _)
    have e1 : act τ (fun k => ((M.ab v k : ℤ_[p]) : ℚ_[p])) =
        fun k => ((M.ab (X.ρ ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 hτ⟩ v) k : ℤ_[p]) : ℚ_[p]) :=
      funext fun k => (hP.2.2.2.2 ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 hτ⟩ (mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 hτ) v hv k).symm
    rw [e1, vM_qM_padicInt_cast, vM_qM_padicInt_cast, ← y.hq v hv]
    have e2 := fun k => hP1.2.2.2.2 ⟨inertiaConjEquiv y.σ τ, inertiaConj_mem_H0_atEveryPrime y act act1 hτ⟩ (inertiaConj_mem_actionGroup_atEveryPrime y act act1 hτ) _
      (y.bij.mapsTo hv) k
    rw [← funext e2, rho_inertiaConj_symmetry_eq_atEveryPrime y act act1 hτ hv, y.hq _ (M.V.mul_mem (M.V.mul_mem hu hρ) (M.V.inv_mem hu)),
      ab_conj_eq_of_isHom (ab := M.ab) hP.2.2.1 hu hρ]
  exact LinearMap.congr_fun hL a

end

section
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)
  {D' : X1.F → Fin (M.R + 0) → padicIntMvPowerSeries p M.h}
  {U'' : padicInertiaSubgroup p → Matrix (Fin (M.R + 0)) (Fin (M.R + 0)) (padicIntMvPowerSeries p M.h)}
  (hF' : IsFoxDerivationMatrix p X1.ρ M1.V M1.V (conjugatedAction₃AtEveryPrime y act act1) (transportedLatticeMap₃AtEveryPrime y) (transportedBasis₃AtEveryPrime y) Fin.elim0 D' U'')
include hF'

theorem symmetryFoxMatrix_equivariant_atEveryPrime {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)} (hD : DataAtEveryPrime p M act c up U)
    {c1 : Fin (M1.d + 1) → (padicRationalSpace p M1.h →+ ℂ_[p])} {up1 : Fin M1.e → (padicRationalSpace p M1.h →+ ℂ_[p])}
    {U1 : padicInertiaSubgroup p → Matrix (Fin M1.R) (Fin M1.R) (padicIntMvPowerSeries p M1.h)} (hD1 : DataAtEveryPrime p M1 act1 c1 up1 U1)
    {τ : padicInertiaSubgroup p} (hτ : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) :
    symmetryFoxMatrix₂AtEveryPrime M M1 y * (transportedActionMatrixAtEveryPrime y U'' τ).map (psh p (latticeMapMatrix₂ p y.q)) =
      U1 (inertiaConjEquiv y.σ τ) * (symmetryFoxMatrix₂AtEveryPrime M M1 y).map (openActionSubst p act1 (inertiaConjEquiv y.σ τ)) := by
  refine Matrix.ext fun i r => ?_
  have hu := symmetry_twist_mem_atEveryPrime y act act1 hτ
  have hρ := (hD.1.2.1 ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 hτ⟩ (mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 hτ) _).mpr (M.b r).2
  have hw := M.V.mul_mem (M.V.mul_mem hu hρ) (M.V.inv_mem hu)
  have col : (fun j => transportedActionMatrixAtEveryPrime y U'' τ j r) = M.D (y.u τ * X.ρ ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 hτ⟩ (M.b r : X.F) * (y.u τ)⁻¹) := by
    rw [← omv_transported_foxDerivation_atEveryPrime y act act1 hF' hD hτ (M.b r).2, foxDerivation_basis_eq_single₂_atEveryPrime M act c up U hD r, omv_single_eq_column]
  have k1 := congrFun (foxDerivation_eq_symmetryFoxMatrix_mulVec_atEveryPrime M M1 y act c up U act1 c1 up1 U1 hD hD1 _ hw) i
  rw [← col, ← rho_inertiaConj_symmetry_eq_atEveryPrime y act act1 hτ (M.b r).2,
    hD1.2.1.2.2.2.2 ⟨inertiaConjEquiv y.σ τ, inertiaConj_mem_H0_atEveryPrime y act act1 hτ⟩ (inertiaConj_mem_actionGroup_atEveryPrime y act act1 hτ) _ (y.bij.mapsTo (M.b r).2)] at k1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.map_apply]
  have k2 : ∑ j, symmetryFoxMatrix₂AtEveryPrime M M1 y i j * psh p (latticeMapMatrix₂ p y.q) (transportedActionMatrixAtEveryPrime y U'' τ j r) =
      (symmetryFoxMatrix₂AtEveryPrime M M1 y).mulVec (fun j => psh p (latticeMapMatrix₂ p y.q) (transportedActionMatrixAtEveryPrime y U'' τ j r)) i := rfl
  rw [k2, ← k1]
  rfl

end
