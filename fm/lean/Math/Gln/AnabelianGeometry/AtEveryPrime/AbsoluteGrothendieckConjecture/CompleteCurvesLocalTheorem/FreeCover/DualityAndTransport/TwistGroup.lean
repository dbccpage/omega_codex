import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.TwistGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.TransportMatrix


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])) (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))

theorem column_eq_foxDerivative_act_basis_atEveryPrime (hD : DataAtEveryPrime p M act c up U) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (r : Fin M.R) :
    (fun i => U σ i r) = M.D (X.ρ ⟨σ, hD.1.1 hσ⟩ (M.b r : X.F)) := by
  rw [hD.2.1.2.2.2.2 ⟨σ, hD.1.1 hσ⟩ hσ _ (M.b r).2, foxDerivative_basis_atEveryPrime M act c up U hD r, omv_single_eq_column]
  rfl

theorem dZ_omv_eq_act_atEveryPrime (hD : DataAtEveryPrime p M act c up U) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (m : Fin M.R → padicIntMvPowerSeries p M.h) :
    dZ p (delAtEveryPrime p M) (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p (delAtEveryPrime p M) m) := by
  have hV : ∀ r, X.ρ ⟨σ, hD.1.1 hσ⟩ (M.b r : X.F) ∈ M.V := fun r =>
    (hD.1.2.1 ⟨σ, hD.1.1 hσ⟩ hσ _).mpr (M.b r).2
  rw [omv_eq_sum_smul_col, dZ_sum_smul]
  conv_rhs => rw [eq_sum_smul_pi_single m, dZ_sum_smul]
  rw [show ∀ g : Fin M.R → padicIntMvPowerSeries p M.h, openActionSubst p act σ (∑ r, g r) = ∑ r, openActionSubst p act σ (g r) from
    fun g => by rw [openActionSubst_eq_galoisSubstRingHom, map_sum]]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [openActionSubst_map_mul, column_eq_foxDerivative_act_basis_atEveryPrime M act c up U hD hσ, dZ_foxDerivative_eq_th_sub_one₃_atEveryPrime M act c up U hD _ (hV r),
    binomialMonomial_action_eq_openActionSubst hD.1 ⟨σ, hD.1.1 hσ⟩ hσ (M.b r).2, dZ_single_one]
  congr 1
  rw [openActionSubst_eq_galoisSubstRingHom, map_sub, map_one]; rfl

theorem foxDerivative_conj₂_atEveryPrime (hD : DataAtEveryPrime p M act c up U) {u w : X.F} (hu : u ∈ M.V) (hw : w ∈ M.V) :
    M.D (u * w * u⁻¹) = th p (M.ab u) • M.D w - dZ p (delAtEveryPrime p M) (M.D w) • M.D u := by
  have hF := hD.2.1
  have hab := hD.1.2.2.1
  have h1 : M.D (1 : X.F) = 0 := by
    have := hF.1 1 M.V.one_mem 1 M.V.one_mem
    rw [mul_one, abelianCoords_one hab, binomialMonomial_zero, one_smul] at this
    exact add_eq_left.mp this.symm
  have hi : M.D u⁻¹ = th p (-M.ab u) • (-M.D u) := by
    have e := hF.1 u hu u⁻¹ (M.V.inv_mem hu)
    rw [mul_inv_cancel, h1] at e
    have e2 : th p (-M.ab u) * th p (M.ab u) = 1 := by rw [← binomialMonomial_add, neg_add_cancel, binomialMonomial_zero]
    funext r
    have := congrFun e r
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at this ⊢
    linear_combination (-(th p (-M.ab u))) * this - M.D u⁻¹ r * e2
  rw [hF.1 _ (M.V.mul_mem hu hw) _ (M.V.inv_mem hu), hF.1 _ hu _ hw, hi,
    dZ_foxDerivative_eq_th_sub_one₃_atEveryPrime M act c up U hD w hw, abelianCoords_mul hab hu hw]
  have e2 : th p (-M.ab u) * th p (M.ab u) = 1 := by rw [← binomialMonomial_add, neg_add_cancel, binomialMonomial_zero]
  funext r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.sub_apply, binomialMonomial_add]
  linear_combination (-(th p (M.ab w) * M.D u r)) * e2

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
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)

def twistSubgroupAtEveryPrime : Subgroup (padicInertiaSubgroup p) := y.tw.choose

theorem twistSubgroup_spec_atEveryPrime : IsOpen (twistSubgroupAtEveryPrime y : Set (padicInertiaSubgroup p)) ∧ twistSubgroupAtEveryPrime y ≤ X.H0 ∧ ContinuousOn y.u (twistSubgroupAtEveryPrime y) ∧
    ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ twistSubgroupAtEveryPrime y → y.u τ ∈ M.V ∧ ∃ τ1 : X1.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = y.σ * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * y.σ⁻¹ ∧
      ∀ v ∈ M.V, X1.ρ τ1 (y.φ v) = y.φ (y.u τ * X.ρ τ v * (y.u τ)⁻¹) := y.tw.choose_spec

def twistDomainSubgroupAtEveryPrime : Subgroup (padicInertiaSubgroup p) := twistSubgroupAtEveryPrime y ⊓ act.G ⊓ act1.G.comap (inertiaConjEquiv y.σ).toMonoidHom

theorem isOpen_twistDomainSubgroup_atEveryPrime : IsOpen (twistDomainSubgroupAtEveryPrime y act act1 : Set (padicInertiaSubgroup p)) := by
  refine ((twistSubgroup_spec_atEveryPrime y).1.inter act.G_open).inter ?_
  exact isOpen_preimage_inertiaConjEquiv y.σ act1.G_open

theorem mem_twistSubgroup_of_mem_twistDomain_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) : τ ∈ twistSubgroupAtEveryPrime y := h.1.1

theorem mem_actionGroup_of_mem_twistDomain_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) : τ ∈ act.G := h.1.2

theorem conj_mem_actionGroup_of_mem_twistDomain_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) : inertiaConjEquiv y.σ τ ∈ act1.G := h.2

theorem mem_H0_of_mem_twistDomain_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) : τ ∈ X.H0 := (twistSubgroup_spec_atEveryPrime y).2.1 h.1.1

def twistImageSubgroupAtEveryPrime : Subgroup (padicInertiaSubgroup p) := (twistDomainSubgroupAtEveryPrime y act act1).map (inertiaConjEquiv y.σ).toMonoidHom

theorem mem_twistImageSubgroup_atEveryPrime {s : padicInertiaSubgroup p} : s ∈ twistImageSubgroupAtEveryPrime y act act1 ↔ (inertiaConjEquiv y.σ).symm s ∈ twistDomainSubgroupAtEveryPrime y act act1 :=
  Subgroup.mem_map_equiv

theorem isOpen_twistImageSubgroup_atEveryPrime : IsOpen (twistImageSubgroupAtEveryPrime y act act1 : Set (padicInertiaSubgroup p)) := by
  have e : (twistImageSubgroupAtEveryPrime y act act1 : Set (padicInertiaSubgroup p)) = inertiaConjEquiv y.σ '' (twistDomainSubgroupAtEveryPrime y act act1 : Set (padicInertiaSubgroup p)) := by
    ext s; exact Subgroup.mem_map
  rw [e]; exact isOpen_image_inertiaConjEquiv y.σ (isOpen_twistDomainSubgroup_atEveryPrime y act act1)

def conjTransportedActionAtEveryPrime : OpenInertiaAction p M.h where
  G := twistImageSubgroupAtEveryPrime y act act1
  G_open := isOpen_twistImageSubgroup_atEveryPrime y act act1
  hom := act.hom.comp ((((inertiaConjEquiv y.σ).symm.toMonoidHom).comp (twistImageSubgroupAtEveryPrime y act act1).subtype).codRestrict act.G
    fun s => mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 ((mem_twistImageSubgroup_atEveryPrime y act act1).mp s.2))

theorem conj_mem_twistImageSubgroup_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) : inertiaConjEquiv y.σ τ ∈ twistImageSubgroupAtEveryPrime y act act1 :=
  (mem_twistImageSubgroup_atEveryPrime y act act1).mpr (by rwa [MulEquiv.symm_apply_apply])

theorem conjTransportedAction_conj_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) : conjTransportedActionAtEveryPrime y act act1 (inertiaConjEquiv y.σ τ) = act τ := by
  show OpenInertiaAction.fn _ _ = OpenInertiaAction.fn _ _
  unfold OpenInertiaAction.fn
  rw [dif_pos (show inertiaConjEquiv y.σ τ ∈ (conjTransportedActionAtEveryPrime y act act1).G from conj_mem_twistImageSubgroup_atEveryPrime y act act1 h), dif_pos (mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 h)]
  show act.hom _ = act.hom _
  congr 1
  exact Subtype.ext ((inertiaConjEquiv y.σ).symm_apply_apply τ)

theorem matrix_conjTransportedAction_conj_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) :
    openActionMatrixEntry p (conjTransportedActionAtEveryPrime y act act1) (inertiaConjEquiv y.σ τ) = openActionMatrixEntry p act τ := by
  funext i j; unfold openActionMatrixEntry; rw [conjTransportedAction_conj_atEveryPrime y act act1 h]

theorem subst_conjTransportedAction_conj_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) :
    openActionSubst p (conjTransportedActionAtEveryPrime y act act1) (inertiaConjEquiv y.σ τ) = openActionSubst p act τ := by
  funext f; unfold openActionSubst; rw [matrix_conjTransportedAction_conj_atEveryPrime y act act1 h]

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
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)

theorem exists_twist_of_mem_twistDomain_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) : y.u τ ∈ M.V ∧ ∃ τ1 : X1.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = y.σ * (τ : padicAbsGaloisGroup p) * y.σ⁻¹ ∧
      ∀ v ∈ M.V, X1.ρ τ1 (y.φ v) = y.φ (y.u τ * X.ρ ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 h⟩ v * (y.u τ)⁻¹) :=
  (twistSubgroup_spec_atEveryPrime y).2.2.2 ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 h⟩ (mem_twistSubgroup_of_mem_twistDomain_atEveryPrime y act act1 h)

theorem conj_mem_H0_of_mem_twistDomain_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) : inertiaConjEquiv y.σ τ ∈ X1.H0 := by
  obtain ⟨-, τ1, e, -⟩ := exists_twist_of_mem_twistDomain_atEveryPrime y act act1 h
  have : (τ1 : padicInertiaSubgroup p) = inertiaConjEquiv y.σ τ := Subtype.ext (by rw [e, κ_coe])
  rw [← this]; exact τ1.2

theorem twisting_element_mem_V_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) : y.u τ ∈ M.V := (exists_twist_of_mem_twistDomain_atEveryPrime y act act1 h).1

theorem rho_conj_symmetry_eq₂_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) {v : X.F} (hv : v ∈ M.V) :
    X1.ρ ⟨inertiaConjEquiv y.σ τ, conj_mem_H0_of_mem_twistDomain_atEveryPrime y act act1 h⟩ (y.φ v) =
      y.φ (y.u τ * X.ρ ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 h⟩ v * (y.u τ)⁻¹) := by
  obtain ⟨-, τ1, e, hρ⟩ := exists_twist_of_mem_twistDomain_atEveryPrime y act act1 h
  have : τ1 = ⟨inertiaConjEquiv y.σ τ, conj_mem_H0_of_mem_twistDomain_atEveryPrime y act act1 h⟩ := Subtype.ext (Subtype.ext (by rw [e, κ_coe]))
  rw [← this]; exact hρ v hv

def transportedLatticeMap₂AtEveryPrime : X1.F → Fin M.h → ℤ_[p] := fun w => y.q.symm (M1.ab w)

theorem transportedLatticeMap_symmetry₂_atEveryPrime {v : X.F} (hv : v ∈ M.V) : transportedLatticeMap₂AtEveryPrime y (y.φ v) = M.ab v := by
  rw [transportedLatticeMap₂AtEveryPrime, y.hq v hv, LinearEquiv.symm_apply_apply]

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
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)

theorem eq_conj_symm_of_mem_twistImage_atEveryPrime {s : X1.H0} (hs : (s : padicInertiaSubgroup p) ∈ twistImageSubgroupAtEveryPrime y act act1) :
    s = ⟨inertiaConjEquiv y.σ ((inertiaConjEquiv y.σ).symm s), conj_mem_H0_of_mem_twistDomain_atEveryPrime y act act1 ((mem_twistImageSubgroup_atEveryPrime y act act1).mp hs)⟩ :=
  Subtype.ext (MulEquiv.apply_symm_apply _ _).symm
variable (hP : Pair p X.ρ M.V act M.ab)
include hP

theorem rho_conj_mem_V_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ twistDomainSubgroupAtEveryPrime y act act1) {w : X1.F} (hw : w ∈ M1.V) :
    X1.ρ ⟨inertiaConjEquiv y.σ τ, conj_mem_H0_of_mem_twistDomain_atEveryPrime y act act1 h⟩ w ∈ M1.V := by
  rw [← apply_symmetryInverse_atEveryPrime y hw, rho_conj_symmetry_eq₂_atEveryPrime y act act1 h (symmetryInverse_mem₂_atEveryPrime y hw)]
  refine y.bij.mapsTo (M.V.mul_mem (M.V.mul_mem (twisting_element_mem_V_atEveryPrime y act act1 h) ?_) (M.V.inv_mem (twisting_element_mem_V_atEveryPrime y act act1 h)))
  exact (hP.2.1 ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 h⟩ (mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 h) _).mpr (symmetryInverse_mem₂_atEveryPrime y hw)

theorem keeps_conjTransportedAction_atEveryPrime : actionPreservesSubgroup p X1.ρ (conjTransportedActionAtEveryPrime y act act1).G M1.V := by
  intro s hs w
  have hτ := (mem_twistImageSubgroup_atEveryPrime y act act1).mp hs
  constructor
  · intro hw
    have hτi : ((inertiaConjEquiv y.σ).symm s)⁻¹ ∈ twistDomainSubgroupAtEveryPrime y act act1 := (twistDomainSubgroupAtEveryPrime y act act1).inv_mem hτ
    have k := rho_conj_mem_V_atEveryPrime y act act1 hP hτi hw
    have e : (⟨inertiaConjEquiv y.σ ((inertiaConjEquiv y.σ).symm s)⁻¹, conj_mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτi⟩ : X1.H0) = s⁻¹ :=
      Subtype.ext (by
        show inertiaConjEquiv y.σ ((inertiaConjEquiv y.σ).symm s)⁻¹ = (s : padicInertiaSubgroup p)⁻¹
        rw [map_inv, MulEquiv.apply_symm_apply])
    rw [e, map_inv] at k
    have e2 : (X1.ρ s)⁻¹ (X1.ρ s w) = w := (X1.ρ s).symm_apply_apply w
    rwa [e2] at k
  · intro hw
    rw [eq_conj_symm_of_mem_twistImage_atEveryPrime y act act1 hs]
    exact rho_conj_mem_V_atEveryPrime y act act1 hP hτ hw

theorem pair_transported_action_atEveryPrime (hP1 : Pair p X1.ρ M1.V act1 M1.ab) :
    Pair p X1.ρ M1.V (conjTransportedActionAtEveryPrime y act act1) (transportedLatticeMap₂AtEveryPrime y) := by
  refine ⟨fun s hs => ?_, keeps_conjTransportedAction_atEveryPrime y act act1 hP, fun i => ⟨?_, fun a ha b hb => ?_⟩, fun a => ?_, ?_⟩
  · have hτ := (mem_twistImageSubgroup_atEveryPrime y act act1).mp hs
    have := conj_mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ
    rwa [MulEquiv.apply_symm_apply] at this
  · have hc : ContinuousOn M1.ab M1.V := continuousOn_pi.mpr fun j => (hP1.2.2.1 j).1
    exact ((continuous_apply i).comp (continuous_padicInt_linearEquiv y.q.symm)).comp_continuousOn hc
  · show y.q.symm (M1.ab (a * b)) i = y.q.symm (M1.ab a) i + y.q.symm (M1.ab b) i
    rw [abelianCoords_mul hP1.2.2.1 ha hb, map_add]; rfl
  · obtain ⟨v, hv, e⟩ := hP.2.2.2.1 a
    exact ⟨y.φ v, y.bij.mapsTo hv, by rw [transportedLatticeMap_symmetry₂_atEveryPrime y hv, e]⟩
  · intro s hs w hw i
    have hτ := (mem_twistImageSubgroup_atEveryPrime y act act1).mp hs
    set τ := (inertiaConjEquiv y.σ).symm s
    rw [eq_conj_symm_of_mem_twistImage_atEveryPrime y act act1 hs]
    show _ = conjTransportedActionAtEveryPrime y act act1 (inertiaConjEquiv y.σ τ) _ i
    rw [conjTransportedAction_conj_atEveryPrime y act act1 hτ, ← apply_symmetryInverse_atEveryPrime y hw, rho_conj_symmetry_eq₂_atEveryPrime y act act1 hτ (symmetryInverse_mem₂_atEveryPrime y hw)]
    have hv := symmetryInverse_mem₂_atEveryPrime y hw
    have hρ := (hP.2.1 ⟨τ, mem_H0_of_mem_twistDomain_atEveryPrime y act act1 hτ⟩ (mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hτ) _).mpr hv
    rw [transportedLatticeMap_symmetry₂_atEveryPrime y (M.V.mul_mem (M.V.mul_mem (twisting_element_mem_V_atEveryPrime y act act1 hτ) hρ) (M.V.inv_mem (twisting_element_mem_V_atEveryPrime y act act1 hτ))),
      ab_conj_eq_of_isHom (ab := M.ab) hP.2.2.1 (twisting_element_mem_V_atEveryPrime y act act1 hτ) hρ, hP.2.2.2.2 _ (mem_actionGroup_of_mem_twistDomain_atEveryPrime y act act1 hτ) _ hv]
    simp only [transportedLatticeMap_symmetry₂_atEveryPrime y hv]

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
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1)

def transportedBasis₂AtEveryPrime : Fin M.R → M1.V := fun r => ⟨y.φ (M.b r), y.bij.mapsTo (M.b r).2⟩

theorem transport_map_one_atEveryPrime : y.φ 1 = 1 := by
  have := y.mul 1 M.V.one_mem 1 M.V.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.mp this.symm)

def transportHom₂AtEveryPrime : M.V →* M1.V where
  toFun v := ⟨y.φ v, y.bij.mapsTo v.2⟩
  map_one' := Subtype.ext (transport_map_one_atEveryPrime y)
  map_mul' v w := Subtype.ext (y.mul _ v.2 _ w.2)

theorem transport_inverse_map_one_atEveryPrime : symmetryInverse₂AtEveryPrime y 1 = 1 := by
  rw [← transport_map_one_atEveryPrime y, symmetryInverse_apply_atEveryPrime y M.V.one_mem]

def transportInvHomAtEveryPrime : M1.V →* M.V where
  toFun w := ⟨symmetryInverse₂AtEveryPrime y w, symmetryInverse_mem₂_atEveryPrime y w.2⟩
  map_one' := Subtype.ext (transport_inverse_map_one_atEveryPrime y)
  map_mul' v w := Subtype.ext (symmetryInverse_mul₂_atEveryPrime y v.2 w.2)

theorem isFreeProPBasis_transportedBasis₂_atEveryPrime : IsFreeProPBasis p M1.V M.R (transportedBasis₂AtEveryPrime y) := by
  intro P _ _ hPg a
  obtain ⟨g, ⟨hgl, hgb⟩, hgu⟩ := M.ex.2.1 P hPg a
  refine ⟨g.comp (transportInvHomAtEveryPrime y), ⟨hgl.comp_continuous (continuous_symmetryInverse₂_atEveryPrime y), fun i => ?_⟩, ?_⟩
  · show g ⟨symmetryInverse₂AtEveryPrime y (y.φ (M.b i)), _⟩ = a i
    rw [← hgb i]; congr 1; exact Subtype.ext (symmetryInverse_apply_atEveryPrime y (M.b i).2)
  · rintro f ⟨hfl, hfb⟩
    have e := hgu (f.comp (transportHom₂AtEveryPrime y)) ⟨hfl.comp_continuous (continuous_symmetry_restrict₂_atEveryPrime y), fun i => hfb i⟩
    ext w
    show f w = g ⟨symmetryInverse₂AtEveryPrime y w, _⟩
    rw [← e]
    show f w = f ⟨y.φ (symmetryInverse₂AtEveryPrime y w), _⟩
    congr 1; exact Subtype.ext (apply_symmetryInverse_atEveryPrime y w.2).symm
variable (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)

theorem exists_isFoxDerivationMatrix_transportedBasis_atEveryPrime (hP : Pair p X.ρ M.V act M.ab) (hP1 : Pair p X1.ρ M1.V act1 M1.ab) :
    ∃ (D : X1.F → Fin (M.R + 0) → padicIntMvPowerSeries p M.h)
      (U : padicInertiaSubgroup p → Matrix (Fin (M.R + 0)) (Fin (M.R + 0)) (padicIntMvPowerSeries p M.h)),
      IsFoxDerivationMatrix p X1.ρ M1.V M1.V (conjTransportedActionAtEveryPrime y act act1) (transportedLatticeMap₂AtEveryPrime y) (transportedBasis₂AtEveryPrime y) Fin.elim0 D U ∧
        IsContinuousMatrixCocycle p (conjTransportedActionAtEveryPrime y act act1) U :=
  foxDerivationExists_holds p X1.H0 X1.F X1.ρ X1.hyp.1.2.2.1 X1.hyp.1.2.2.2.2.1 M1.V M1.V M1.ex.1 M.R 0 (transportedBasis₂AtEveryPrime y) Fin.elim0
    ⟨le_rfl, isFreeProPBasis_transportedBasis₂_atEveryPrime y, fun k => k.elim0, fun _ hy hny => (hny hy).elim⟩ M.h (conjTransportedActionAtEveryPrime y act act1) (transportedLatticeMap₂AtEveryPrime y)
    (pair_transported_action_atEveryPrime y act act1 hP hP1) (keeps_conjTransportedAction_atEveryPrime y act act1 hP)

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra

end
