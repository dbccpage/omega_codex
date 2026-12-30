import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.SolutionAndEigensection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.EquationModuloSubmodule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.HiggsComponents

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X}

def markedGroupLift (X : Ctx p) (y : X.F) : X.P.F := Function.surjInv X.pr_surjective₅ y

theorem pr_markedGroupLift (y : X.F) : X.pr (markedGroupLift X y) = y := Function.surjInv_eq X.pr_surjective₅ y

theorem markedGroupLift_mem {y : X.F} (hy : y ∈ M.V) : markedGroupLift X y ∈ M.up.V := (M.hV _).2 (by rwa [pr_markedGroupLift])

theorem ab_markedGroupLift {y : X.F} (hy : y ∈ M.V) : M.up.ab (markedGroupLift X y) = M.ab y := by
  rw [M.hab _ (markedGroupLift_mem hy), pr_markedGroupLift]

variable {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M.h)}
  (hP : Pair p X.P.ρ M.up.V act M.up.ab)
  (hX : IsFoxDerivationMatrix (R := M.FreeModuleRank₂) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U)
  {Q : Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M.h)} (hQ : ∀ y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, Q *ᵥ M.D y = 0)

include hX in
theorem foxDerivative_mul_marked {v y : X.P.F} (hv : v ∈ M.up.V) (hy : y ∈ M.up.V) :
    M.D (v * y) = M.D v + th p (M.up.ab v) • M.D y := hX.1 v hv y hy

include hX hQ in
theorem mulVec_foxDerivative_eq_of_pr_eq {v v' : X.P.F} (hv : v ∈ M.up.V) (e : X.pr v = X.pr v') : Q *ᵥ M.D v' = Q *ᵥ M.D v := by
  have h1 : v⁻¹ * v' ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x := (X.pr_ker _).1 (by rw [map_mul, map_inv, e, inv_mul_cancel])
  conv_lhs => rw [← mul_inv_cancel_left v v', foxDerivative_mul_marked hX hv (M.up.cap.1 h1), mulVec_add, mulVec_smul, hQ _ h1,
    smul_zero, add_zero]

include hX hQ in
theorem mulVec_foxDerivative_lift_mul {y y' : X.F} (hy : y ∈ M.V) (hy' : y' ∈ M.V) : Q *ᵥ M.D (markedGroupLift X (y * y')) =
    Q *ᵥ M.D (markedGroupLift X y) + th p (M.ab y) • Q *ᵥ M.D (markedGroupLift X y') := by
  rw [mulVec_foxDerivative_eq_of_pr_eq hX hQ (M.up.V.mul_mem (markedGroupLift_mem hy) (markedGroupLift_mem hy')) (v' := markedGroupLift X (y * y'))
    (by simp only [map_mul, pr_markedGroupLift]), foxDerivative_mul_marked hX (markedGroupLift_mem hy) (markedGroupLift_mem hy'), mulVec_add, mulVec_smul,
    ab_markedGroupLift hy]

include hP hX hQ in
theorem mulVec_foxDerivative_lift_act (σ : X.H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) {y : X.F} (hy : y ∈ M.V) :
    Q *ᵥ M.D (markedGroupLift X (X.ρ σ y)) = Q *ᵥ auxiliaryActionDatum p act U σ (M.D (markedGroupLift X y)) := by
  rw [mulVec_foxDerivative_eq_of_pr_eq hX hQ ((hP.2.1 ⟨σ, hP.1 hσ⟩ hσ _).2 (markedGroupLift_mem hy)) (v' := markedGroupLift X (X.ρ σ y))
    (by rw [X.pr_eq ⟨σ, hP.1 hσ⟩ σ rfl, pr_markedGroupLift, pr_markedGroupLift])]
  exact congrArg _ (hX.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ _ (markedGroupLift_mem hy))

include hP hX hQ in
theorem exists_open_mulVec_foxDerivative_lift_mem_pow (k : ℕ) : ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧
    ∀ y ∈ W, ∀ i, (Q *ᵥ M.D (markedGroupLift X y)) i ∈ padicSeriesMaximalIdeal p M.h ^ k := by
  have D1 : M.D 1 = 0 := by
    have h0 := foxDerivative_mul_marked hX M.up.V.one_mem M.up.V.one_mem
    rw [mul_one, OpenGroupFoxCalculus.abelianCoords_one hP.2.2.1, OpenGroupFoxCalculus.binomialMonomial_zero, one_smul] at h0
    exact add_eq_left.mp h0.symm
  obtain ⟨W, W1, W2⟩ := open_D M.up.ex.1 hX.1 D1 k (hX.2.2.2.1 k)
  refine ⟨(W ⊓ M.up.V).map X.pr, ?_, ?_⟩
  · rw [← (isQuotientMap_pr₃ X).isOpen_preimage]
    exact Subgroup.isOpen_mono (Subgroup.le_comap_map X.pr (W ⊓ M.up.V)) (W1.inter M.up.ex.1)
  · rintro _ ⟨v, hv, rfl⟩ i
    rw [mulVec_foxDerivative_eq_of_pr_eq hX hQ hv.2 (pr_markedGroupLift _).symm]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (W2 v hv.1 j)

def restrictToSigmaHom₂ (z : Pt M) : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC :=
  (restrictionToSigmaHom z.G.io z.β).comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))

theorem restrictToSigmaHom_apply₂ (z : Pt M) (f : padicIntMvPowerSeries p M.h) : restrictToSigmaHom₂ z f = onZ z.G.io z.β f := restrictionToSigmaHom_apply _ _ _

theorem restrictToSigmaHom_fixed (z : Pt M) (δ : z.G.De) (f : padicIntMvPowerSeries p M.h) : mapSeriesCoeffs δ (restrictToSigmaHom₂ z f) = restrictToSigmaHom₂ z f := by
  rw [restrictToSigmaHom_apply₂]
  exact onS_fix (sectionBlock_beta_mem_FF₂ z) δ _

theorem map_restrictToSigmaHom_mulVec (z : Pt M) {m n : ℕ} (N : Matrix (Fin m) (Fin n) (padicIntMvPowerSeries p M.h)) (v : Fin n → padicIntMvPowerSeries p M.h) :
    (N.map (restrictToSigmaHom₂ z) *ᵥ fun r => restrictToSigmaHom₂ z (v r)) = fun r => restrictToSigmaHom₂ z ((N *ᵥ v) r) :=
  funext fun r => (RingHom.map_mulVec _ _ _ r).symm

theorem sectionBlock_beta_eq_sum (z : Pt M) (a : M.B) : z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1) := by
  simp only [ClosedSurfaceClasses.L0.Pt.β, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form_eq_sum_form_single, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

theorem restrictToSigmaHom_th₂ (z : Pt M) (a : M.B) : restrictToSigmaHom₂ z (th p a) = es (z.β a) := by
  rw [restrictToSigmaHom_apply₂]
  exact (W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (sectionBlock_beta_eq_sum z)).2.2.2.2.2.2.2.2.1 a

theorem hol_restrictToSigmaHom₂ (z : Pt M) (f : padicIntMvPowerSeries p M.h) : Hol z.β (restrictToSigmaHom₂ z f) := by
  rw [restrictToSigmaHom_apply₂]
  refine ((W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (sectionBlock_beta_eq_sum z)).2.2.2.2.2.2.2.2.2 _ fun r hr => ?_).1
  exact AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f (le_trans (by positivity) hr.1) hr.2.1

theorem restrictToSigmaHom_act (z : Pt M) {c up} (hHT : openActionHodgeTateData p M.d M.e act c up) (eβ : beta p z.G.io z.G.θ c = z.β)
    {σ : RingAut z.G.CC} {u : padicInertiaSubgroup p} (hu : u ∈ act.G) (hov : z.G.IsIsometricAutomorphismOver σ u) (f : padicIntMvPowerSeries p M.h) :
    rescaleMapHom σ (z.G.io (chi p u)) (restrictToSigmaHom₂ z f) = restrictToSigmaHom₂ z (openActionSubst p act u f) := by
  have hact := W71.restrictionEquivariance_holds p M.d M.e act c up hHT z.G.CC z.G.io z.G.θ σ _ hu hov.2.1 hov.2.2
  rw [eβ] at hact
  rw [restrictToSigmaHom_apply₂, restrictToSigmaHom_apply₂, onZ, onZ, map_substAction_eq_inertiaAction_map]
  exact hact _

theorem sectionGaloisAction_restrictToSigmaHom (z : Pt M) {c up} (hHT : openActionHodgeTateData p M.d M.e act c up) (eβ : beta p z.G.io z.G.θ c = z.β)
    {σ : RingAut z.G.CC} {u : padicInertiaSubgroup p} (hu : u ∈ act.G) (hov : z.G.IsIsometricAutomorphismOver σ u) (v : Fin M.FreeModuleRank₂ → padicIntMvPowerSeries p M.h) :
    sectionGaloisAction₂ z.G z.β (U u) σ u (fun r => restrictToSigmaHom₂ z (v r)) =
      fun r => restrictToSigmaHom₂ z (auxiliaryActionDatum p act U u v r) := by
  funext r
  simp only [sectionGaloisAction₂, semilinearMatrixAction₃, restrictToSigmaHom_act z hHT eβ hu hov, auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul, ← restrictToSigmaHom_apply₂]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
