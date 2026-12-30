import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Functoriality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.RankAdditivity

set_option linter.unusedSimpArgs false
namespace AbsoluteGrothendieck.WeightTowerSplitting.Pt
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pt_psh_one {h : ℕ} (f : padicComplexPowerSeries p h) :
    OpenSubgroupModule.psh p (1 : padicAbsGaloisGroup p) (1 : Matrix (Fin h) (Fin h) ℤ_[p]) f = f := by
  unfold OpenSubgroupModule.psh
  have e2 : (fun I => (1 : padicAbsGaloisGroup p) • MvPowerSeries.coeff I f : padicComplexPowerSeries p h) = f :=
    funext fun I => (one_smul _ _).trans rfl
  rw [e2]
  have e : (fun i : Fin h => zA p (th p ((1 : Matrix (Fin h) (Fin h) ℤ_[p]) i) - 1)) = MvPowerSeries.X := by
    funext i
    have e1 : (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i = Pi.single i 1 := by
      funext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e1, ap_th_grp, (DeterminantFactorization.w64_GR p h).2.2.2.1]
    simp
  rw [e, MvPowerSeries.subst_self]
  rfl

theorem omv_single_eq_mulVec_single (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (σ : padicInertiaSubgroup p) (r : Fin A.R) : auxiliaryActionDatum p act U σ (Pi.single r 1) = U σ *ᵥ Pi.single r 1 := by
  unfold auxiliaryActionDatum
  congr 1
  funext s
  have hR := ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 A.h A.h (Matrix.of fun i j => openActionMatrixEntry p act σ i j)).1
  obtain ⟨Rm, hRm⟩ := hR
  have e0 : ∀ f, openActionSubst p act σ f = Rm f := fun f => (hRm f).symm
  by_cases e : s = r
  · subst e; simp [e0]
  · simp [Pi.single_apply, e, e0]

theorem pt_d_single (A : ChainFormData p) (r : Fin A.R) : A.d (Pi.single r 1) = th p (A.δ r) - 1 := by
  simp [ChainFormData.d, L0.dZ, Pi.single_apply]

theorem pt_c3 (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (hA : A.Act0 act U N T) :
    ∀ r, ∑ l, T l r * zA p (th p (A.δ l) - 1) = LogarithmicVectorField p N (zA p (th p (A.δ r) - 1)) := by
  intro r
  have hS := hA.1
  have hS1 := AbsoluteGrothendieck.OpenSubgroupModule.Sen.sen_trivial_module hS.1 (h := A.h)
  let J : Matrix (Fin 1) (Fin A.R) (padicIntMvPowerSeries p A.h) := Matrix.of fun _ l => th p (A.δ l) - 1
  have key := (AbsoluteGrothendieck.OpenSubgroupModule.Sen.sen_functoriality p A.h A.R A.h 1 act act N N U _ T 0 hS hS1 1 (1 : Matrix (Fin A.h) (Fin A.h) ℤ_[p]) J act.G act.G_open (fun τ hτ => ?_)).2
  · have := congrFun (congrFun key 0) r
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_mul, add_zero, J, Matrix.of_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show OpenSubgroupModule.psh p ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (1 : Matrix (Fin A.h) (Fin A.h) ℤ_[p]) (T l r) = T l r from
      pt_psh_one _]
    exact mul_comm _ _
  · have e1 : (1 : padicInertiaSubgroup p) * τ * (1 : padicInertiaSubgroup p)⁻¹ = τ := by simp
    rw [e1]
    refine ⟨fun i => ?_, ?_⟩
    · funext j
      simp [acZ, Finset.sum_apply, Pi.smul_apply, Matrix.one_apply]
    · have eP : ((U τ).map (zA p)).map (OpenSubgroupModule.psh p ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (1 : Matrix (Fin A.h) (Fin A.h) ℤ_[p])) =
          (U τ).map (zA p) :=
        Matrix.ext fun i l => pt_psh_one _
      rw [eP, Matrix.one_mul, ← Matrix.map_mul]
      congr 1
      refine Matrix.ext fun i l => ?_
      have hd := hA.2.1 τ hτ (Pi.single l 1)
      rw [omv_single_eq_mulVec_single, pt_d_single] at hd
      have hcol : U τ *ᵥ Pi.single l 1 = fun s => U τ s l := by
        funext s; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol] at hd
      simp only [Matrix.mul_apply, Matrix.map_apply, J, Matrix.of_apply]
      rw [← hd]
      simp only [ChainFormData.d, L0.dZ]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _

theorem pt_c4 (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (hA : A.Act0 act U N T) :
    OpenSubgroupModule.SenOperatorOnVectors p N T (fun r => zA p (A.ρ r)) = fun r => zA p (A.ρ r) := by
  have h := AbsoluteGrothendieck.OpenSubgroupModule.Sen.senOperator_eigenvector_of_group hA.1 0 act.G_open (v := fun r => zA p (A.ρ r))
    (fun i => (AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf.zA_mem_H (A.ρ i)) _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ 0)) 1 (fun σ hσ => by
      have e := hA.2.2.1 σ hσ
      funext i
      have := congrArg (fun v => zA p (v i)) e
      simp only [auxiliaryActionDatum, Pi.smul_apply, smul_eq_mul, map_mul, MvPowerSeries.map_C] at this
      rw [RingHom.map_mulVec] at this
      have e2 : (fun r => semilinearSeriesAction₂ p act σ (zA p (A.ρ r))) = (zA p) ∘ fun r => openActionSubst p act σ (A.ρ r) :=
        funext fun r => (AbsoluteGrothendieck.W71.Ch.map_substAction_eq_inertiaAction_map act σ (A.ρ r)).symm
      simp only [semilinearVectorAction₂]
      rw [e2, zpow_one]
      exact this)
  rw [h]
  funext i
  simp

end
end AbsoluteGrothendieck.WeightTowerSplitting.Pt
