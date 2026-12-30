import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.VanishingHiggsComponents
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.CocycleModuloCusps

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js Filter Topology PowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}
variable {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M.h)}
  {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
  (hP : Pair p X.P.ρ M.up.V act M.up.ab)
  (hX : IsFoxDerivationMatrix (R := M.FreeModuleRank₂) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U)
  (hB : ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p M.d M.e M.FreeModuleRank₂ act c up U M.T M.δ (M.D '' (ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x : Set X.P.F)) M.lam)
variable (z : PtAtEveryPrime M) {L : Subfield z.G.CC} {x0 : z.G.CC} {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
  (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL)) {res : isometricAutFixing A.H →* A.U} {cc : RingAut z.G.CC → X.F} (hio : A.io = z.G.io)
  (hres : GaussFieldAbelConverse.IsRes A res) (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
  (hco : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
  (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
    factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W))
variable {x : z.G.CC} (hx : ∀ σ : isometricAutFixing A.H,
    z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)))
  (eβ : beta p z.G.io z.G.θ c = z.β)
  {n : ℕ} {W : Matrix (Fin M.FreeModuleRank₂) (Fin n) (padicIntMvPowerSeries p M.h)} {La : Matrix (Fin n) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M.h)}
  {g : padicIntMvPowerSeries p M.h} (hLa : La * W = g • (1 : Matrix (Fin n) (Fin n) _)) (hg : restrictToSigmaHom₂AtEveryPrime z g ≠ 0)
  (hR : ∀ y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, ∃ k, M.D y = W *ᵥ k)

include hP hX hB hio hres hV hco hfac hx hg eβ hR in
theorem eta_eq_zero_of_higgs_components_eq_zero_atEveryPrime (hcz : ∀ j a, c j (toV p a) = form (z.c j) a)
    (hab : ∀ m : Fin M.FreeModuleRank₂ → padicIntMvPowerSeries p M.h, ∀ a, dd z.β M.δ (fun r => onZ z.G.io z.β (m r)) = es (z.β a) - 1 →
      a = ∑ r, MvPowerSeries.constantCoeff (m r) • M.δ r)
    (hdd : ∀ v ∈ M.up.V, dd z.β M.δ (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab (X.pr v))) - 1)
    {y : Fin n → z.G.CC} (hW2 : ∀ f, IsEig z.β z.T0 (y f) fun r => W.map (restrictToSigmaHom₂AtEveryPrime z) r f)
    (hW : ∀ f, dd z.β M.δ (fun r => W.map (restrictToSigmaHom₂AtEveryPrime z) r f) = 0)
    (hS : hasHiggsComponents (fun δ : z.G.De => (saturationKernelMatrix W La g).map (restrictToSigmaHom₂AtEveryPrime z) *ᵥ expTwistedFoxCocycleAtEveryPrime z cc x δ.1) fun _ => 0) :
    z.G.hy (fun δ => M.ab (cc δ.1)) = 0 := by
  have hψ : ∀ j (m : Fin M.FreeModuleRank₂ → padicIntMvPowerSeries p M.h), constantCoeffForm₂ (fun r => z.G.io (form (z.c j) (M.δ r)))
      (fun r => restrictToSigmaHom₂AtEveryPrime z (m r)) = z.G.io (form (z.c j) (∑ r, MvPowerSeries.constantCoeff (m r) • M.δ r)) :=
    fun j m => by
    simp only [constantCoeffForm_apply₂, restrictToSigmaHom_apply₂_atEveryPrime, onZ_const, form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  obtain ⟨m, u, hu⟩ := exists_eq_X_pow_mul_unit₂ hg
  have h1 : ∀ j k, z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0 := fun j k => by
    have hWa : ∀ f, constantCoeffForm₂ (fun r => z.G.io (form (z.c j) (M.δ r))) (fun r => W.map (restrictToSigmaHom₂AtEveryPrime z) r f) = 0 := fun f => by
      refine (hψ j fun r => W r f).trans ?_
      rw [← hab _ 0 (by
        rw [show z.β 0 = 0 from (pointMap_padicInt_linear (sectionBlock_beta_eq_sum_atEveryPrime z)).1, expSeries_zero₅, sub_self, ← hW f]
        simp only [Matrix.map_apply, restrictToSigmaHom_apply₂_atEveryPrime])]
      simp [form]
    obtain ⟨v, hv⟩ := constantCoeffForm_coboundary_of_higgs_eq_zero ((saturationKernelMatrix W La g).map (restrictToSigmaHom₂AtEveryPrime z)) (fun r => z.G.io (form (z.c j) (M.δ r))) m
      (fun δ _ _ => restrictToSigmaHom_fixed_atEveryPrime z δ _) (fun δ r => δ.2.2 _ (pointMap_io_mem_FF z.G _)) (fun v hv => constantCoeffForm_eq_zero_of_jet_eq_zero hW2
        (constantCoeffForm_form_theta_atEveryPrime hP hX hB z hL A hio hres hcz eβ hW2 (fun v hv => (hR v hv).elim fun k hk =>
          ⟨fun f => restrictToSigmaHom₂AtEveryPrime z (k f), by rw [map_restrictToSigmaHom_mulVec_atEveryPrime, hk]⟩) j
          (fun v hv => by rw [hψ, ← hab _ _ (hdd v hv), M.hab v hv]) hWa) hWa hu v (saturationKernelMatrix_map W La g (restrictToSigmaHom₂AtEveryPrime z) ▸ hv)) hS
    obtain ⟨v', hv'⟩ := form_sub_sum_eq_coboundary (((W71.etaExistsUnique_holds₂ p _ M.h z.G).2.1 _
      (gHom_ab_comp_cocycle_atEveryPrime GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ X M z L x0 F hL A res cc hres hV hco hfac)).1) (z.c j)
    have h2 := kummer_coefficients_unique (W71.etaExistsUnique_holds₂ p) hv' (ζ' := 0) (u' := v) (gaussField_eventually_mono (gaussField_eventually_and hv
      ⟨{x0}, finsetAlgebraicOver_singleton_generator_atEveryPrime z hL, fun δ hδ => hδ x0 (Finset.mem_singleton_self _)⟩) fun δ hδ => ⟨by simp, by
        have h3 := hδ.1
        rw [expTwistedFoxCocycleAtEveryPrime, constantCoeffForm_smul₂, eigensection_constantCoeff_es, one_mul, hψ,
          ← hab _ _ (hdd _ (markedGroupLift_mem_atEveryPrime (cocycle_mem_V_of_fixes_generator_atEveryPrime z hL A hV δ hδ.2))), pr_markedGroupLift_atEveryPrime] at h3
        simpa [toIsometricAutFixingAtEveryPrime] using h3⟩)
    exact (mul_eq_zero.1 (congrFun h2 k)).resolve_right (gaussField_theta_ne_zero₂ k)
  funext i k
  have h2 : (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) ᵥ* (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix c up).map z.G.io = 0 := by
    funext l
    refine Fin.addCases (fun j => ?_) (fun l => ?_) l
    · refine Eq.trans ?_ (h1 j k)
      rw [Matrix.vecMul, dotProduct, GF.frm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : (Pi.single i 1 : padicRationalSpace p M.h) = toV p (Pi.single i 1) := funext fun k => by
        by_cases hk : k = i
        · subst hk
          simp [toV]
        · simp [toV, hk]
      simp only [Matrix.map_apply, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.appendedLinearForms, Fin.append_left, e, hcz]
      simp [form, Pi.single_apply, apply_ite, mul_comm]
    · refine Eq.trans ?_ (weight_zero_form_eta_eq_zero₂_atEveryPrime hP hB z hL A hio hres hV hco hfac l k)
      rw [Matrix.vecMul, dotProduct, GF.frm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.map_apply, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.appendedLinearForms, Fin.append_right, mul_comm]
  have h3 := congrArg (· ᵥ* (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrixInv c up).map z.G.io) h2
  simp only [vecMul_vecMul, ← Matrix.map_mul, O.linearFormMatrix_mul_linearFormMatrixInv hB.1, zero_vecMul] at h3
  simpa using congrFun h3 i

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
