import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.WeightZero
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.EvaluationRules
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.WeightOneKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements


namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem foxDerivative_weightZero_of_weightOne_vanish_atEveryPrime (hS : TorsionTranslationRingHom p) (hJZ : SenMatrixOnTorsionFibreAtEveryPrime p) (hp3 : 2 ≤ p) {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (y : X.F)
    (hy : ∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∃ hy : y ∈ W, ∀ φ ∈ HomsOfWeight₂ p X.ρ W 1, φ ⟨y, hy⟩ = 0) :
    HasWeightZeroValues p M.T (M.D y) := by
  intro ζ hζ
  obtain ⟨-, -, act, c, up, U, hP, hF, hB⟩ := M.ex
  obtain ⟨⟨H, v, w, hH, hv⟩, -⟩ := hJZ hp3 M.d M.e M.R act c up U M.T hB ζ hζ
  obtain ⟨-, H0', H1, n1, c', hG, -⟩ := hB
  obtain ⟨H2, hH2, hyp174, hfix⟩ := AbsoluteGrothendieck.TransportRankOne.Fl.exists_isOpen_evZ_inertiaAction_eq_smul hS hG hζ
  obtain ⟨n, hn⟩ := id hζ
  let e : X.F → Fin M.R → ℂ_[p] := fun u r => evZ p ζ (iA p (M.D u r))
  have hadd : ∀ u ∈ abModPowKernel₃AtEveryPrime M n, ∀ u' ∈ abModPowKernel₃AtEveryPrime M n, e (u * u') = e u + e u' := by
    intro u hu u' hu'
    funext r
    show evZ p ζ (iA p (M.D (u * u') r)) = evZ p ζ (iA p (M.D u r)) + evZ p ζ (iA p (M.D u' r))
    rw [hF.1 u hu.1 u' hu'.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, evZ_iA_add hS hζ, evZ_iA_mul hS hζ,
      evZ_iA_th_eq_one_of_toZModPow_eq_zero hn _ hu.2, one_mul]
  have hcont : ∀ r, ContinuousOn (fun t => e t r) (abModPowKernel₃AtEveryPrime M n : Set X.F) := by
    intro r
    have hc : ∀ I, ContinuousOn (fun t => coeff I (M.D t r)) (abModPowKernel₃AtEveryPrime M n : Set X.F) := fun I =>
      (continuousOn_iff_continuous_domRestrict.2
        (continuous_coeff_of_locallyConstant_mod_pow (fun y : M.V => M.D y r) (fun k => hF.2.2.2.1 k r) I)).mono (modPowerKernel_le_atEveryPrime M n)
    have h6 := ((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds_atEveryPrime (p := p) M.h).2.2 n ζ hn).2.2.2.2.2 X.F (abModPowKernel₃AtEveryPrime M n : Set X.F)
      (fun t => M.D t r) hc
    exact h6.congr fun t _ => evZ_iA_eq_ev ζ (M.D t r)
  have hgal : ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ u ∈ M.V, e (X.ρ σ u) = fib p U ζ σ (e u) := by
    intro σ hσ u hu
    have hσG : (σ : padicInertiaSubgroup p) ∈ act.G := hG.1.2 (hyp174 hσ)
    funext r
    show evZ p ζ (iA p (M.D (X.ρ σ u) r)) = _
    rw [hF.2.2.2.2 σ hσG u hu]
    simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, fib, Matrix.map_apply]
    rw [evZ_iA_sum hS hζ]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [evZ_iA_mul hS hζ, ← AbsoluteGrothendieck.TransportRankOne.Fl.polydiscAction_iA (act := act), hfix σ hσ _ ((hS _).1 _)]
  have hHw : ∀ l, w l = 1 → (fun u : abModPowKernel₃AtEveryPrime M n => v.equivFun (e u) l) ∈ HomsOfWeight₂ p X.ρ (abModPowKernel₃AtEveryPrime M n) 1 := by
    intro l hl
    refine ⟨H ⊓ H2 ⊓ X.H0, (hH.inter hH2).inter X.hyp.1.2.1, inf_le_right, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · have hc : Continuous fun u : abModPowKernel₃AtEveryPrime M n => e u := continuous_pi fun r => (hcont r).restrict
      exact (LinearMap.continuous_of_finiteDimensional
        ((LinearMap.proj l).comp (v.equivFun : (Fin M.R → ℂ_[p]) →ₗ[ℂ_[p]] (Fin M.R → ℂ_[p])))).comp hc
    · intro u u'
      show v.equivFun (e ((u : X.F) * u')) l = v.equivFun (e u) l + v.equivFun (e u') l
      rw [hadd u u.2 u' u'.2, map_add, Pi.add_apply]
    · intro σ hσ u hu'
      show v.equivFun (e (X.ρ σ u)) l = _
      rw [hgal σ hσ.1.2 u (modPowerKernel_le_atEveryPrime M n u.2),
        AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂.equivFun_fib_eq_chi_pow_mul_smul U ζ v w H (fun l σ hσ => (hv l).2.2 σ hσ) σ hσ.1.1]
      show chi p _ ^ w l * _ = _
      rw [hl, pow_one]
      congr 1
      rw [zpow_one, AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
      rfl
  obtain ⟨hyW, hkill⟩ := hy n (abModPowKernel₃AtEveryPrime M n) (isModPowerKernel_modPowerKernel_atEveryPrime M n)
  have hx : ∀ l, v.equivFun (e y) l ≠ 0 → w l = 0 := by
    intro l hne
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hv l).1 with h0 | h1
    · exact h0
    · exact absurd (hkill _ (hHw l h1)) hne
  have h0 : v.equivFun ((M.T.map (evZ p ζ)).mulVec (e y)) = 0 := by
    rw [AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂.equivFun_mulVec_eigenbasis v w _ (fun l => (hv l).2.1) (e y)]
    funext l
    by_cases hl : v.equivFun (e y) l = 0
    · simp [hl]
    · simp [hx l hl]
  exact (LinearEquiv.map_eq_zero_iff v.equivFun).1 h0

end AbsoluteGrothendieck.TransportRankOne.Cof
