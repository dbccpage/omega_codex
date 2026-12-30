import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.TwistCocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationQuotientMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.CentralElements

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem symmetry_twist_cocycle_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h)
    (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab) (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (hFx : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U) (hR : 2 ≤ M.R)
    (H : Subgroup (padicInertiaSubgroup p))
    (hH' : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → y.u τ ∈ M.V ∧ ∃ τ1 : X1.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = y.σ * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * y.σ⁻¹ ∧
      ∀ v ∈ M.V, X1.ρ τ1 (y.φ v) = y.φ (y.u τ * X.ρ τ v * (y.u τ)⁻¹))
    (τ τ' : X.H0) (hτ : (τ : padicInertiaSubgroup p) ∈ H) (hτ' : (τ' : padicInertiaSubgroup p) ∈ H)
    (hτG : (τ : padicInertiaSubgroup p) ∈ act.G) (hτG' : (τ' : padicInertiaSubgroup p) ∈ act.G) :
    M.ab (y.u ((τ * τ' : X.H0) : padicInertiaSubgroup p)) = M.ab (y.u τ) + M.ab (X.ρ τ (y.u τ')) := by
  obtain ⟨hu, τ1, hτ1, hr⟩ := hH' τ hτ
  obtain ⟨hu', τ1', hτ1', hr'⟩ := hH' τ' hτ'
  obtain ⟨hu'', τ1'', hτ1'', hr''⟩ := hH' (τ * τ') (H.mul_mem hτ hτ')
  have hk : τ1'' = τ1 * τ1' := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [hτ1'']
    show _ = ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ1' : padicInertiaSubgroup p) : padicAbsGaloisGroup p)
    rw [hτ1, hτ1']
    show y.σ * (((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ' : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * y.σ⁻¹ = _
    group
  have hK : ∀ v : X.F, X.ρ τ v ∈ M.V ↔ v ∈ M.V := hP.2.1 τ hτG
  have hK' : ∀ v : X.F, X.ρ τ' v ∈ M.V ↔ v ∈ M.V := hP.2.1 τ' hτG'
  set u := y.u τ
  set u' := y.u τ'
  set u'' := y.u ((τ * τ' : X.H0) : padicInertiaSubgroup p)
  have hg : u * X.ρ τ u' ∈ M.V := M.V.mul_mem hu ((hK _).2 hu')
  have hcomm : ∀ w ∈ M.V, (u * X.ρ τ u')⁻¹ * u'' * w = w * ((u * X.ρ τ u')⁻¹ * u'') := by
    intro w hw
    set v := (X.ρ τ')⁻¹ ((X.ρ τ)⁻¹ w) with hv
    have hρv : X.ρ τ (X.ρ τ' v) = w := by simp [hv]
    have hvV : v ∈ M.V := by
      have h1 : X.ρ τ (X.ρ τ' v) ∈ M.V := by rw [hρv]; exact hw
      exact (hK' _).1 ((hK _).1 h1)
    have e1 := hr'' v hvV
    rw [hk, map_mul, MulAut.mul_apply, hr' v hvV,
      hr _ (M.V.mul_mem (M.V.mul_mem hu' ((hK' _).2 hvV)) (M.V.inv_mem hu'))] at e1
    have hm1 : u'' * X.ρ (τ * τ') v * u''⁻¹ ∈ M.V :=
      M.V.mul_mem (M.V.mul_mem hu'' ((hP.2.1 (τ * τ') (act.G.mul_mem hτG hτG') v).2 hvV))
        (M.V.inv_mem hu'')
    have hm2 : u * X.ρ τ (u' * X.ρ τ' v * u'⁻¹) * u⁻¹ ∈ M.V :=
      M.V.mul_mem (M.V.mul_mem hu ((hK _).2 (M.V.mul_mem (M.V.mul_mem hu' ((hK' _).2 hvV))
        (M.V.inv_mem hu')))) (M.V.inv_mem hu)
    have e2 := y.bij.injOn hm1 hm2 e1.symm
    rw [map_mul, MulAut.mul_apply, hρv] at e2
    simp only [map_mul, map_inv, hρv] at e2
    have e3 : u'' * w = (u * X.ρ τ u') * w * (u * X.ρ τ u')⁻¹ * u'' := by
      calc u'' * w = u'' * w * u''⁻¹ * u'' := by group
        _ = _ := by rw [e2]; group
    calc (u * X.ρ τ u')⁻¹ * u'' * w = (u * X.ρ τ u')⁻¹ * (u'' * w) := by group
      _ = w * ((u * X.ρ τ u')⁻¹ * u'') := by rw [e3]; group
  have hκ : (u * X.ρ τ u')⁻¹ * u'' ∈ M.V := M.V.mul_mem (M.V.inv_mem hg) hu''
  have h0 := ab_eq_zero_of_central₃_atEveryPrime M act hP U hFx hR hκ hcomm
  rw [markedPair_ab_mul_atEveryPrime p M act hP (M.V.inv_mem hg) hu'', markedPair_ab_inv_atEveryPrime p M act hP hg] at h0
  rw [← markedPair_ab_mul_atEveryPrime p M act hP hu ((hK _).2 hu')]
  linear_combination (exp := 1) h0

end

end AbsoluteGrothendieck.TransportRankOne.Pair
