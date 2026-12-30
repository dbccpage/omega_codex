import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.ScaledFormsEstimate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.TorsionCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.SplittingTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.RankBaseChange

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {d d0 e R : ℕ}

theorem tate_operator_entry {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hB : Bare p d e R act c up U T) (i j : Fin R) :
    Tate (T i j) := by
  obtain ⟨_, H0, H1, n1, c', _, hS⟩ := hB
  exact fun r hr => hS.2.2.1 r hr i j

theorem rangeScalingFactor_ne (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (N : ℕ) (l : Fin (d + 1)) : rangeScalingFactor (p := p) ι N l ≠ 0 := by
  unfold rangeScalingFactor
  split_ifs
  · exact one_ne_zero
  · exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem beta_scaled_eq_zero_imp (G' : GaussField₂ p (d + 1)) (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (N : ℕ)
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (hc : ∀ v, (∀ j, c j v = 0) → v = 0)
    (a : Fin (d + 1 + e) → ℤ_[p]) (ha : beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l) a = 0) : a = 0 := by
  rw [beta_scaled_forms_eq] at ha
  have hb := gaussField_variables_linearIndependent G' _ ha
  have hv : toV p a = 0 := hc _ fun l => by
    have := congrFun hb l
    simp only [Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (rangeScalingFactor_ne ι N l)
  funext i
  have := congrFun hv i
  simp only [toV, Pi.zero_apply] at this
  exact PadicInt.coe_eq_zero.1 this

theorem lin_comp_ringHom₂ {CC CC' : Type} [NontriviallyNormedField CC] [NontriviallyNormedField CC'] {h : ℕ}
    {io : ℂ_[p] →+* CC} {io' : ℂ_[p] →+* CC'} (φ : CC →+* CC') (hio : ∀ a, φ (io a) = io' a)
    {β : (Fin h → ℤ_[p]) → CC} (hβ : Lin io β) : Lin io' fun a => φ (β a) := fun a => by
  show φ (β a) = _
  rw [hβ a, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hio]

theorem continuous_rangeScalingFactor_form (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (N : ℕ) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (hc : ∀ j, Continuous (c j)) (l : Fin (d + 1)) : Continuous (rangeScalingFactor (p := p) ι N l • c l) := by
  rw [AddMonoidHom.coe_smul]; exact (hc l).const_smul _

end
end AbsoluteGrothendieck.W72.U
