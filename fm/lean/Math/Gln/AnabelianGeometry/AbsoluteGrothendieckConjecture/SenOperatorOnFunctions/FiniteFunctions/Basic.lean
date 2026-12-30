import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.DerivativeNaturality.Main
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem padicIntToComplexPadic_mul (a b : ℤ_[p]) : padicIntToComplexPadic p (a * b) = padicIntToComplexPadic p a * padicIntToComplexPadic p b := map_mul _ a b

theorem padicIntToComplexPadic_one : padicIntToComplexPadic p 1 = 1 := map_one _

theorem padicIntToComplexPadic_zero : padicIntToComplexPadic p 0 = 0 := map_zero _

theorem alg_open_inf {H H' : Subgroup (padicInertiaSubgroup p)} (h : IsOpen (H : Set (padicInertiaSubgroup p)))
    (h' : IsOpen (H' : Set (padicInertiaSubgroup p))) : IsOpen ((H ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
  rw [Subgroup.coe_inf]
  exact h.inter h'

theorem alg_rep_mono {I : Type} [Fintype I] [DecidableEq I] {H H' : Subgroup (padicInertiaSubgroup p)}
    {B : padicInertiaSubgroup p → Matrix I I ℤ_[p]} (hB : isContinuousPadicRep p H B) (h : H' ≤ H) : isContinuousPadicRep p H' B :=
  ⟨fun σ hσ τ hτ => hB.1 σ (h hσ) τ (h hτ), fun k => (hB.2 k).mono fun _ hσ hσ' => hσ (h hσ')⟩

theorem alg_dat_mono {X I : Type} [Fintype I] [DecidableEq I] {a : padicInertiaSubgroup p → X → X}
    {H H' : Subgroup (padicInertiaSubgroup p)} {ν : X → I → ℤ_[p]} {B : padicInertiaSubgroup p → Matrix I I ℤ_[p]}
    (hD : Dat p a H ν B) (hH' : IsOpen (H' : Set (padicInertiaSubgroup p))) (h : H' ≤ H) : Dat p a H' ν B :=
  ⟨hH', alg_rep_mono p hD.2.1 h, fun σ hσ => hD.2.2 σ (h hσ)⟩

theorem alg_deriv_eq {I : Type} [Fintype I] [DecidableEq I] {H H1 H2 : Subgroup (padicInertiaSubgroup p)}
    {V : padicInertiaSubgroup p → I → I → ℂ_[p]} {Θ Θ' : I → I → ℂ_[p]} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (h1 : H ≤ H1) (h2 : H ≤ H2) (hD1 : isSenDerivMatrix p H1 V Θ) (hD2 : isSenDerivMatrix p H2 V Θ') :
    Θ = Θ' := by
  have e := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main p I I H H1 H2 V V Θ Θ' (fun i j => if i = j then 1 else 0)
    hH h1 h2 (fun σ _ j i => by simp [apply_ite, padicIntToComplexPadic_one, padicIntToComplexPadic_zero]) hD1 hD2
  funext i j
  simpa [apply_ite, padicIntToComplexPadic_one, padicIntToComplexPadic_zero] using e i j

theorem alg_sen (hp : p ≠ 2) {X I : Type} [Fintype I] [DecidableEq I] {a : padicInertiaSubgroup p → X → X}
    {T : Module.End ℂ_[p] (X → ℂ_[p])} (hT : IsSen p a T) {H : Subgroup (padicInertiaSubgroup p)}
    {ν : X → I → ℤ_[p]} {B : padicInertiaSubgroup p → Matrix I I ℤ_[p]} (hD : Dat p a H ν B) :
    ∃ Θ, isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ ∧
      ∀ d, T (co p d ν) = co p (fun i' => ∑ i, d i * Θ i i') ν := by
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative p I H B hp hD.1 hD.2.1
  exact ⟨Θ, hΘ, hT I H ν B Θ hD hΘ⟩

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
