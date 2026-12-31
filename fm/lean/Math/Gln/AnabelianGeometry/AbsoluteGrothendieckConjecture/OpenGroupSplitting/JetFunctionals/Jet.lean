import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.JetFunctionals.ExtendedCrossedMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.BinomialSeries.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LinearPartSubgroup

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology AbsoluteGrothendieck.SenOperatorOnFunctions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def coordinateJetFunctional {h N m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (l : Fin N × Fin m → ℂ_[p])
    (x : Fin N → padicIntMvPowerSeries p h) : ℂ_[p] := ∑ i, l i * complexPadicCoordinates p π x i

section
variable {h N m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (l : Fin N × Fin m → ℂ_[p])

theorem coordinateJetFunctional_add (x x' : Fin N → padicIntMvPowerSeries p h) : coordinateJetFunctional p π l (x + x') = coordinateJetFunctional p π l x + coordinateJetFunctional p π l x' := by
  simp only [coordinateJetFunctional, complexPadicCoordinates, pc, padicIntToComplexPadic, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem coordinateJetFunctional_sub (x x' : Fin N → padicIntMvPowerSeries p h) : coordinateJetFunctional p π l (x - x') = coordinateJetFunctional p π l x - coordinateJetFunctional p π l x' :=
  eq_sub_of_add_eq (by rw [← coordinateJetFunctional_add, sub_add_cancel])

theorem G_kill {n j : ℕ} (hπ : Coord p h n j π) {P : padicIntMvPowerSeries p h} (hP : P ∈ OmegaIdeal p h n ^ j)
    (x : Fin N → padicIntMvPowerSeries p h) : coordinateJetFunctional p π l (P • x) = 0 := by
  simp only [coordinateJetFunctional, complexPadicCoordinates, pc, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(hπ.2.1 _).2 ⟨0, by rw [pow_zero, one_smul]; exact Ideal.mul_mem_right _ _ hP⟩]
  simp

theorem iterated_difference_coordinateJetFunctional {G : Type} [Group G] (ψ : G → ℂ_[p]) (hψ : ∀ v, ψ v = 1)
    (t : G → padicIntMvPowerSeries p h) (ht1 : t 1 = 1) (htm : ∀ x y, t (x * y) = t x * t y) (L : List G) :
    ∀ x : Fin N → padicIntMvPowerSeries p h,
    twistedDifference ψ L (fun z => coordinateJetFunctional p π l (t z • x)) = coordinateJetFunctional p π l ((L.map fun v => t v - 1).prod • x) := by
  induction L with
  | nil => intro x; simp [twistedDifference, ht1]
  | cons v L ih =>
    intro x
    have e : (fun y => coordinateJetFunctional p π l (t (v * y) • x) - ψ v * coordinateJetFunctional p π l (t y • x)) =
        fun y => coordinateJetFunctional p π l (t y • ((t v - 1) • x)) := by
      funext y
      rw [hψ, one_mul, ← coordinateJetFunctional_sub, htm, ← sub_smul, smul_smul]
      congr 2; ring
    show twistedDifference ψ L (fun y => coordinateJetFunctional p π l (t (v * y) • x) - ψ v * coordinateJetFunctional p π l (t y • x)) = _
    rw [e, ih, smul_smul, List.map_cons, List.prod_cons]
    congr 2; ring
end

theorem list_prod_mem_ideal_pow {R : Type} [CommRing R] (I : Ideal R) :
    ∀ L : List R, (∀ a ∈ L, a ∈ I) → L.prod ∈ I ^ L.length
  | [], _ => by simp
  | a :: L, hL => by
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Ideal.mul_mem_mul (hL a (by simp)) (list_prod_mem_ideal_pow I L fun b hb => hL b (by simp [hb]))
end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
