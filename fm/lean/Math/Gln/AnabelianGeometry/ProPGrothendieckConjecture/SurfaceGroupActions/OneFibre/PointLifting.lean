import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.PointOverLargerField

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
theorem pointLifting_B0 : B0 := by
  intro p _ Y E _ _ _ _ _ _ j κ W _ _ _ ι
  let P := MvPolynomial (Fin W.d) (Qb p)
  let Ω := AlgebraicClosure (FractionRing P)
  have : Algebra.IsAlgebraic (MvPolynomial (Fin W.d) (Qb p)) (FractionRing P) := IsLocalization.isAlgebraic _ (nonZeroDivisors P)
  have hT : IsTranscendenceBasis (Qb p) (algebraMap (FractionRing P) Ω ∘ algebraMap P (FractionRing P) ∘ MvPolynomial.X) :=
    (IsTranscendenceBasis.mvPolynomial _ _).algebraMap_comp.algebraMap_comp
  generalize (algebraMap (FractionRing P) Ω ∘ algebraMap P (FractionRing P) ∘ MvPolynomial.X) = T at hT
  obtain ⟨i, y, h1, h2, h3⟩ := exists_point_over_larger_constant_field W.tb hT.1 (ι.comp W.x.toRingHom)
  obtain rfl : i ∘ W.t = T := funext h1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) Ω).injective
  refine ⟨Ω, _, _, inferInstance, i, y, hT, fun c => (h2 c).trans (congrArg _ (congrArg ι (W.x.commutes c))), h3, fun s hs => ?_⟩
  exact exists_conj_of_eqOn_invariants (fun e => (W.Φ e : W.N →+* W.N)) (fun a b z => by rw [map_mul]; rfl) (fun z => by rw [map_one]; rfl) W.opn i
    ((s : Ω →+* Ω).comp i) fun z hz => hs z ((W.fix z).1 hz)
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
