import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeometricOrbitsMembers

namespace ProPGrothendieck.SO.S
def ComplexBaseExamples : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ MarkedSurfaceGroups.ForallProfiniteExtension ℂ fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ a b : Fin r → Q, IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  Algebra.trdeg ℂ F = d → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0 → ¬ (IR.FiniteFixerKeepsOuterAction p j π a b ∧ SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j)
theorem lcm_of (h : S.LC) (f : GeometricOrbitsComplexBase) (m : GeometricOrbitComplexMembers) : ComplexBaseExamples := fun p _ r d h1 h2 h3 H => m p r d h1 h2 h3 fun Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 a3 a4 a5 a6 a7 a8 a b b1 b2 e i s =>
  H Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 a b b1 b2 e i ((h p ℂ h1 Cardinal.mk_complex.le Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 r a b b1 b2 i).1 ((f p ℂ h1 Cardinal.mk_complex.le Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 r a b b1 b2 i).2 s))
end ProPGrothendieck.SO.S
