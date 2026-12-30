import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open ProPGrothendieck.CuspidalExtension
def N1 : Prop := ForallMarkedExtensions fun p _ g _ _ _ _ _ _ _ _ _ _ _ _ _ X => g ≤ 1 → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom ↔ HasMotivicLayers₂ X ∧ OnlyCuspsFiniteOrbits X ∧ ∃ ι, G.TripodAuxCondition X ι)
theorem n1_of (nm : IrreducibleMotivesCurve.IrreducibleMotivesGiveCurve) (nc : IrreducibleMotivesCurve.CurvesAreMembers) (vl : ThirdCurveClaim) (z0 : ∀ (p : ℕ) [Fact p.Prime], AbsoluteGenusZero.Z0 p) (vg : G.SixthTripodClaim) (gt : CurveTowers.T.GenusOneTheorem) : IrreducibleMotivesCurve.N1 := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 b e
  refine ⟨fun c => (nc p g _ K Ω P E X p2 (by omega) c).imp_right (And.imp_right fun w => ⟨?_, w _⟩), fun ⟨m, x, ι, w⟩ => ?_⟩
  · have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
    have : Algebra.IsAlgebraic ℚ Ω := .trans ℚ K Ω
    exact (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl p).toRingHom
  have l := nm p g _ K Ω P E X p2 (by omega) m x ι w
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 e
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact z0 p n K Ω P E X _ p2 rfl m (vl p n K Ω P E X p2 ι l)
  · exact (geometric_iff_motivic_genus_one gt p2 X rfl (vg p 1 n K Ω P E X p2 b ι l)).2 m
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
