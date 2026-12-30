import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerTransport.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Notation

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tr_g_atEveryPrime {X X' : BaseAtEveryPrime p} (φ : X.F ≃* X'.F) (c1 : Continuous φ) (c2 : Continuous φ.symm) : X'.g = X.g := by
  have h := tr_surf (Subgroup.topEquiv.trans (φ.trans Subgroup.topEquiv.symm))
    ((c1.comp continuous_subtype_val).subtype_mk _) ((c2.comp continuous_subtype_val).subtype_mk _) X.hyp.2.1
  have h1 := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p ⊤ isOpen_univ _ _ h
  have h2 := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p ⊤ isOpen_univ _ _ X'.hyp.2.1
  omega

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
