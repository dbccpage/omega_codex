import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.InducedSurjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.Equivariance

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nodalIsomTheorem_of (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hLf : CurveIsoLiftsToExtensions₂ p) (hF : FunAuxiliaryStatement p) (hK : KummerCocycleProperties p) (hT : EdgeThicknessClass₃ p)
    (hX : StabiliserIsosGlueToFlagFixing p) (hLm : Lim_Cut p) (hS : Stab_Cut p) : NodalIsomTheorem p :=
  fun hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hH hH' hG hN hG' hN' hε hC hC' =>
    ⟨fun Θ hΘ => (existsUnique_induced_graphFieldBijection₂ hI hIs hF hK hT hS hp hH hG hN hH' hG' hN' hε hC hC' Θ hΘ).elim fun δ a u =>
      ⟨δ, ⟨a.1, equivariant_of_induced₃ hS hp hH hG hN hH' hG' hN' hΘ.2.1 (fun v => (a.1.2.1 v).1) a.2, a.2⟩,
        fun δ1 b => u δ1 (And.intro b.1 b.2.2)⟩,
      exists_markedIso_inducing_unique_up_to_conj₃ hI hIs hLf hK hT hX hLm hS hp hH hG hN hH' hG' hN' hε hC hC'⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
