import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.EquivariantIsomorphisms.Fullness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.EquivariantIsomorphisms.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GaloisActionStatement

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nodalIsomorphismsClosed_of_components (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hLf : CurveIsoLiftsToExtensions₂ p) (hF : TreeFunctorialityCommonUnit p) (hK : KummerCocycleProperties p) (hT : EdgeThicknessClass p)
    (hX : StabiliserIsomorphismsGlue p) (hLm : Lim_Cut p) (hS : Stab_Cut p) : NodalIsomorphismsClosed p :=
  fun hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hH hH' hG hN hG' hN' hε hC hC' =>
    ⟨fun Θ hΘ => (existsUnique_induced_dataIso₂ hI hIs hF hK hT hS hp hH hG hN hH' hG' hN' hε hC hC' Θ hΘ).elim fun δ a u =>
      ⟨δ, ⟨a.1, equivariant_of_induced hS hp hH hG hN hH' hG' hN' hΘ.2 (fun v => (a.1.2.1 v).1) a.2, a.2⟩,
        fun δ1 b => u δ1 (And.intro b.1 b.2.2)⟩,
      exists_isoOver_inducing_unique_mod_inner hI hIs hLf hK hT hX hLm hS hp hH hG hN hH' hG' hN' hε hC hC'⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup
