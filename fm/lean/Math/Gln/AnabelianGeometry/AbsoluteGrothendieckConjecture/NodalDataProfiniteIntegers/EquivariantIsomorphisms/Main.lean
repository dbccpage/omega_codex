import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.EquivariantIsomorphisms.Surjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.EquivariantIsomorphisms.Equivariance

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ}

theorem nodalIsomTheorem_of_parts (hIs : ExtensionIsoFromTowers p) (hLf : CurveIsoLiftsToExtensions p) (hF : FunAuxiliaryStatement p) (hK : KummerCocycleProperties p) (hT : EdgeThicknessClass₂ p)
    (hX : StabilizerIsosGlue p) (hLm : Lim_Cut) (h0 : H0_Cut p) (hS : Stab_Cut p) : NodalIsomTheorem p :=
  fun hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hH hH' hG hN hG' hN' hε hC hC' =>
    ⟨fun Θ hΘ => (existsUnique_induced_dataIso₃ hIs hF hK hT hS hp hH hG hN hH' hG' hN' hε hC hC' Θ hΘ).elim fun δ a u =>
      ⟨δ, ⟨a.1, induced_dataIso_equivariant hS hp hH hG hH' hG' hΘ.2.1 (fun v => (a.1.2.1 v).1) a.2, a.2⟩,
        fun δ1 b => u δ1 (And.intro b.1 b.2.2)⟩,
      equivariant_dataIso_induced hIs hLf hK hT hX hLm h0 hS hp hH hG hH' hG' hε hC hC'⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
