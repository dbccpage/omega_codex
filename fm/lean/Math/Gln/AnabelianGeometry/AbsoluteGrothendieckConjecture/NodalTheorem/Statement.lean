import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.Defs

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Nod {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* Γ)
    {k n : ℕ} (x : Fin n → π.ker) (g : ℕ) (G : CuspidalGraphOfGroups π.ker k n) : Prop :=
  HasHyperbolicVertexGroups G x ∧ G.Conn p ∧ G.Cnt g ∧ PresAll G ∧ NoInclusionsBetweenVertexGroups G.D ∧ Perm π G.vx G.D (fun b : GraphFlag k n => Cyc (G.y b)) ∧
  IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧
  (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map π = (E1 G).map π ∧ VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
  ∀ v : Fin (G.r + 1), IsQuotE p (inc G v) (prV G v) (yG G v) (G.gv v) True
def NodalTheoremProfinite : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), MarkedSurfaceExtensionHypotheses p π α β x → ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n), Nod p π x g G
def TypeTheorem : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (n : ℕ) (b : Fin n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (ρ : GaM M →* F), 1 ≤ n →
    Function.Injective b → (∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin n, b c = V) → Continuous ρ →
    Function.Surjective ρ → (∀ γ : GaM M, InAll S γ → ρ γ = 1) →
    ∃ (α β : Fin (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) → F) (z : Fin n → F), Gens α β z ∧
      ∀ c : Fin n, ∃ O : ValuationSubring (AlgebraicClosure M), O.comap (algebraMap M (AlgebraicClosure M)) = (b c).1 ∧
        ∀ f : F, (∃ γ : GaM M, CurveSurfaceGroup.Ine (b c) O γ ∧ ρ γ = f) ↔ f ∈ Cyc (z c)
def ChainStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), MarkedSurfaceExtensionHypotheses p π α β x →
    ∃ (k : ℕ) (S : Sk k n) (L : ℕ → Lev π S), S.IsHyperbolicOfGenus g ∧ (∀ i : ℕ, (L i).IsGroupData x ∧ (L i).IsFieldData ∧ (L i).IsQuotientLevel (L (i + 1))) ∧
      ∀ f : π.ker, (∀ i : ℕ, f ∈ (L i).R) → f = 1

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem
