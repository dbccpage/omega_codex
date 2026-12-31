import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SplitCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.AlternativeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl ActsOnSecondHomologyBy IsInertiaCyclotomicSurfaceExtension IsCyclotomicSurfaceExtension HasNode Circ Over res)
open AbsoluteGrothendieck.ClosedProfiniteNodalTheorem (IsClosedSurfaceGroupExtension₂ IsClosedSurfaceExtensionInertiaOnH2 LeglessNodalConclusion Can)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def W1E (π : E →* Γ) : Prop :=
  ∃ (V : Subgroup π.ker) (ψ : V → ℂ_[p]) (U : Subgroup E), IsOpen (V : Set π.ker) ∧ IsOpen (U : Set E) ∧ ψ ≠ 0 ∧
    isContinuousHomToCp p V ψ ∧ ∀ e ∈ U, ∀ (u : V) (y : π.ker), (y : E) = e * ((u : π.ker) : E) * e⁻¹ →
      ∃ hy : y ∈ V, ψ ⟨y, hy⟩ = chi p (π e) * (π e : padicAbsGaloisGroup p) • ψ u
def H2I (π : E →* Γ) {g : ℕ} (a b : Fin g → (⊤ : Subgroup π.ker)) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ U →
    (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) (chE π e)
def HypW (π : E →* Γ) {g : ℕ} (a b : Fin g → (⊤ : Subgroup π.ker)) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ ProP p π.ker ∧ SurfSys p ⊤ g a b ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π
def IsWeightedExtensionWithCofinalCircles (π : E →* Γ) {g : ℕ} (α β : Fin g → π.ker) : Prop := IsClosedSurfaceGroupExtension₂ p π α β ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧
  ProfiniteSurfaceLocalTheorem.Cof p (fun _ _ _ _ _ π1 => Circ π1) π
end

def InertiaChiOnH2Iff : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → (W1E p π ↔ H2I p π a b) ∧ (W1E p π ↔ IsInertiaCyclotomicSurfaceExtension p π a b)
def CircleGivesWeightCondition : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → Circ π → W1E p π ∧ IsInertiaCyclotomicSurfaceExtension p π a b
def TreeFromWeightsAndNode : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → W1E p π → HasNode π →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), 0 < k ∧ G.Good p (nl π.ker) g ∧ G.Rig ∧ Nodes π (nl π.ker) G.c ∧
      ∀ e : E, ∃ (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G), G.NatBy p G (MulAut.conjNormal e) u I ∧
        ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) u
def CircleGivesChiOnOpenNormal : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → Circ π →
    ∃ (Γ0 : Subgroup (padicAbsGaloisGroup p)) (a0 b0 : Fin g → (⊤ : Subgroup (res π Γ0).ker)), Γ0 ≤ Γ ∧
      (Γ0.subgroupOf Γ).Normal ∧ IsCyclotomicSurfaceExtension p (res π Γ0) a0 b0 ∧ HasNode (res π Γ0) ∧
      ∀ i : Fin g, (((a0 i : (res π Γ0).ker) : Over π Γ0) : E) = (a i : π.ker) ∧
        (((b0 i : (res π Γ0).ker) : Over π Γ0) : E) = (b i : π.ker)
def NodalTheoremFromCircle : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (ε : ℕ → Qb p),
    HypW p π a b → Circ π → CurveSurfaceGroup.Eps p ε →
    ∃ (Γ0 : Subgroup (padicAbsGaloisGroup p)) (k : ℕ) (G : CuspidalGraphOfGroups (res π Γ0).ker k 0), Γ0 ≤ Γ ∧ IsOpen (Γ0 : Set (padicAbsGaloisGroup p)) ∧
      (Γ0.subgroupOf Γ).Normal ∧ 0 < k ∧ G.Good p (nl (res π Γ0).ker) g ∧ G.Rig ∧
      Nodes (res π Γ0) (nl (res π Γ0).ker) G.c ∧
      (∀ e : Over π Γ0, ∃ I : CuspidalGraphOfGroups.Iso G G, G.NatBy p G (MulAut.conjNormal e) (chE (res π Γ0) e) I) ∧
      IsOpen (E1 G : Set (Over π Γ0)) ∧ (E1 G).Normal ∧
      (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map (res π Γ0) = (E1 G).map (res π Γ0) ∧
        VertexStabiliser₂ G v ⊓ (res π Γ0).ker = (G.D v).map (res π Γ0).ker.subtype) ∧
      ∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h
def WeightedExtensionsExist : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (g : ℕ), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → 2 ≤ g →
    (∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (a b : Fin g → (⊤ : Subgroup π.ker)),
      HypW p π a b ∧ W1E p π ∧ HasNode π ∧ Circ π) ∧
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (a b : Fin g → (⊤ : Subgroup π.ker)),
      HypW p π a b ∧ HasNode π ∧ ¬ W1E p π ∧ ¬ H2I p π a b

def ProfiniteInertiaChiOnH2Iff : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsClosedSurfaceGroupExtension₂ p π α β → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π → (W1E p π ↔ H2I p π (ProfiniteSurfaceLocalTheorem.tp α) (ProfiniteSurfaceLocalTheorem.tp β))
def H2ConditionFromCircles : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsWeightedExtensionWithCofinalCircles p π α β ↔ IsClosedSurfaceExtensionInertiaOnH2 p π α β
def ClosedNodalTheoremFromCircles : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsWeightedExtensionWithCofinalCircles p π α β → ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G ∧ Can p π (nl π.ker) G
def CurveGroupEquivalence : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsClosedSurfaceGroupExtension₂ p π α β → (IsWeightedExtensionWithCofinalCircles p π α β ↔ ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G)
def CircleExtensionsExist : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (g : ℕ), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → 2 ≤ g →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker),
      IsWeightedExtensionWithCofinalCircles p π α β ∧ W1E p π

def CompleteCurveLocalTheoremFromWeights : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    ProP p π.ker → SurfSys p ⊤ g a b →
    ((CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ W1E p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (nl π.ker)) ↔ CrossedProductExtension.IsCurveE p π.ker.subtype π (nl π.ker) g)
def EquivalenceWithoutWeights : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 2 ≤ g →
    ((∃ α β : Fin g → π.ker, ProfiniteSurfaceGroupLocal.PreAll α β (nl π.ker) ∧ W1E p π ∧ ProfiniteSurfaceLocalTheorem.Cof p (CompleteCurveLocalTheorem₂.cW0 p) π) ↔
      ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π (nl π.ker) g True)
def SmoothXorGraphFromWeights : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsClosedSurfaceGroupExtension₂ p π α β → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π → W1E p π →
    Xor' (ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π (nl π.ker) g True) (∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights
