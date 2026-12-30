import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Alternatives

namespace AbsoluteGrothendieck.WeakMarkings
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl ActsOnSecondHomologyBy IsCyclotomicSurfaceExtension HasNode Circ Over res)
open AbsoluteGrothendieck.ClosedProfiniteNodalTheorem (IsClosedSurfaceGroupExtension₂ LeglessNodalConclusion Can)
open AbsoluteGrothendieck.CharacterOnH2FromWeights (W1E HypW)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
def IsWeakMarking (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) (u : Γ →* ℤ_[p]ˣ) : Prop :=
  ∀ c : Fin n, ∃ f : Multiplicative ℤ_[p] →* π.ker, Continuous f ∧ f (Multiplicative.ofAdd 1) = x c ∧
    ∀ e : E, ∃ t : π.ker, e * (x c : E) * e⁻¹ =
      ((t * f (Multiplicative.ofAdd ((u (π e) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ : π.ker) : E)
def ChI (u : Γ →* ℤ_[p]ˣ) : Prop := (Continuous fun σ : Γ => ((u σ : ℤ_[p]ˣ) : ℤ_[p])) ∧
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ : Γ, (σ : padicAbsGaloisGroup p) ∈ U →
    (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → u σ = padicCyclotomicChar (σ : padicAbsGaloisGroup p)
def ChO (u : Γ →* ℤ_[p]ˣ) : Prop := ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
  ∀ σ : Γ, (σ : padicAbsGaloisGroup p) ∈ U → u σ = padicCyclotomicChar (σ : padicAbsGaloisGroup p)
end

def WeakStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (u : Γ →* ℤ_[p]ˣ), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsWeakMarking p π x u → ChI p u → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π →
    ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x → ChO p u
def WeakMarkingLocalTheorem : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (u : Γ →* ℤ_[p]ˣ), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsWeakMarking p π x u → ChI p u → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π →
    ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x → CrossedProductExtension.IsCurveE p π.ker.subtype π x g
def WeakMarkingCharacterEqChi : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (u : Γ →* ℤ_[p]ˣ), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsWeakMarking p π x u → ChI p u → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π →
    ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x → ∀ σ : Γ, u σ = padicCyclotomicChar (σ : padicAbsGaloisGroup p)
def WeakMarkingExtensionExists : Prop := p ≠ 2 → ∀ Γ : Subgroup (padicAbsGaloisGroup p), IsOpen (Γ : Set (padicAbsGaloisGroup p)) →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (g n : ℕ) (α β : Fin g → π.ker)
      (x : Fin n → π.ker) (u : Γ →* ℤ_[p]ˣ), Continuous π ∧ Function.Surjective π ∧ ProP p π.ker ∧
      MarkSys p α β x ∧ IsWeakMarking p π x u ∧ ChI p u ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x

def NodeGivesChiOnH2 : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → W1E p π → HasNode π →
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ U →
      ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) (chE π e)
def WeightsNodeGiveCircle : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → W1E p π → HasNode π → Circ π
def NodalTheoremFromNode : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (ε : ℕ → Qb p),
    HypW p π a b → W1E p π → HasNode π → CurveSurfaceGroup.Eps p ε →
    ∃ (Γ0 : Subgroup (padicAbsGaloisGroup p)) (k : ℕ) (G : CuspidalGraphOfGroups (res π Γ0).ker k 0), Γ0 ≤ Γ ∧ IsOpen (Γ0 : Set (padicAbsGaloisGroup p)) ∧
      (Γ0.subgroupOf Γ).Normal ∧ 0 < k ∧ G.Good p (nl (res π Γ0).ker) g ∧ G.Rig ∧
      Nodes (res π Γ0) (nl (res π Γ0).ker) G.c ∧
      (∀ e : Over π Γ0, ∃ I : CuspidalGraphOfGroups.Iso G G, G.NatBy p G (MulAut.conjNormal e) (chE (res π Γ0) e) I) ∧
      IsOpen (E1 G : Set (Over π Γ0)) ∧ (E1 G).Normal ∧
      (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map (res π Γ0) = (E1 G).map (res π Γ0) ∧
        VertexStabiliser₂ G v ⊓ (res π Γ0).ker = (G.D v).map (res π Γ0).ker.subtype) ∧
      ∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h
def NodalTheoremProfinite : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (α β : Fin g → π.ker), IsClosedSurfaceGroupExtension₂ p π α β → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π → W1E p π → ClosedGroupLevels.HoldsOnCofinalNormalSubgroups π →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G ∧ Can p π (nl π.ker) G

end
end AbsoluteGrothendieck.WeakMarkings
