import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisActionStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.FunctorialityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev nl (F : Type) : Fin 0 → F := Fin.elim0
def ActsOnSecondHomologyBy {F : Type} [Group F] [TopologicalSpace F] {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) (φ : F ≃* F)
    (u : ℤ_[p]) : Prop := ∀ l l' : F → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' →
  om p a b (fun z : F => l (φ z)) (fun z : F => l' (φ z)) = u * om p a b l l'

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def IsInertiaCyclotomicSurfaceExtension (π : E →* Γ) {g : ℕ} (a b : Fin g → (⊤ : Subgroup π.ker)) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ ProP p π.ker ∧ SurfSys p ⊤ g a b ∧
    (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ U →
      (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) (chE π e)) ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π
def IsCyclotomicSurfaceExtension (π : E →* Γ) {g : ℕ} (a b : Fin g → (⊤ : Subgroup π.ker)) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ ProP p π.ker ∧ SurfSys p ⊤ g a b ∧
    (∀ e : E, ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) (chE π e)) ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π
variable {p}
def HasNode (π : E →* Γ) : Prop := ∃ c : π.ker, MaxCyc c ∧ HasFiniteConjClassOrbit π c
def Circ (π : E →* Γ) : Prop := ∃ (c : π.ker) (G3 : Subgroup (padicAbsGaloisGroup p)) (s : G3 →* E), MaxCyc c ∧
  IsOpen (G3 : Set (padicAbsGaloisGroup p)) ∧ Continuous s ∧ ∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ ∧
    IsPadicPower₄ p c (chG p σ) (MulAut.conjNormal (s σ) c)
abbrev Over (π : E →* Γ) (Γ0 : Subgroup (padicAbsGaloisGroup p)) : Subgroup E := Γ0.comap (Γ.subtype.comp π)
def res (π : E →* Γ) (Γ0 : Subgroup (padicAbsGaloisGroup p)) : Over π Γ0 →* Γ0 :=
  ((Γ.subtype.comp π).comp (Over π Γ0).subtype).codRestrict Γ0 fun e : Over π Γ0 => e.2
def IsContinuousIsoOver {E' : Type} [Group E'] [TopologicalSpace E'] (π : E →* Γ) (π' : E' →* Γ) (Θ : E ≃* E') : Prop :=
  Continuous Θ ∧ ∀ e : E, π' (Θ e) = π e
end

def TreeWithCharacterAction : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsInertiaCyclotomicSurfaceExtension p π a b → HasNode π →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), 0 < k ∧ G.Good p (nl π.ker) g ∧ G.Rig ∧ Nodes π (nl π.ker) G.c ∧
      ∀ e : E, ∃ (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G), G.NatBy p G (MulAut.conjNormal e) u I ∧
        ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) u
def CircleSectionCyclotomicAction : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsInertiaCyclotomicSurfaceExtension p π a b → Circ π →
    ∃ (Γ0 : Subgroup (padicAbsGaloisGroup p)) (a0 b0 : Fin g → (⊤ : Subgroup (res π Γ0).ker)), Γ0 ≤ Γ ∧
      (Γ0.subgroupOf Γ).Normal ∧ IsCyclotomicSurfaceExtension p (res π Γ0) a0 b0 ∧ HasNode (res π Γ0) ∧
      ∀ i : Fin g, (((a0 i : (res π Γ0).ker) : Over π Γ0) : E) = (a i : π.ker) ∧
        (((b0 i : (res π Γ0).ker) : Over π Γ0) : E) = (b i : π.ker)
def TreeFunctorialityCommonUnit : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (Γ' : Subgroup (padicAbsGaloisGroup p)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ') (g' : ℕ)
    (a' b' : Fin g' → (⊤ : Subgroup π'.ker)) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (Θ : E ≃* E') (φ : π.ker ≃* π'.ker), IsInertiaCyclotomicSurfaceExtension p π a b → IsInertiaCyclotomicSurfaceExtension p π' a' b' →
    G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c → G'.Good p (nl π'.ker) g' → Nodes π' (nl π'.ker) G'.c →
    Continuous Θ → (∀ y : π.ker, (φ y : E') = Θ y) → ∃ (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G'), G.NatBy p G' φ u I
def VertexStabilisersAreCurveGroups : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (ε : ℕ → Qb p),
    IsCyclotomicSurfaceExtension p π a b → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c → CurveSurfaceGroup.Eps p ε →
    IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧
      (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map π = (E1 G).map π ∧ VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
      ∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h
def NodalTheoremClosed : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (ε : ℕ → Qb p),
    IsCyclotomicSurfaceExtension p π a b → HasNode π → CurveSurfaceGroup.Eps p ε →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), 0 < k ∧ G.Good p (nl π.ker) g ∧ G.Rig ∧ Nodes π (nl π.ker) G.c ∧
      (∀ e : E, ∃ I : CuspidalGraphOfGroups.Iso G G, G.NatBy p G (MulAut.conjNormal e) (chE π e) I) ∧
      IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧
      (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map π = (E1 G).map π ∧ VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
      ∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h
def ActionOnTowerUnion : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (ε : ℕ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), IsCyclotomicSurfaceExtension p π a b → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → ∀ (e : E) (v w : Fin (G.r + 1)),
      (∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w) →
      h w = h v ∧ ∃ T : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T ∧
        (∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G w), (γ' : E) = e * γ * e⁻¹ → (C v).ConjugatesAction (C w) T γ γ') ∧
        ∀ T1 : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T1 → (∀ (d : G.D v) (d' : G.D w),
          ((d' : π.ker) : E) = e * (d : π.ker) * e⁻¹ → (C v).ConjugatesAction (C w) T1 (inc G v d) (inc G w d')) → T1 = T
def EdgeThicknessClass : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (ε : ℕ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), IsCyclotomicSurfaceExtension p π a b → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h →
    ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker), Edge G b1.1 b2.1 t →
      St G b1.1 ≤ VertexStabiliser₂ G v ∧ (∀ γ : E, γ ∈ St G b1.1 ↔ (t : E)⁻¹ * γ * t ∈ St G b2.1) ∧
      (St G b1.1).map π = (E1 G).map π ∧ St G b1.1 ⊓ π.ker = (Cyc (G.y b1.1)).map π.ker.subtype ∧
      (∃ s : (C v).M, (C v).Par b1 s) ∧ ∀ (s1 : (C v).M) (s2 : (C w).M), (C v).Par b1 s1 → (C w).Par b2 s2 →
        (∃ θ : E → ℤ_[p], IsThicknessCharacter C ε h b1 b2 t s1 s2 θ) ∧ ∀ θ : E → ℤ_[p], IsThicknessCharacter C ε h b1 b2 t s1 s2 θ →
          ContinuousOn θ (St G b1.1) ∧ (∀ γ ∈ St G b1.1, ∀ γ' ∈ St G b1.1, θ (γ * γ') = θ γ + chE π γ * θ γ') ∧
          (∀ d ∈ Cyc (G.y b1.1), θ d = 0) ∧ ∀ θ' : E → ℤ_[p], IsThicknessCharacter C ε h b1 b2 t s1 s2 θ' →
            ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1, θ' γ - θ γ = (chE π γ - 1) * m
def NodalIsomorphismsFixedGraph : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (a' b' : Fin g' → (⊤ : Subgroup π'.ker)) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (ε : ℕ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ),
    IsCyclotomicSurfaceExtension p π a b → IsCyclotomicSurfaceExtension p π' a' b' → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c →
    G'.Good p (nl π'.ker) g' → Nodes π' (nl π'.ker) G'.c → CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → HasCurveVertexStabilisers C' ε h' →
    E1 G = ⊤ → E1 G' = ⊤ →
    (∀ Θ : E ≃* E', IsContinuousIsoOver π π' Θ → ∃! x : GraphFieldBijection C C' × ℤ_[p]ˣ,
      x.1.IsNodalDataIso ε (fun v : Fin (G.r + 1) => x.2 * h v) h' ∧ x.1.Ind Θ) ∧
    ∀ (δ : GraphFieldBijection C C') (u : ℤ_[p]ˣ), δ.IsNodalDataIso ε (fun v : Fin (G.r + 1) => u * h v) h' → ∃ Θ : E ≃* E', IsContinuousIsoOver π π' Θ ∧
      δ.Ind Θ ∧ ∀ Θ1 : E ≃* E', IsContinuousIsoOver π π' Θ1 → (δ.Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹)

end
end AbsoluteGrothendieck.NodalSurfaceGroup
