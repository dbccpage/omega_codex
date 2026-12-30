import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GroupStatements

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev LocallyConstantCharacterModP (G : Type) [Group G] [TopologicalSpace G] : Type :=
  {χ : G →* Multiplicative (ZMod p) // IsLocallyConstant χ}
def fd_Proj : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (r : ℕ) (e : Fin (r + 1) → F) (N : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1]
    (q : N →* F1) (D : Subgroup F1), FreeAll e → IsOpen (N : Set F) → Up p N q → IsClosed (D : Set F1) →
    ProP p D ∧ PuncturedLineInertia.Proj p D
def fd_L : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
    (KK : Type) [Field KK] [Algebra (Qb p) KK] (af : G →* RingAut KK) (M : Type) [Field M] [Algebra (Qb p) M]
    (j : M →ₐ[Qb p] KK) (q : G →* D) (al : ℕ) (z : Fin al → G) (O : Fin al → Place (Qb p) KK),
    Lin (Qb p) af → Fix af j → Continuous q → Function.Surjective q → (∀ f : G, af f = 1 → q f = 1) →
    (∀ i : Fin al, MapsPlaceTo af (z i) (O i) (O i) ∧ ∀ f : G, MapsPlaceTo af f (O i) (O i) → q f ∈ Cyc (q (z i))) →
    (∀ (i i' : Fin al) (f : G), MapsPlaceTo af f (O i) (O i') → i = i') →
    (∀ P : Place (Qb p) KK, (∃ (i : Fin al) (f : G), MapsPlaceTo af f (O i) P) ∨ ∀ f : G, MapsPlaceTo af f P P → q f = 1) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra (Qb p) L) (ι : L →ₐ[Qb p] KK) (ad : D →* RingAut L)
      (j' : M →ₐ[Qb p] L) (O' : Fin al → Place (Qb p) L),
      Lin (Qb p) ad ∧ (∀ d : D, ad d = 1 ↔ d ∈ (⊥ : Subgroup D)) ∧ Fix ad j' ∧ HasCuspStabilisers ad ⊥ (fun i : Fin al => q (z i)) O' ∧
      (∀ (i i' : Fin al) (d : D), MapsPlaceTo ad d (O' i) (O' i') → i = i') ∧
      (∀ w : KK, (∃ l : L, ι l = w) ↔ ∀ f : G, q f = 1 → af f w = w) ∧
      ∀ (f : G) (l : L), ι (ad (q f) l) = af f (ι l)
def fd_D : Prop := p ≠ 2 → ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
    (L : Type) [Field L] [Algebra (Qb p) L] (ad : D →* RingAut L)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (j : M →ₐ[Qb p] L) (γ al : ℕ) (w : Fin al → D) (O : Fin al → Place (Qb p) L),
    ProP p D → PuncturedLineInertia.Proj p D → Finite (LocallyConstantCharacterModP p D) → Nonempty (Place (Qb p) M) → FunctionFieldAdelesRiemannRoch.gen (Qb p) M = γ →
    Lin (Qb p) ad → (∀ d : D, ad d = 1 ↔ d ∈ (⊥ : Subgroup D)) → Fix ad j → HasCuspStabilisers ad ⊥ w O →
    (∀ (i i' : Fin al) (d : D), MapsPlaceTo ad d (O i) (O i') → i = i') → (∀ i : Fin al, w i ≠ 1) →
    ∃ ρ : ℕ, Nat.card (LocallyConstantCharacterModP p D) = p ^ ρ ∧
      (al = 0 → ρ + 1 ≤ 2 * γ ∨ (γ = 0 ∧ ρ = 0 ∧ ∀ d : D, d = 1)) ∧
      (1 ≤ al → ρ + 1 ≤ 2 * γ + al ∧ 2 ≤ 2 * γ + al ∧ (ρ + 1 = 2 * γ + al →
        (2 * γ + al = 2 → ∀ i : Fin al, Cyc (w i) = ⊤) ∧
        (3 ≤ 2 * γ + al → ∃ (α1 β1 : Fin γ → D) (w' : Fin al → D), MarkSys p α1 β1 w' ∧
          ∀ i : Fin al, ConjCyc (w i) (w' i))))

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
