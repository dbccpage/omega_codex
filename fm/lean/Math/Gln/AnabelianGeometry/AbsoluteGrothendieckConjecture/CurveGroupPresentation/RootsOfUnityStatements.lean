import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement

namespace AbsoluteGrothendieck.CurveGroupType
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃ NuA IsQuotE)
noncomputable section

def CurveGroupTypeMarked : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (n : ℕ) (b : Fin n → Place k M) (S : Finset (Place k M)) (ρ : GaM M →* F) (ε : ℕ+ → k),
    Cardinal.mk k ≤ Cardinal.continuum → Lists b S → IsUnramifiedOutsideGroup S ρ → IsCompatiblePrimitiveRootSystem₃ ε →
    ∃ (α β : Fin (FunctionFieldAdelesRiemannRoch.gen k M) → F) (x : Fin n → F), PreAll α β x ∧ GeneratesInertiaImages b ρ x ∧
      ∀ c : Fin n, ∃ γ : GaM M, NuA ε (b c) γ ∧ IsConj (ρ γ) (x c)
def MarkedExtensionIsCurveGroupIff (p : ℕ) [Fact p.Prime] : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ) (x : Fin n → π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 1 ≤ n → 3 ≤ 2 * g + n →
    ((∃ (α β : Fin g → π.ker) (x' : Fin n → π.ker), (∀ c : Fin n, IsConj (x c) (x' c)) ∧ Hyp p π α β x') ↔
      IsQuotE p π.ker.subtype π x g True)
def Eps_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (m : ℕ) (y : Fin m → k) (D : Finset k) (S : Finset (Place k M))
    (π : Geo k (AlgebraicClosure M) →* F) (ζ : ℕ+ → AlgebraicClosure M) (ν : Fin (m + 1) → Geo k (AlgebraicClosure M))
    (U : Subgroup F) (ρ : GaM M →* U) (n1 : ℕ) (b : Fin n1 → Place k M) (cb : Fin n1 → Fin (m + 1)) (tb : Fin n1 → F)
    (x : Fin n1 → U) (ε : ℕ+ → k), Function.Injective y → CurveSurfaceGroup.IsBranchLocusOverLine D S → (∀ a : k, a ∈ D ↔ ∃ c : Fin m, y c = a) →
    PuncturedLineGroup.Grp k y π → PuncturedLineGroup.Sys ζ → PuncturedLineGroup.AreCanonicalGenerators k y ζ ν → IsOpen (U : Set F) → Cv π U ρ → Lists b S →
    IsConjCuspElements (fun c : Fin (m + 1) => π (ν c)) U cb tb x → IsCompatiblePrimitiveRootSystem₃ ε →
    (∀ c : Fin n1, ∃ γ : GaM M, NuA ε (b c) γ ∧ IsConj (ρ γ) (x c)) →
    ∀ l : ℕ+, algebraMap k (AlgebraicClosure M) (ε l) = ζ l

end
end AbsoluteGrothendieck.CurveGroupType
