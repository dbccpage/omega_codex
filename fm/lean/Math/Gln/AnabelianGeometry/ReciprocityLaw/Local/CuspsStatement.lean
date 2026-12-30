import Gln.AnabelianGeometry.ReciprocityLaw.Local.Statements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA)

variable (p : ℕ) [Fact p.Prime]

def CuspsOfPresentation : Prop :=
  p ≠ 2 → ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (S : Finset (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (Qb p) M)) (ρ : GaM M →* F) (g n : ℕ)
    (a b : Fin g → F) (c x : Fin n → F), Continuous ρ → Function.Surjective ρ →
    (∀ γ, ρ γ = 1 ↔ InAll S γ) → 2 < 2 * g + n → PreAll a b c → procyclicClosure x = procyclicClosure c →
    (∀ I : Set F, (∃ V ∈ S, ∃ O : ValuationSubring (AlgebraicClosure M),
      O.comap (algebraMap M _) = V.1 ∧ I = ρ '' {γ | Ine V O γ}) ↔
        ∃ (i : Fin n) (d : F), I = procyclicClosure (d * x i * d⁻¹)) →
    AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen (Qb p) M = g ∧ ∃ (P : Fin n → AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (Qb p) M) (ε : ℕ+ → Qb p),
      Function.Injective P ∧ (∀ V, V ∈ S ↔ ∃ i, P i = V) ∧ IsCompatiblePrimitiveRootSystem₃ ε ∧
      (∀ i, ∃ γ, NuA ε (P i) γ ∧ IsConj (ρ γ) (x i)) ∧
      ∀ V ∈ S, ∀ (O : ValuationSubring (AlgebraicClosure M)) (i : Fin n) (d : F),
        O.comap (algebraMap M _) = V.1 → ρ '' {γ | Ine V O γ} = procyclicClosure (d * x i * d⁻¹) → V = P i

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
