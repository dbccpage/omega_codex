import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Statement

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ProPLocalConverseAtEveryPrime (C : ExtensionCondition p) : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    ProP p π.ker → SurfSys p ⊤ g a b → cC p g Γ E π → H2E p π a b ∧ C Γ E π

def ProfiniteLocalConverseAtAllLevelsAtEveryPrime (C : ExtensionCondition p) : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 2 ≤ g → IsQuotE p π.ker.subtype π (nil π.ker) g True →
    (∃ α β : Fin g → π.ker, PreAll α β (nil π.ker)) ∧
    (∀ α β : Fin g → π.ker, PreAll α β (nil π.ker) → H2E p π (tp α) (tp β)) ∧
    (∀ U : Subgroup π.ker, IsOpenNormalInExtension p π U → Lev p C π U) ∧ Cof p C π

def CompleteCurvesSatisfyLocalHypothesesAtEveryPrime (C : ExtensionCondition p) : Prop := 2 ≤ p → (∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (a : Γ →* RingAut M), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → CurveGroupType.Mod p (nil (Place (Qb p) M)) a → 2 ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) M →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
    (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) → π.ker)
      (ρ : GaM M →* π.ker) (ε : ℕ+ → Qb p) (Φ : E →* RingAut (CrossedProductExtension.Fx ρ)),
      Continuous π ∧ Function.Surjective π ∧ CurveGroupType.IsUnramifiedOutsideGroup (∅ : Finset (Place (Qb p) M)) ρ ∧
      IsQuotW p π.ker.subtype π (nil π.ker) (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) M (nil (Place (Qb p) M)) ∅ ρ a ε Φ ∧
      PreAll α β (nil π.ker) ∧ H2E p π (tp α) (tp β) ∧ Cof p C π) ∧
    ∀ g : ℕ, 2 ≤ g → ∃ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
    (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker),
      IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ PreAll α β (nil π.ker) ∧
      H2E p π (tp α) (tp β) ∧ Cof p C π

def LevelsOfCompleteCurveGroupAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (α β : Fin g → π.ker) (U : Subgroup π.ker) (EU : Subgroup E), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 2 ≤ g → PreAll α β (nil π.ker) →
    IsQuotE p π.ker.subtype π (nil π.ker) g True → IsOpenNormalInExtension p π U → IsOpen (EU : Set E) →
    (∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U) →
    ∃ (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1) (_ : IsTopologicalGroup E1) (_ : CompactSpace E1)
    (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1) (π1 : E1 →* Γ1) (Q : EU →* E1)
    (q : U →* π1.ker), Quo p π U EU π1 Q q ∧ cC p (U.index * (g - 1) + 1) Γ1 E1 π1

end

end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem
