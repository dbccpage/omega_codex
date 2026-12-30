import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.ExtensionExistence.Main

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (Semi)
open AbsoluteGrothendieck.MarkedGraphOfGroups (Cv)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
variable (p : ℕ) [Fact p.Prime]

def ExM (K : Ker p) : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (S : Finset (Place (Qb p) M))
    (Γ : Subgroup (padicAbsGaloisGroup p)) (a : Γ →* RingAut M), 3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + S.card →
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → (∀ σ : Γ, Semi p (σ : padicAbsGaloisGroup p) (a σ : M ≃+* M)) →
    (∀ σ : Γ, ∀ W ∈ S, ∃ V ∈ S, ∀ z : M, z ∈ V.1 ↔ a σ z ∈ W.1) → (∀ z : M, IsOpen {σ : Γ | a σ z = z}) →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (ρ : GaM M →* π.ker)
      (Φ : E →* RingAut (Fx ρ)), Continuous π ∧ Function.Surjective π ∧
      Gal ({ M := M, b := Subtype.val, S := S, π := ρ, a := a.comp π, Φ := Φ } : Cv p π.ker E S)
        π.ker.subtype (Γ.subtype.comp π) (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) ∧ ∀ γ : GaM M, ρ γ = 1 ↔ K M S γ

theorem GermsToIsomorphisms.modelExtension_exists_profinite : ExM p (kA p) := fun M _ _ _ _ _ S Γ a h1 h2 h3 h4 h5 =>
  ExtensionExistence₂.ex_mod GermsToIsomorphisms.kernelRuleIsFunctorial_profinite_and_proP.1 M S (CurveFundamentalGroupGenerators.GeneratorsAssembly.as_I S) (CurveFundamentalGroupGenerators.GeneratorsAssembly.as_I_closed S) (fun _ => Iff.rfl) (fun _ h => h) h1 Γ a h2 h3 h4 h5

theorem GermsToIsomorphisms.modelExtension_exists_proP : ExM p (maxProPUnramifiedOutsideKernel p) := fun M _ _ _ _ _ S Γ a h1 h2 h3 h4 h5 =>
  ExtensionExistence₂.ex_mod GermsToIsomorphisms.kernelRuleIsFunctorial_profinite_and_proP.2 M S (CurveSurfaceGroup.maxProPUnramifiedFixingSubgroup p S) (CurveSurfaceGroup.isClosed_maxProPUnramifiedFixingSubgroup p S)
    (fun _ => ⟨fun h N a b c d => h N a b c fun V O δ hV hδ => d V O hV hδ.1 δ hδ.2,
      fun h N a b c d => h N a b c fun V O hV hO δ hδ => d V O δ hV ⟨hO, hδ⟩⟩)
    (fun _ h N a b _ d => h N a b d) h1 Γ a h2 h3 h4 h5

end AbsoluteGrothendieck.CurveGroupIsomorphisms
