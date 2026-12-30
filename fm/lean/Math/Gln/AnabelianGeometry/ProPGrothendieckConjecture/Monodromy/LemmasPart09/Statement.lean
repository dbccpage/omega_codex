import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.StatementPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FrobeniusSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.MainPart04

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open Module ProPGrothendieck.MotivicMarkedExtensions.T1
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable (p : ℕ) [Fact p.Prime]
def CorrespondenceTracesRational : Prop := AbsoluteGenusZero.AV (fun p _ _ _ _ V _ _ _ _ _ _ _ _ _ S => ∀ B ∈ S, ∃ t : ℚ, B.trace ℂ_[p] V = t) p
def CurveAuxiliaryStatement₂ : Prop := AbsoluteGenusZero.SemisimpleAndTateProperty p ∧ AbsoluteGenusZero.CorrespondenceRingSmoothAction p ∧ CorrespondenceTracesRational p
end ProPGrothendieck.MonodromyTensorLemmas.V
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open Module ProPGrothendieck.MotivicMarkedExtensions.T1
open ProPGrothendieck.MeasureValuedCocycles (Pf)
def RationalRelationsAndProjectors : Prop := ∀ (C Γ V : Type) [Field C] [CharZero C] [Group Γ] [AddCommGroup V] [Module C V] [FiniteDimensional C V] (ρ : Γ →* End C V) (A : Subring (End C V)), (∀ b ∈ A, ∃ t : ℚ, b.trace C V = t) →
  (∀ b, (∀ e, Commute b (ρ e)) ↔ b ∈ Submodule.span C (A : Set (End C V))) → (∀ W : Submodule C V, (∀ e, W.map (ρ e) ≤ W) → ∃ W', (∀ e, W'.map (ρ e) ≤ W') ∧ IsCompl W W') →
  (∀ (c : A →₀ C) (l : C →+ C), (∀ e, (c.sum fun b x => x * (b.1 * ρ e).trace C V) = 0) → ∀ e, (c.sum fun b x => l x * (b.1 * ρ e).trace C V) = 0) ∧
  (∀ B : End C V, (∀ e e', (B * ρ (e * e')).trace C V = (B * ρ (e' * e)).trace C V) → ∃ b, ∀ e, Commute b (ρ e) ∧ (B * ρ e).trace C V = (b * ρ e).trace C V) ∧
  ∀ (H : Type) [AddCommGroup H] [Module C H] [FiniteDimensional C H] [Nontrivial H] (η : Γ →* End C H) (Z : Subfield C), ∀ b ∈ Submodule.span Z (A : Set (End C V)), Algebra.adjoin C (Set.range η) = ⊤ → (∀ e, (η e).trace C H = (b * ρ e).trace C V) →
    ∃ ε ∈ Submodule.span Z (A : Set (End C V)), ε * ε = ε ∧ ε ≠ 0 ∧ ε.range = ⨆ T ∈ {T : H →ₗ[C] V | ∀ e, T ∘ₗ η e = ρ e ∘ₗ T}, T.range
def ForAllGroupActionsOnFields (T : ∀ (p : ℕ) [Fact p.Prime] (κ Γ : Type) [Field κ] [Group Γ] [TopologicalSpace Γ], (Γ → κ → κ) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K κ Γ : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ]
  [Group Γ] [TopologicalSpace Γ] [Pf Γ] (π : Γ →* κ ≃ₐ[K] κ), Continuous π → IsOpen (π.range : Set (κ ≃ₐ[K] κ)) → T p κ Γ (π ·)
def UnionsOfCurves : Prop := ForAllGroupActionsOnFields fun p _ κ Γ _ _ _ ϖ => (∀ f : Γ → ℂ_[p], IsCurveCohomologyTrace ϖ f → IsCorrespondenceTrace₂ ϖ f) ∧ ∀ s : Finset (Γ → ℂ_[p]), (∀ f ∈ s, IsCorrespondenceTrace₂ ϖ f) → ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F) (r : ℕ) (C : Fin r → IntermediateField κ F) (ρ : Γ →* End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)),
  IsSmoothCurveAction C ϖ ρ ∧ ∀ f ∈ s, ∃ B ∈ Submodule.span (⊥ : Subfield ℂ_[p]) (AbsoluteGenusZero.CurveCorrespondenceOperators p C), ∀ e, Commute B (ρ e) ∧ f e = LinearMap.trace _ _ (B * ρ e)
def CoefficientExtensionByZero : Prop := ForAllGroupActionsOnFields fun p _ κ Γ _ _ _ ϖ => ∀ (U : OpenSubgroup Γ) (F : Type) [Field F] [Algebra κ F] [IsAlgClosed F] (r : ℕ) (C : Fin r → IntermediateField κ F) (ρ : U → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)), IsSmoothCurveAction C (fun e : U => ϖ e) ρ →
  ∃ (r' : ℕ) (C' : Fin r' → IntermediateField κ F) (ρ' : Γ →* End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C')) (i : AbsoluteGenusZero.CurveHomProduct p C →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C') (q : AbsoluteGenusZero.CurveHomProduct p C' →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C), IsSmoothCurveAction C' ϖ ρ' ∧ (∀ e : U, q ∘ₗ ρ' e ∘ₗ i = ρ e) ∧ ∀ e ∉ U, q ∘ₗ ρ' e ∘ₗ i = 0
def OpenSubgroupsDenseUnionToGroup : Prop := ForAllGroupActionsOnFields fun p _ _ Γ _ _ _ ϖ => CurveAuxiliaryStatement₂ p → ∀ (H : Type) [AddCommGroup H] [Module ℂ_[p] H] [FiniteDimensional ℂ_[p] H] (η : Γ →* End ℂ_[p] H) f, (∀ e, f e = (η e).trace _ _) →
  Dense {x | ∃ U : OpenSubgroup Γ, x ∈ U ∧ IsCorrespondenceTrace₂ (fun e : U => ϖ e) fun e => f e} → IsCorrespondenceTrace₂ ϖ f
def OpenSubgroupsMissFiniteKernel : Prop := ForAllGroupActionsOnFields fun _ _ _ Γ _ _ _ ϖ => {e | ϖ e = id}.Finite → Dense {x | ∃ U : OpenSubgroup Γ, x ∈ U ∧ ∀ e ∈ U, ϖ e = id → e = 1}
def LayerTracesWithDeckGroup (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) : Prop :=
  ∀ (O : OpenSubgroup P) (N : Subgroup E) (Δ : Subgroup N) [Δ.Normal] (H : Submodule ℂ_[p] (O → ℂ_[p])) (ϖ : N ⧸ Δ → κ → κ) (η : N ⧸ Δ →* End ℂ_[p] H),
  (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) → (∀ e, e ∈ Δ ↔ ∃ x : O, j x = e.1) → (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p ∅ → (∀ e : N, ϖ e = π e) →
  (∀ (e : N) (l : H) (x y : O), j y = e * j x * e.1⁻¹ → (η e l).1 y = l.1 x) → IsCorrespondenceTrace₂ ϖ fun e => (η e).trace _ _
def ForAllTraceSettings (R : (_ _ _ _ _ _ _ _ : Prop) → Prop) : Prop := E.AA fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => (∃ g, E.IsSurfaceGroupOfGenus P g) → R (CurveAuxiliaryStatement₂ p) (LayerTraceConditions (fun v c d f _ => (v ∨ c) ∧ (d ∨ f)) p j π) (LayerTraceConditions (fun _ c _ _ a => c ∧ a) p j π) (LayerTracesWithDeckGroup p j π)
  (E.B.LayerTraceIsCurveCoefficient p j π) (IsMotivicExtension p j π) (LayerTracesOfCompleteCurves (fun _ _ a => a) p j π) (LayerTraceConditions (fun v _ _ f _ => v ∧ f) p j π)
def FirstTraceAuxiliaryStatement : Prop := ForAllTraceSettings fun _ w a _ _ _ _ _ => w → a
def DeckGroupTraceStatement : Prop := ForAllTraceSettings fun f _ a b _ _ _ _ => f → a → b
def SecondTraceAuxiliaryStatement : Prop := ForAllTraceSettings fun _ _ _ b s _ _ _ => b → s
def ThirdTraceAuxiliaryStatement : Prop := ForAllTraceSettings fun f _ _ b _ m _ _ => f → b → m
def FourthTraceAuxiliaryStatement : Prop := ForAllTraceSettings fun _ _ _ _ _ _ t v => t → v
def CurveLemmasImplication : Prop := (RationalRelationsAndProjectors → UnionsOfCurves → CoefficientExtensionByZero → OpenSubgroupsDenseUnionToGroup) ∧ (UnionsOfCurves → FirstTraceAuxiliaryStatement) ∧ (OpenSubgroupsDenseUnionToGroup → OpenSubgroupsMissFiniteKernel → DeckGroupTraceStatement) ∧ (RationalRelationsAndProjectors → ThirdTraceAuxiliaryStatement)
theorem monodromyVanishing_curveLemmasImplication (h : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → CurveAuxiliaryStatement₂ p) (va : FirstTraceAuxiliaryStatement) (tb : DeckGroupTraceStatement) (sb : SecondTraceAuxiliaryStatement) (mb : ThirdTraceAuxiliaryStatement) (nv : FourthTraceAuxiliaryStatement) (nc : MonodromyConditionNecessary) (en : E.B.MonodromyFinalStatementVariant) : LayerEulerProductIdentity ∧ GeneralTraceTheorem := by
  have mo : ∀ {p : ℕ} [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)},
      LayerTraceConditions (fun v _ _ f _ => v ∧ f) p j π → LayerTraceConditions (fun v c d f _ => (v ∨ c) ∧ (d ∨ f)) p j π := fun t U O Γ H η ϖ a b c d e => let ⟨f, S, x, y⟩ := t U O Γ H η ϖ a b c d e; ⟨f, S, x, .inl y.1, .inr y.2⟩
  constructor <;> intro K κ P E _ _ _ _ _ _ _ _ _ _ j π x nf g a b g2 pre <;> have s : ∃ g, MonodromyTensorLemmas.E.IsSurfaceGroupOfGenus P g := ⟨g, g2, a, b, pre⟩ <;>
    refine ⟨fun ⟨l, _, gm⟩ => (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).mono fun p o => ?_, fun i => (en K κ P E j π x nf g a b g2 pre).2 (Set.Infinite.mono ?_ (i.sdiff (Set.finite_singleton 2)))⟩
  · have : Fact p.Prime := ⟨o.1⟩
    exact ⟨‹_›, nv p K κ P E j π o.2 x s (nc p g K κ P E j π a b o.2 x g2 pre l gm)⟩
  · rintro p ⟨⟨_, t⟩, o⟩
    have t := tb p K κ P E j π o x s (h p o) (va p K κ P E j π o x s (mo t))
    exact ⟨‹_›, sb p K κ P E j π o x s t, mb p K κ P E j π o x s (h p o) t⟩
  · have : Fact p.Prime := ⟨o.1⟩
    exact ⟨‹_›, mo (nv p K κ P E j π o.2 x s (nc p g K κ P E j π a b o.2 x g2 pre l gm))⟩
  rintro p ⟨⟨_, t⟩, o⟩
  have t := tb p K κ P E j π o x s (h p o) (va p K κ P E j π o x s t)
  exact ⟨‹_›, sb p K κ P E j π o x s t, mb p K κ P E j π o x s (h p o) t⟩
end ProPGrothendieck.MonodromyTensorLemmas.V
