import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
def L4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] r s t (α : Γ →* Matrix (Fin r) (Fin r) ℂ_[p]) (β : Γ →* Matrix (Fin s) (Fin s) ℂ_[p]) (γ : Γ →* Matrix (Fin t) (Fin t) ℂ_[p]) (S : Submodule ℂ_[p] (Matrix (Fin t) (Fin r) ℂ_[p]))
  (π : Matrix (Fin t) (Fin r) ℂ_[p] →ₗ[ℂ_[p]] Fin s → ℂ_[p]), S.map π ≠ ⊥ → (∀ g, Filter.Tendsto (fun n : ℕ => (α g ^ p ^ n, β g ^ p ^ n, γ g ^ p ^ n)) Filter.atTop (nhds 1) ∧ ∀ m ∈ S, γ g * m * α g⁻¹ ∈ S ∧ π (γ g * m * α g⁻¹) = (β g).mulVec (π m)) →
  HasNoCommonFactor β α → HasNoCommonFactor γ α → (∀ n : Γ → ℕ, Algebra.adjoin ℂ_[p] ((fun g => β g ^ p ^ n g) '' commutator Γ) = ⊤ ∧ Algebra.adjoin ℂ_[p] ((fun g => γ g ^ p ^ n g) '' commutator Γ) = ⊤) → ∀ g ∈ commutator Γ, (β g).trace = (γ g).trace
def ForAllPointPairsOnDivisor (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Subgroup (MulAut Q)) (U O : Subgroup Q), (Pt p (U × O) → Pt p O) → (Pt p (U × O) → Pt p O) → Prop) : Prop :=
  ForAllGroupsAndSublayers fun p _ Q _ _ _ G _ U => ∀ (O : Subgroup Q) (h : O ≤ U), IsOpen (O : Set Q) → T p Q G U O (fun Ψ => (Ψ.comp (.inl _ _)).comp (Subgroup.inclusion h)) fun Ψ => Ψ.comp (.inr _ _)
def R1' : Prop := ForAllPointPairsOnDivisor fun p _ _ _ _ G U O ψ χ => HoldsForDeepGroups p G O fun N => ∀ S Ψ, IsPrimeDivisorOfDisc S ∨ S = Set.univ → IsGenericPointOf S Ψ → IsGenericPointOf Set.univ (χ Ψ) → IsGenericPointOf Set.univ (ψ Ψ * χ Ψ) → ∀ A' A B' B, IsSimpleStep₃ N (χ Ψ) A' A → IsSimpleStep₃ N (ψ Ψ * χ Ψ) B' B → an N A' A = an N B' B → ¬ R2' U N (χ Ψ) A' A
def StableFamiliesOnDivisorStatement : Prop := ForAllPointPairsOnDivisor fun p _ _ _ _ G U O ψ χ => ∀ C' C D : Fa p O, IsRationalStableFamily G C' → IsRationalStableFamily G C → IsRationalStableFamily G D → C' ≤ C → HoldsForSimpleQuotients G U C' → HoldsForSimpleQuotients G U C → HoldsForDeepGroups p G O fun N => ∀ S Ψ, IsPrimeDivisorOfDisc S ∨ S = Set.univ → IsGenericPointOf S Ψ →
  (∃ ω : Pt p U, ∀ θ : Pt p O, Continuous θ → ω.coprod θ ∈ S) → ∀ A, IsStableCocycleSubmodule N (ψ Ψ) A → HasUniqueSplitting N (ψ Ψ) (χ Ψ) A (C' (χ Ψ)) (C (χ Ψ)) (D (ψ Ψ * χ Ψ))
def TensorConstituentImplications : Prop := SpansStabiliseUniformly → R1' ∧ (L4 → R1' → StableFamiliesOnDivisorStatement)
end ProPGrothendieck.VirtuallySolubleAction
