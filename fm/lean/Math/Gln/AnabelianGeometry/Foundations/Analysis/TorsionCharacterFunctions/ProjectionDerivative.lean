import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.InvariantQuotients

noncomputable section
namespace PadicSections
namespace G
namespace Kal
open Matrix
def qf {l g : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] (φ : T0 l g →+ (ι → ℤ_[l])) : (ι → Kb l) →ₗ[Kb l] (J g → Kb l) :=
  Matrix.mulVecLin (of fun i j => algebraMap ℤ_[l] _ (φ (Pi.single i 1) j))
def AuxiliaryStatementTwentyOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (g n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (φ : T0 l g →+ (ι → ℤ_[l])) ψ
    (σ : (Fin n → J g) → BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])), (∀ s, SatisfiesMinorRelations (fun K => (σ K).1 s) (ct (pb φ ψ s))) → (∀ K j, IsInDotProductKernel φ ψ fun i => σ (Function.update K j i)) →
  ∀ s, pb φ ψ s = 1 → ∀ k ≤ 1, (∀ K, VanishesToOrderAt (σ K).1 s k) → ∃ τ : (ι → Kb l) → (Fin n → J g) → Kb l,
    (∀ (e : (ι → ℤ_[l]) →+ ℤ_[l]) K, τ (fun j => algebraMap ℤ_[l] _ (e (Pi.single j 1))) K = PowerSeries.coeff k (cf (σ K).1 s e)) ∧
    (k = 0 → ∀ e e', τ e = τ e') ∧ (k = 1 → IsLinearMap (Kb l) τ) ∧
    ∀ e, SatisfiesMinorRelations (τ e) (fun i => if i.2 then -qf φ e (i.1, false) else qf φ e (i.1, true)) ∧
      ∀ I j, qf φ e ⬝ᵥ (fun i => τ e (Function.update I j i)) = 0
def OrderOneZeroAtOrigin : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → 2 * g ≤ Module.finrank (Kb l) (LinearMap.range (qf φ)) + 1 → ∀ n, 1 ≤ n → ∀ (σ : (Fin n → J g) → _) u, σ ≠ 0 →
  IsSparseTorsionSet 2 {s | ∀ K, (σ K).1 s = 0} → PrimitiveMinorVectorCocycle D H r φ ψ σ u → (∀ K j, IsInDotProductKernel φ ψ fun i => σ (Function.update K j i)) →
  ∀ s, (pb φ ψ s ≠ 1 → ∃ K, (σ K).1 s ≠ 0) ∧ (pb φ ψ s = 1 → (∀ K, VanishesToOrderAt (σ K).1 s 1) ∧ ∃ K, ¬ VanishesToOrderAt (σ K).1 s 2)
def EigenfunctionVanishesOnHyperplane : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    H r (φ : T0 l g →+ (ι → ℤ_[l])) ψ, IsStableCosetProjection D H r φ ψ → ∀ (f : BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) (u : H → (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))ˣ), f ≠ 0 → f.1 1 = 0 →
  (∀ (γ : H) s, f.1 (tw (r γ) s) = (u γ).1.1 s * f.1 s) → ∃ (y : ι → ℤ_[l]) (H' : Subgroup G), Hyp y (1 : Kb l) ∧ IsOpen (H' : Set G) ∧ H' ≤ H ∧
    (∀ s : Tor l (ι → ℤ_[l]), s.1 y = 1 → f.1 s = 0) ∧ ∀ γ : H, (γ : G) ∈ H' → ∃ a : ℤ_[l], r γ *ᵥ y = a • y
def ProductOrderFiniteHyperplanes : Prop := ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T], ∀ f ∈ BoundedTorsionFunctionAlgebra l T, f ≠ 0 → {c : Set (Tor l T) | ∃ y z, Hyp y z ∧ c = {t | t.1 y = z} ∧ ∀ t ∈ c, f t = 0}.Finite ∧
  ∀ h ∈ BoundedTorsionFunctionAlgebra l T, ∀ t j k, ¬ VanishesToOrderAt f t (j + 1) → ¬ VanishesToOrderAt h t (k + 1) → ¬ VanishesToOrderAt (f * h) t (j + k + 1)
def LeadingFormsOverOriginReduction : Prop := AdditiveGroupProposition → ConditionAtPrimeL → LeadingFormsNoZeroDivisors → AuxiliaryStatementTwentyOne
def OrdOf : Prop := AdditiveGroupProposition → ConditionAtPrimeL → LeadingFormsNoZeroDivisors → LatticeBoundedFunctionFirstProperty → WeightSumRule → CocycleMeetsSumRulePremises → WeightOrderFormula → LinearFamiliesDecomposableVectors → AuxiliaryStatementTwentyOne → OrderOneZeroAtOrigin
def StableLineOverOriginReduction : Prop := AdditiveGroupProposition → LeadingFormsNoZeroDivisors → InvariantQuotientAuxiliary → LinearFamiliesDecomposableVectors → AuxiliaryStatementTwentyOne → OrderOneZeroAtOrigin → StableLineOverOriginProperty
def NoStableLineReduction : Prop := WeilWeightProperties → AdditiveGroupProposition → ConditionAtPrimeL → LeadingFormsNoZeroDivisors → InvariantQuotientAuxiliary → WeightOrderFormula → LinearFamiliesDecomposableVectors → AuxiliaryStatementTwentyOne → OrderOneZeroAtOrigin → NoStableLineOverHyperplane
def ProductOrderReduction : Prop := AdditiveGroupProposition → ConditionAtPrimeL → LeadingFormsNoZeroDivisors → LatticeBoundedFunctionFirstProperty → LatticeBoundedFunctionThirdProperty → ProductOrderFiniteHyperplanes
def EigenfunctionVanishingReduction : Prop := WeilWeightProperties → AdditiveGroupProposition → ConditionAtPrimeL → LeadingFormsNoZeroDivisors → LatticeBoundedFunctionFirstProperty → AuxiliaryStatementEighteen → LatticeBoundedFunctionThirdProperty → WeightSumRule → EigenvalueOnForms → ProductOrderFiniteHyperplanes → EigenfunctionVanishesOnHyperplane
def InvariantQuotientReduction : Prop := AdditiveGroupProposition → ConditionAtPrimeL → LeadingFormsNoZeroDivisors → AuxiliaryStatementEighteen → InvariantQuotientAuxiliary → EigenfunctionVanishesOnHyperplane → StableLineOverOriginProperty → NoStableLineOverHyperplane → InvariantQuotientProperty
end Kal
end G
end PadicSections
