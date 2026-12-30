import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.Factors
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.ProjectionDerivative
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal Matrix
open Classical in
def VanishingOrderLeadingForm : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (ι : Type) [Fintype ι] [DecidableEq ι]
    [IsDomain (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))] (H : Subgroup G) (r : H →* Matrix ι ι ℤ_[l]) (m n : ℕ) (φ : Fin m → T0 l g →+ (ι → ℤ_[l])) (ψ : Fin m → Tor l (T0 l g)) (w : Fin m → ℤ)
    (a : Fin m → H → Tor l (ι → ℤ_[l]) → Matrix (J g) (J g) (Kb l)) (v v' : Fin m → H → Tor l (ι → ℤ_[l]) → Kb l), 1 ≤ m →
  (∀ i, ProjectionOrDualFactor D H r (φ i) (ψ i) (w i) (a i) (v i) (v' i)) → ∀ (σ : (Fin n × Fin m → J g × J g) → BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) (u : H → (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))ˣ), σ ≠ 0 → IsSparseTorsionSet 2 {s | ∀ K, (σ K).1 s = 0} →
  (∀ (s : Tor l (ι → ℤ_[l])) (κ : Fin n × Fin m) (K : Fin n × Fin m → J g × J g), IsWedgeWithKernelVector (dd (pb (φ κ.2) (ψ κ.2) s)) fun p => (σ (Function.update K κ p)).1 s) → IsMatrixCocycle₃ r (fun γ s => (of fun _ _ : Unit => (u γ).1.1 s)) →
  (∀ (γ : H) (s : Tor l (ι → ℤ_[l])), kr (fun κ : Fin n × Fin m => (v κ.2 γ s)⁻¹ • k2 (a κ.2 γ s)) *ᵥ (fun K => (σ K).1 (Kal.tw (r γ) s)) = (u γ).1.1 s • fun K => (σ K).1 s) →
  ∀ (s : Tor l (ι → ℤ_[l])) (k : ℕ), k = n * (Finset.univ.filter fun i => pb (φ i) (ψ i) s = 1).card → (∀ K, VanishesToOrderAt (σ K).1 s k) ∧ ∃ K, ¬ VanishesToOrderAt (σ K).1 s (k + 1)
def LeadingFormsPolynomial : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ) (ι K : Type) [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] (φ : K → T0 l g →+ (ι → ℤ_[l])) (ψ : K → Tor l (T0 l g))
    (σ : (K → J g × J g) → BoundedTorsionFunctionAlgebra l (ι → ℤ_[l])) (s : Tor l (ι → ℤ_[l])) (k : ℕ), (∀ (s' : Tor l (ι → ℤ_[l])) (κ : K) (x : K → J g × J g), IsWedgeWithKernelVector (dd (pb (φ κ) (ψ κ) s')) fun p => (σ (Function.update x κ p)).1 s') → (∀ x, VanishesToOrderAt (σ x).1 s k) →
  ∃ F : (K → J g × J g) → MvPolynomial ι (Kb l), (∀ x, (F x).totalDegree ≤ k ∧ ∀ e : (ι → ℤ_[l]) →+ ℤ_[l],
      MvPolynomial.eval (fun b => algebraMap ℤ_[l] (Kb l) (e (Pi.single b 1))) (F x) = PowerSeries.coeff k (cf (σ x).1 s e)) ∧ ∀ (e : ι → Kb l) (κ : K) (x : K → J g × J g),
    (IsWedgeWithKernelVector (dd (pb (φ κ) (ψ κ) s)) fun p => MvPolynomial.eval e (F (Function.update x κ p))) ∧
      (pb (φ κ) (ψ κ) s = 1 → IsWedgeWithKernelVector (qf (φ κ) e) fun p => MvPolynomial.eval e (F (Function.update x κ p)))
def AuxiliaryRankStatement : Prop := ∀ (k I : Type) [Field k] [Fintype I] [DecidableEq I] (n : ℕ) (τ : (Fin n → I) → PowerSeries k) (M : Submodule (PowerSeries k) (I → PowerSeries k)), 1 ≤ n →
  (∃ K, PowerSeries.constantCoeff (τ K) ≠ 0) → (∀ y ∈ M, SatisfiesMinorRelations τ y) → (∃ f : PowerSeries k, f ≠ 0 ∧ ∀ (K : Fin n → I) (j : Fin n), (fun i => f * τ (Function.update K j i)) ∈ M) →
  ∃ S₀ : Submodule k (I → k), Module.finrank k S₀ = n ∧ (∀ x, x ∈ S₀ ↔ ∃ y ∈ M, ∃ c : ℕ, ∀ i, PowerSeries.X ^ (c + 1) ∣ y i - PowerSeries.X ^ c * PowerSeries.C (x i)) ∧
    ∀ T : Matrix I I k, kr (fun _ : Fin n => T) *ᵥ (fun K => PowerSeries.constantCoeff (τ K)) = (fun K => PowerSeries.constantCoeff (τ K)) → ∀ x ∈ S₀, T *ᵥ x ∈ S₀
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
def IsSeriesExpansionAlong (s : Tor l (ι → ℤ_[l])) (e : (ι → ℤ_[l]) →+ ℤ_[l]) (x : BoundedTorsionFunctionField l ι) (F : PowerSeries (Kb l)) : Prop :=
  ∃ a b : BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]), cf b.1 s e ≠ 0 ∧ x * algebraMap _ (BoundedTorsionFunctionField l ι) b = algebraMap _ (BoundedTorsionFunctionField l ι) a ∧ F * cf b.1 s e = cf a.1 s e
def ReductionUnderProductsAndSeries : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι I I' I'' : Type) [Fintype ι] [DecidableEq ι] [IsDomain (BoundedTorsionFunctionAlgebra l (ι → ℤ_[l]))] [Fintype I] [Fintype I'] [Fintype I'']
    (S : Submodule (BoundedTorsionFunctionField l ι) (I → BoundedTorsionFunctionField l ι)) (S' : Submodule (BoundedTorsionFunctionField l ι) (I' → BoundedTorsionFunctionField l ι)) (S'' : Submodule (BoundedTorsionFunctionField l ι) (I'' → BoundedTorsionFunctionField l ι)) (s : Tor l (ι → ℤ_[l])) (e : (ι → ℤ_[l]) →+ ℤ_[l]),
  (∀ (x x' : BoundedTorsionFunctionField l ι) (F F' : PowerSeries (Kb l)), IsSeriesExpansionAlong s e x F → IsSeriesExpansionAlong s e x' F' → IsSeriesExpansionAlong s e (x + x') (F + F') ∧ IsSeriesExpansionAlong s e (x * x') (F * F') ∧ (x = x' → F = F')) ∧ LeadingVectorsAlong ((⊥ : Submodule (BoundedTorsionFunctionField l ι) (I → BoundedTorsionFunctionField l ι)) : Set (I → BoundedTorsionFunctionField l ι)) s e = {0} ∧
  (∀ c : I'' → I → I' → ℤ, (∀ y ∈ S, ∀ y' ∈ S', (fun z => ∑ a, ∑ b, c z a b • (y a * y' b)) ∈ S'') →
    ∀ x ∈ LeadingVectorsAlong (S : Set _) s e, ∀ x' ∈ LeadingVectorsAlong (S' : Set _) s e, (fun z => ∑ a, ∑ b, c z a b • (x a * x' b)) ∈ LeadingVectorsAlong (S'' : Set _) s e) ∧
  ∀ y ∈ S, ∀ (F : I → PowerSeries (Kb l)) (k : ℕ), (∀ a, IsSeriesExpansionAlong s e (y a) (F a) ∧ PowerSeries.X ^ k ∣ F a) → (fun a => PowerSeries.coeff k (F a)) ∈ LeadingVectorsAlong (S : Set _) s e
def ToOf : Prop := WedgeKernelDescription → TensorImageSlotwise → AuxiliaryStatementTwelve → LeadingFormsPolynomial → EigenvalueOnForms → WeightSumRule → LatticeBoundedFunctionFirstProperty → VanishingOrderLeadingForm
def OuterActionLeadingFactorReduction : Prop := ChartMatrixIdentities → WedgeKernelDescription → TensorImageSlotwise → AuxiliaryStatementTwelve → PrimitiveMinorsCocycle → LeadingFormsPolynomial → VanishingOrderLeadingForm → AuxiliaryRankStatement → OuterActionLeadingFactor
end OuterAction₂
end G
end PadicSections

