import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter
section
variable {p : ℕ} [Fact p.Prime] {U V : Type} [Group U] [TopologicalSpace U] [AddCommGroup V] [Module (PadicAlgCl p) V] (G : Subgroup U) (ι : PadicAlgCl p →+* ℂ) (ρ : U →* Module.End (PadicAlgCl p) V)
def HasEigenvalueAbsoluteValues (J : Set U) (x : U) (q : ℝ) : Prop := (∀ α, (ρ x).HasEigenvalue α → ‖ι α‖ = 1) ∧ ∀ (z : U → V) (μ : PadicAlgCl p) (v : V),
  (∀ l : Module.Dual (PadicAlgCl p) V, ContinuousOn (fun y => l (z y)) G) → (∀ y ∈ J, z y = 0) → (∀ y ∈ G, ∀ y' ∈ G, z (y * y') = z y + ρ y (z y')) →
  (∀ y ∈ G, ρ x (z (x⁻¹ * y * x)) = μ • z y + (ρ y v - v)) → (∃ u, ∀ y ∈ G, z y = ρ y u - u) ∨ ‖ι μ‖ ^ 2 * q ≤ 1 ∨ ∃ u ≠ 0, (∀ y ∈ G, ρ y u = u) ∧ ρ x u = μ • u
def IsIrreducibleWithFiniteDeterminant : Prop := Submodule.span (PadicAlgCl p) (Set.range ρ) = ⊤ ∧ ∃ m > 0, ∀ x, (ρ x).det ^ m = 1
end
def WeightsForIrreducibleSheaves {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (W : FrobeniusGroupData₂ p E) : Prop :=
  W.G.Normal ∧ IsClosed (W.G : Set E) ∧ W.Z = ⊥ ∧ W.G ≤ W.χ.ker ∧ (∀ x y : E, x * y * x⁻¹ * y⁻¹ ∈ W.G) ∧ W.Ph.Nonempty ∧
  (∀ x q, (x, q) ∈ W.Ph → 1 < q ∧ ‖W.ι (algebraMap ℚ_[p] _ (W.χ x : ℤ_[p]))‖ = q ∧ (∀ y, (y * x * y⁻¹, q) ∈ W.Ph) ∧ (∀ k, 0 < k → (x ^ k, q ^ k) ∈ W.Ph) ∧
    IsOpen ((W.G ⊔ Subgroup.zpowers x).topologicalClosure : Set E) ∧ ∀ y r, (y, r) ∈ W.Ph → ∃ a > 0, ∃ b > 0, q ^ a = r ^ (b : ℕ) ∧ x ^ (a : ℕ) / y ^ b ∈ W.G) ∧
  ∀ (U : Subgroup E) (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V] (ρ : U →* Module.End (PadicAlgCl p) V), W.IsSheafRepresentation ρ →
    (Module.finrank (PadicAlgCl p) V = 1 → ∀ x : U, x.1 ∈ W.G → IsOfFinOrder (ρ x)) ∧ (IsIrreducibleWithFiniteDeterminant ρ → ∀ (x : U) q, (x.1, q) ∈ W.Ph → HasEigenvalueAbsoluteValues (W.G.subgroupOf U) W.ι ρ {1} x q)
def WeightReductionToIrreducible : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [Pf E] (W : FrobeniusGroupData₂ p E), WeightsForIrreducibleSheaves W → W.Ax
def CompactMatrixGroupFiniteEntryField : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [Pf G] (r : ℕ) (ρ : G →* Matrix (Fin r) (Fin r) (PadicAlgCl p)), Continuous ρ →
  ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧ ∀ x i k, ρ x i k ∈ L
def WeightsOnCurveExactConstants : Prop := ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (S : Set (ValuationSubring K)) (ι : PadicAlgCl p →+* ℂ) (r : ℕ)
  (σ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Matrix (Fin r) (Fin r) (PadicAlgCl p)) (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (G : Subgroup _) (ρ : _ →* Module.End _ _),
  (p : k) ≠ 0 → (⊤ : IntermediateField k K).FG → Algebra.trdeg k K = 1 → algebraicClosure k K = ⊥ → S.Finite → Continuous σ → FiniteDimensional ℚ_[p] L → (∀ x i j, σ x i j ∈ L) →
  (∀ s, IsFrobeniusOffSet S s 1 → σ s = 1) → G = fixingSubgroup _ {y : AlgebraicClosure K | IsOfFinOrder y} → (∀ x, ρ x = Matrix.toLin' (σ x)) →
  (r = 1 → ∀ x ∈ G, IsOfFinOrder (σ x)) ∧ (IsIrreducibleWithFiniteDeterminant ρ → ∀ x q, 1 < q → IsFrobeniusOffSet S x q → HasEigenvalueAbsoluteValues G ι ρ {s | IsFrobeniusOffSet S s 1} x q)
def OpenSubgroupsAreCurveGroups : Prop := ∀ (k K Ω : Type) [Field k] [Finite k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (S : Set (ValuationSubring K)) (U : Subgroup (Ω ≃ₐ[K] Ω)),
  (⊤ : IntermediateField k K).FG → Algebra.trdeg k K = 1 → S.Finite → IsOpen (U : Set (Ω ≃ₐ[K] Ω)) →
  ∃ (k' K' : Type) (_ : Field k') (_ : Finite k') (_ : Field K') (_ : Algebra k' K') (_ : k →+* k') (S' : Set (ValuationSubring K')) (e : (AlgebraicClosure K' ≃ₐ[K'] AlgebraicClosure K') ≃ₜ* U),
    (⊤ : IntermediateField k' K').FG ∧ Algebra.trdeg k' K' = 1 ∧ algebraicClosure k' K' = ⊥ ∧ S'.Finite ∧ (∀ s q, IsFrobeniusOffSet S' s q ↔ IsFrobeniusOffSet S (e s).1 q) ∧
    ∀ s, s ∈ fixingSubgroup _ {y : AlgebraicClosure K' | IsOfFinOrder y} ↔ (e s).1 ∈ fixingSubgroup _ {y : Ω | IsOfFinOrder y}
def FrobeniusElementsStatement : Prop := ∀ (k K Ω : Type) [Field k] [Finite k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (S : Set (ValuationSubring K)) (G : Subgroup (Ω ≃ₐ[K] Ω)),
  (⊤ : IntermediateField k K).FG → Algebra.trdeg k K = 1 → S.Finite → G = fixingSubgroup _ {y : Ω | IsOfFinOrder y} → CompactSpace (Ω ≃ₐ[K] Ω) ∧ (∃ (s : Ω ≃ₐ[K] Ω) (q : ℕ), 1 < q ∧ IsFrobeniusOffSet S s q) ∧
  ∀ (s : Ω ≃ₐ[K] Ω) q, 1 < q → IsFrobeniusOffSet S s q → (∃ n, q = ringChar k ^ n) ∧ (∀ y : Ω, IsOfFinOrder y → s y = y ^ q) ∧ (∀ t : Ω ≃ₐ[K] Ω, IsFrobeniusOffSet S (t * s * t⁻¹) q) ∧ (∀ n, IsFrobeniusOffSet S (s ^ n) (q ^ n)) ∧
    IsOpen ((G ⊔ Subgroup.zpowers s).topologicalClosure : Set (Ω ≃ₐ[K] Ω))
def AllWeightsForIrreducibleSheaves : Prop := ForAllFunctionFieldQuotients fun _ _ _ _ _ _ W => WeightsForIrreducibleSheaves W
def OfK : Prop := (BU → CompactMatrixGroupFiniteEntryField → WeightReductionToIrreducible) ∧ (CompactMatrixGroupFiniteEntryField → OpenSubgroupsAreCurveGroups → FrobeniusElementsStatement → WeightsOnCurveExactConstants → AllWeightsForIrreducibleSheaves) ∧ (WeightReductionToIrreducible → AllWeightsForIrreducibleSheaves → WK)
end ProPGrothendieck.MarkedExtensions₂.B
