import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.InvariantQuotients
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CyclotomicCharacter.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.AugmentationIdeal

noncomputable section

namespace PadicSections.G.Kal

open Filter Topology TensorProduct Matrix
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
def IsCongruentOneModPow₂ (m : ℕ) (x : Matrix ι ι ℤ_[l]) : Prop := ∀ i j, (l : ℤ_[l]) ^ m ∣ (x - 1) i j
def IsMatrixLogarithm₂ (x X : Matrix ι ι ℤ_[l]) : Prop := ∀ k : ℕ, ∀ᶠ s in atTop, ∀ i j, (l : ℤ_[l]) ^ (s + k) ∣ (x ^ l ^ s - 1 - (l : ℤ_[l]) ^ s • X) i j
def CocycleEigenspaceProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (ρ : G →* Matrix ι ι ℤ_[l]), Continuous ρ → ∃ (m₀ : ℕ) (L : Submodule ℤ_[l] (Matrix ι ι ℤ_[l])), 2 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ X,
  (∃ γ, IsCongruentOneModPow₂ m (ρ γ) ∧ IsMatrixLogarithm₂ (ρ γ) X) ↔ ∃ Y ∈ L, X = (l : ℤ_[l]) ^ m • Y
def OtherWeightCocyclePrincipal : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (ρ : G →* Matrix ι ι ℤ_[l]), Continuous ρ → ∀ (I : Type) [Fintype I] [DecidableEq I] (L : IntermediateField ℚ_[l] (Kb l)), FiniteDimensional ℚ_[l] L →
  ∀ (σ : G →* Matrix I I (Kb l)) (c : G → I → Kb l), Continuous σ → Continuous c → (∀ γ i, c γ i ∈ L ∧ ∀ j, σ γ i j ∈ L) →
  (∀ γ δ, c (γ * δ) = c γ + σ γ *ᵥ c δ) → (∀ γ, ρ γ = 1 → σ γ = 1 ∧ c γ = 0) → ∀ (φ : G) (p : ℕ) (w w' : ℤ), 2 ≤ p → w' ≠ 0 →
  RootsHaveWeilWeight ((ρ φ).map (algebraMap ℤ_[l] (Kb l))).charpoly p w → RootsHaveWeilWeight (σ φ).charpoly p w' → ∃ m, ∀ γ, c γ = σ γ *ᵥ m - m
def RankOneCentraliserCharpoly : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (ρ : G →* Matrix ι ι ℤ_[l]), Continuous ρ → ∀ F : Set G, (∀ m, Dense {γ : {γ // IsCongruentOneModPow₂ m (ρ γ)} | γ.1 ∈ F}) → (∀ φ ∈ F, IsCongruentOneModPow₂ 2 (ρ φ) → ∀ A, IsMatrixLogarithm₂ (ρ φ) A → A.trace ≠ 0 ∧
    ∀ γ X, IsCongruentOneModPow₂ 2 (ρ γ) → IsMatrixLogarithm₂ (ρ γ) X → Commute (ρ γ) (ρ φ) → A.trace • X = X.trace • A) →
  ∀ γ δ X Y, IsCongruentOneModPow₂ 2 (ρ γ) → IsCongruentOneModPow₂ 2 (ρ δ) → IsMatrixLogarithm₂ (ρ γ) X → IsMatrixLogarithm₂ (ρ δ) Y → (Y.trace • X).charpoly = (X.trace • Y).charpoly
def ThreePrimesMatrixProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (p : Fin 3 → ℕ) (x X : Fin 3 → Matrix ι ι ℤ_[l]),
  Function.Injective p → (∀ i, (p i).Prime ∧ IsCongruentOneModPow₂ 2 (x i) ∧ IsMatrixLogarithm₂ (x i) (X i) ∧ (x i).det ^ 2 = (p i : ℤ_[l]) ^ Fintype.card ι ∧
    RootsHaveWeilWeight ((x i).map (algebraMap ℤ_[l] (Kb l))).charpoly (p i) 1 ∧ (∃ z : ℤ, (x i).trace = z) ∧
    ∀ j, ((X j).trace • X i).charpoly = ((X i).trace • X j).charpoly) → IsEmpty ι
def MomentCurveGenericVector : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι) (Y : Set (ι → ℤ_[l])), Y.Countable → 0 ∉ Y →
  ∃ e : (ι → ℤ_[l]) →+ ℤ_[l], e (Pi.single i₀ 1) = 1 ∧ ∀ y ∈ Y, e y ≠ 0
def TorsionCharFiberFinite : Prop := ∀ (l : ℕ) [Fact l.Prime] (a : ℤ_[l]), a ≠ 0 → ∀ z : Kb l, {s : Tor l ℤ_[l] | s.1 a = z}.Finite
def PowerEigenspaceRationalPoints : Prop := ∀ (k Ω Γ V Q : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [Group Γ] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup Q] [Module k Q] (RV : Representation k (Γ × Multiplicative ℤ) V) (RQ : Representation k (Γ × Multiplicative ℤ) Q)
    (b : V ⊗[k] V →ₗ[k] Q) (ad : V →ₗ[k] V →ₗ[k] Q) (N : ℕ) (z : Ω), IsPrimitiveRoot z N → 2 ≤ N → RV (1, .ofAdd (N : ℤ)) = 1 →
  Function.Surjective b → Function.Injective ad → (∀ γ x, b (RV.tprod RV γ x) = RQ γ (b x)) → (∀ γ u x, ad (RV γ u) (RV γ x) = RQ γ (ad u x)) →
  ∀ (W : ZMod N → Type) [∀ j, AddCommGroup (W j)] [∀ j, Module Ω (W j)] (RW : ∀ j, Representation Ω Γ (W j)) (e : Ω ⊗[k] V ≃ₗ[Ω] ((j : ZMod N) → W j)),
  (∀ γ x j, e (1 ⊗ₜ RV (γ, 1) x) j = RW j γ (e (1 ⊗ₜ x) j)) → (∀ x j, e (1 ⊗ₜ RV (1, .ofAdd 1) x) j = z ^ j.val • e (1 ⊗ₜ x) j) →
  (∀ i j, Good (((RW i).tprod (RW j)).linHom ((RW 1).tprod (RW (i + j))))) → ∀ nn : Submodule k (V →ₗ[k] Q), (∀ γ, ∀ x ∈ nn, RV.linHom RQ (γ, 1) x ∈ nn) →
  (∀ x ∈ nn, ∃ u, x - RV.linHom RQ (1, .ofAdd 1) x = ad u) → ∀ x ∈ nn, ∀ u, x - RV.linHom RQ (1, .ofAdd 1) x = ad u →
    e (1 ⊗ₜ u) 1 ∈ Submodule.span Ω {w | ∃ u₀, ad u₀ ∈ nn ∧ w = e (1 ⊗ₜ u₀) 1}
def CocycleEigenspaceReduction : Prop := CocycleEigenspaceProperty → RankOneCentraliserCharpoly
def WtOf : Prop := WeilWeightProperties → CocycleEigenspaceProperty → OtherWeightCocyclePrincipal
def ThreePrimesMatrixReduction : Prop := WeilWeightProperties → PadicLogProperties → SixExponentialsThreePrimes → ThreePrimesMatrixProperty
def PowerEigenspaceReduction : Prop := NoSubquotientMapOntoQuotient → PowerEigenspaceRationalPoints

end PadicSections.G.Kal
