import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.BigImageDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.NormalMonoidDichotomy

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix ProPGrothendieck.MonodromyTensorLemmas.K
open scoped Kronecker
section
variable {K m : Type} [Field K] [Fintype m] [DecidableEq m]
def conjugationLieAlgebra (S : Set (Matrix m m K)) : Submodule K (Matrix m m K) := (Submodule.span K ((fun a => a ⊗ₖ a.adjugateᵀ) '' S)).comap ((kroneckerBilinear (R := K)).flip 1 - kroneckerBilinear (R := K) 1 ∘ₗ (transposeLinearEquiv m m K K).toLinearMap)
def IsFixedByTransvections (Ω : Matrix m m K) (D : (Fin 4 → m) → K) : Prop := ∀ v θ, θ = vecMulVec v (v ᵥ* Ω) ∨ -θ = vecMulVec v (v ᵥ* Ω) → tn ![1 + θ, (1 - θ)ᵀ, 1 + θ, (1 - θ)ᵀ] *ᵥ D = D
variable (G : Set (RingAut K × GL m K))
def IsSemilinearIrreducible : Prop := ∀ W : Submodule K (m → K), (∀ g ∈ G, ∀ w ∈ W, g.2.1 *ᵥ (g.1 ∘ w) ∈ W) → W = ⊥ ∨ W = ⊤
def ReducesToTransvectionInvariants : Prop := ∃ (k : Type) (_ : Field k) (_ : CharZero k) (O : Subring K) (ε : O →+* k) (Ω : Matrix m m k), Ωᵀ = -Ω ∧ Ω.det ≠ 0 ∧ ∀ D, (∀ g ∈ G, tn ![g.2.1, g.2⁻¹.1ᵀ, g.2.1, g.2⁻¹.1ᵀ] *ᵥ (g.1 ∘ D) = D) →
  ∃ D' : _ → O, (↑) ∘ D' = D ∧ IsFixedByTransvections Ω (ε ∘ D') ∧ (ε ∘ D' = 0 → D = 0)
def KeepsLineOfBilinearForms : Prop := ∃ B ≠ (0 : Matrix m m K), ∀ g ∈ G, ∃ c : K, g.2.1 * B.map g.1 * g.2.1ᵀ = c • B
end
def subquotientMatrix {R n m : Type} [CommRing R] [Fintype n] [DecidableEq n] (ρ d : n → R) (c : m → n) (i j : n) (b : Matrix n n R) : Matrix m m R := SelectionMatrix₃ R c i * WedgeMatrix₂ ρ * b * (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ
def IsComplementIndexing {n m : Type} (c : m → n) (i j : n) : Prop := i ≠ j ∧ c.Injective ∧ ∀ r, r ∉ Set.range c ↔ r = i ∨ r = j
def ForAllMatrixSizesFromThree (T : ∀ (K m : Type) [Field K] [Fintype m] [DecidableEq m], Prop) : Prop := ∀ (K m : Type) [Field K] [CharZero K] [Fintype m] [DecidableEq m], 3 ≤ Fintype.card m → T K m
def CommutantOfTransvections : Prop := ForAllMatrixSizesFromThree fun K m _ _ _ => ∀ (Ω : Matrix m m K) D, Ωᵀ = -Ω → Ω.det ≠ 0 → IsFixedByTransvections Ω D → ∃ a b c : K, ∀ X, pr D X = a • X + (b * X.trace) • (1 : Matrix m m K) + c • (Ω⁻¹ * Xᵀ * Ω)
def StableSubspaceTrichotomy : Prop := ForAllMatrixSizesFromThree fun K m _ _ _ => ∀ G (M : Submodule K (Matrix m m K)), ReducesToTransvectionInvariants G → 1 ∈ M → (∀ g ∈ G, ∀ a, cj g a ∈ M ↔ a ∈ M) → (∀ a ∈ M, (∀ b ∈ M, (a * b).trace = 0) → a = 0) → M = K ∙ 1 ∨ M = ⊤ ∨ KeepsLineOfBilinearForms G
def NormalMonoidLieAlgebraTrichotomy : Prop := ForAllMatrixSizesFromThree fun K m _ _ _ => ∀ G (N : Submonoid (Matrix m m K)), ReducesToTransvectionInvariants G → IsSemilinearIrreducible G → (∀ g ∈ G, ∀ a, cj g a ∈ N ↔ a ∈ N) → conjugationLieAlgebra (N : Set (Matrix m m K)) = K ∙ 1 ∨ conjugationLieAlgebra (N : Set (Matrix m m K)) = ⊤ ∨ KeepsLineOfBilinearForms G
def FullLieAlgebraImpliesBigAdjointSpan : Prop := ForAllMatrixSizesFromThree fun K m _ _ _ => ∀ N : Submonoid (Matrix m m K), conjugationLieAlgebra (N : Set (Matrix m m K)) = ⊤ → HasBigAdjointSpan (N : Set (Matrix m m K))
def ScalarOrFullLieAlgebraSpecializes : Prop := ForAllMatrixSizesFromThree fun K m _ _ _ => ∀ (R : Type) [CommRing R] [Algebra R K] [IsFractionRing R K] (S : Set (Matrix m m R)), ∃ f ≠ (0 : R), ∀ (k : Type) [Field k] (ev : R →+* k), ev f ≠ 0 →
  (conjugationLieAlgebra ((·.map (algebraMap R K)) '' S) = K ∙ 1 → conjugationLieAlgebra ((·.map ev) '' S) = k ∙ 1) ∧ (conjugationLieAlgebra ((·.map (algebraMap R K)) '' S) = ⊤ → conjugationLieAlgebra ((·.map ev) '' S) = ⊤)
def ScalarNearOneByLogarithms : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N : Type) [Fintype m] [DecidableEq m] [Group N] [TopologicalSpace N] (ρ : N →* Matrix m m ℂ_[p]), Continuous ρ → conjugationLieAlgebra (Set.range ρ) = ℂ_[p] ∙ 1 → ∀ᶠ n in nhds 1, ∃ c : ℂ_[p], ρ n = c • 1
def FrameOverFractionField : Prop := MonodromyTensorLemmas.K.ForAllNonisotropicChains fun _ R I n _ _ _ _ _ _ φ _ _ ρ d => ∀ (K m Γ : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Fintype m] [DecidableEq m] (c : m → n) i j (σ : Γ → RingAut R) (J : Γ → GL n R) (u : Γ → R), Fintype.card I = Fintype.card n → IsComplementIndexing c i j →
  (∀ g, PreservesLinesSemilinearly ρ d (σ g) (J g).1 1 (u g)) → ρ i * d j ≠ 0 ∧ ∃ γ : Γ → RingAut K × GL m K, (∀ g, (∀ x, (γ g).1 (algebraMap R K x) = algebraMap R K (σ g x)) ∧ ∀ w, d ⬝ᵥ w = 0 → ∀ q, q = (fun w => (algebraMap R K (ρ i * d j))⁻¹ • algebraMap R K ∘ ((SelectionMatrix₃ R c i * WedgeMatrix₂ ρ) *ᵥ w)) → q ((J g).1 *ᵥ (σ g ∘ w)) = (γ g).2.1 *ᵥ ((γ g).1 ∘ q w)) ∧
    ((∀ F, IsSaturatedBetween ρ d F → (∀ g, ∀ w ∈ F, (J g).1 *ᵥ (σ g ∘ w) ∈ F) → (∀ w ∈ F, wg ρ w = 0) ∨ ∀ w, d ⬝ᵥ w = 0 → w ∈ F) → IsSemilinearIrreducible (.range γ)) ∧
    ((∀ y δ (f q : R), y = ![true, false, true, false] → f ≠ 0 → q ≠ 0 → IsPrimitiveVector₂ δ → IsSlotTensor ρ d y δ → (∀ g, (u g ^ 2 * σ g f * q) • ac y (J g) *ᵥ (σ g ∘ δ) = (1 ^ 2 * f * σ g q) • δ) → od φ δ ≤ 4 ∧ (φ f).order = (φ q).order) → ReducesToTransvectionInvariants (.range γ)) ∧
    (KeepsLineOfBilinearForms (.range γ) → ∃ δ, IsPrimitiveVector₂ δ ∧ IsSlotTensor ρ d ![true, true] δ ∧ ∀ g, ∃ a ≠ (0 : R), ∃ b : R, a • ac ![true, true] (J g) *ᵥ (σ g ∘ δ) = b • δ)
def TrichotomyImplications : Prop := (CommutantOfTransvections → StableSubspaceTrichotomy) ∧ (StableSubspaceTrichotomy → NormalMonoidLieAlgebraTrichotomy)
end ProPGrothendieck.BigImage₂
