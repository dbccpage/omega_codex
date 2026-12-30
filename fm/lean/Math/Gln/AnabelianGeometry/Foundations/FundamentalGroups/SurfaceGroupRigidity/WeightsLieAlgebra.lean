import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.CompletedAlgebra
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Eigenspaces

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal FrattiniFrame Matrix

def sg {g : ℕ} (a : J g) : ℤ := if a.2 then 1 else -1
def fl {g : ℕ} {i₀ : Fin g} (a : I0 i₀) : I0 i₀ := ⟨(a.1.1, !a.1.2), a.2⟩
def HermitianElementaryMatrix {R : Type} [Ring R] {g : ℕ} {i₀ : Fin g} (i k : I0 i₀) (y y' : R) : Matrix (I0 i₀) (I0 i₀) R :=
  single i k y + single (fl k) (fl i) ((sg i.1 * sg k.1) • y')
variable {l g : ℕ} [Fact l.Prime] {A : Type} [Ring A] [Algebra (Kb l) A] {i₀ : Fin g}
def Fst (U : CompletedSurfaceGroupAlgebra l g A) (s : ℕ) (φ : A ≃ₐ[Kb l] A) (P : (Matrix (I0 i₀) (I0 i₀) A)ˣ) (Y : Matrix (I0 i₀) (I0 i₀) A) : Prop := (∀ i j, Y i j ∈ U.Fi s) ∧
  ∀ (n : ℕ) (Z : Matrix (I0 i₀) (I0 i₀) A), (∀ i j, Z i j ∈ U.Fi n) → ∀ i j, (P.1 * Z.map φ * P⁻¹.1 - Z - (Y * Z - Z * Y)) i j ∈ U.Fi (n + s + 1)
def dag (cj : Kb l ≃ₐ[ℚ_[l]] Kb l) (Y : Matrix (I0 i₀) (I0 i₀) (Kb l)) : Matrix (I0 i₀) (I0 i₀) (Kb l) :=
  of fun a b => (sg a.1 * sg b.1) • cj (Y (fl b) (fl a))
def IsTracelessHermitian (cj : Kb l ≃ₐ[ℚ_[l]] Kb l) (z : Kb l) (Y : Matrix (I0 i₀) (I0 i₀) (Kb l)) : Prop :=
  dag cj Y = Y ∧ Y.trace = 0 ∧ ∀ i j, Y i j ∈ IntermediateField.adjoin ℚ_[l] {z}
def DenseOnTracelessHermitian {Γ : Type} [Group Γ] (cj : Kb l ≃ₐ[ℚ_[l]] Kb l) (z : Kb l) (P₀ : Γ →* Matrix (I0 i₀) (I0 i₀) (Kb l)) : Prop :=
  ∀ (n : ℕ) (Y Z : Fin n → Matrix (I0 i₀) (I0 i₀) (Kb l)), LinearIndependent (Kb l) Y → (∀ a, IsTracelessHermitian cj z (Y a) ∧ IsTracelessHermitian cj z (Z a)) →
    ∃ r : Γ →₀ ℚ_[l], (r.sum fun _ c => c) = 0 ∧ ∀ a, (r.sum fun γ c => c • (P₀ γ * Y a * P₀ γ⁻¹)) = Z a
def DegreeOneTermsReached : Prop := ∀ (l g : ℕ) [Fact l.Prime] (i₀ : Fin g) (G ι Q : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Fintype ι] [DecidableEq ι] [Fintype Q] (cj : Kb l ≃ₐ[ℚ_[l]] Kb l) (z : Kb l) (ρ : G →* Matrix (J g) (J g) ℤ_[l]) (ρU : G →* Matrix ι ι ℤ_[l])
    (P₀ : G →* Matrix (I0 i₀) (I0 i₀) (Kb l)) (P₁ : G → J g → Matrix (I0 i₀) (I0 i₀) (Kb l)) (de : G → Q → Kb l) (G₁ : Subgroup G),
  2 ≤ g → cj z * z = 1 → Continuous ρ → Continuous ρU → Continuous P₀ → Continuous P₁ → Continuous de →
  (∀ γ i j, P₀ γ i j ∈ IntermediateField.adjoin ℚ_[l] {z} ∧ ∀ b, P₁ γ b i j ∈ IntermediateField.adjoin ℚ_[l] {z}) →
  (∀ γ δ b, P₁ (γ * δ) b = P₁ γ b * P₀ δ + P₀ γ * ∑ a, algebraMap ℤ_[l] (Kb l) (ρ γ b a) • P₁ δ a) →
  (∀ γ, γ ∈ G₁ ↔ ρ γ = 1 ∧ ∃ c : Kb l, P₀ γ = c • 1) → (∀ γ ∈ G₁, (∀ δ ∈ G₁, de (γ * δ) = de γ + de δ) ∧ (∀ δ, ρ δ = 1 → de (δ * γ * δ⁻¹) = de γ) ∧
    ∀ b, ∃ c : Kb l, dag cj (P₀ γ⁻¹ * P₁ γ b) = P₀ γ⁻¹ * P₁ γ b + c • 1) → (∀ γ, ρU γ = 1 → γ ∈ G₁) →
  DenseOnTracelessHermitian cj z (P₀.comp (MonoidHom.toHomUnits ρ).ker.subtype) → (∀ e : J g → Kb l, e ≠ 0 → ∃ γ, ρ γ = 1 ∧
    (∑ b, e b • P₁ γ b).trace * (P₀ γ⁻¹).trace ≠ (P₀ γ).trace * (P₀ γ⁻¹ * (∑ b, e b • P₁ γ b) * P₀ γ⁻¹).trace) →
  (∃ (γ : G) (p : ℕ) (w w₀ w₁ : ℤ), 2 ≤ p ∧ w₁ ≠ 0 ∧ RootsHaveWeilWeight ((ρU γ).map (algebraMap ℤ_[l] (Kb l))).charpoly p w ∧ RootsHaveWeilWeight (P₀ γ).charpoly p w₀ ∧
    RootsHaveWeilWeight ((ρ γ).map (algebraMap ℤ_[l] (Kb l))).charpoly p w₁) → ∀ (i k : I0 i₀) (y : T0 l g), i ≠ k → ∃ (j : ℕ) (γ : G), γ ∈ G₁ ∧ de γ = 0 ∧
    ∀ b, ∃ c : Kb l, P₀ γ⁻¹ * P₁ γ b = ((l : Kb l) ^ j * algebraMap ℤ_[l] (Kb l) (y b)) • HermitianElementaryMatrix i k (1 : Kb l) 1 + c • 1
def lin (U : CompletedSurfaceGroupAlgebra l g A) (y : T0 l g) : A := ∑ b, algebraMap ℤ_[l] (Kb l) (y b) • U.xi b
variable {F E : Type} [Group F] [TopologicalSpace F] [Group E]
def K1o (U : CompletedSurfaceGroupAlgebra l g A) (α : E →* MulAut F) (ab : F → T0 l g) (t : Tor l (T0 l g)) (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ) : Prop :=
  ∀ (i k : I0 i₀) (y : T0 l g), i ≠ k → ∃ (j : ℕ) (e : E), FixesTorsionCharacter ab t (α e) ∧ Fst U 1 (φ (α e)) (P (α e)) ((l : Kb l) ^ j • HermitianElementaryMatrix i k (lin U y) (lin U y))
def K3o (U : CompletedSurfaceGroupAlgebra l g A) (α : E →* MulAut F) (ab : F → T0 l g) (t : Tor l (T0 l g)) (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ) : Prop :=
  ∀ (T : Type) [Fintype T] (i k : T → I0 i₀) (p v q : T → T0 l g), (∀ τ, i τ ≠ k τ) → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ e : E, FixesTorsionCharacter ab t (α e) ∧ Fst U 3 (φ (α e)) (P (α e))
    ((l : Kb l) ^ j • ∑ τ, HermitianElementaryMatrix (i τ) (k τ) (lin U (p τ) * lin U (v τ) * lin U (q τ)) (lin U (q τ) * lin U (v τ) * lin U (p τ)))
def K0o (U : CompletedSurfaceGroupAlgebra l g A) (α : E →* MulAut F) (ab : F → T0 l g) (t : Tor l (T0 l g)) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ) : Prop :=
  ∃ (e : E) (j : ℕ) (R N : Matrix (J g) (J g) ℤ_[l]) (c : Kb l), FixesTorsionCharacter ab t (α e) ∧ (∀ f, ab (α e f) = R *ᵥ ab f) ∧ IsCongruentOneModPow₂ 2 R ∧ IsNilpotent N ∧
    IsMatrixLogarithm₂ R ((l : ℤ_[l]) ^ j • 1 + N) ∧ ∀ a b, ((P (α e)).1 - c • 1) a b ∈ U.Fi 1
def ImageLieAlgebraWeights : Prop := ∀ (l g : ℕ) [Fact l.Prime] (F E : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E] (α : E →* MulAut F) (x : J g → F)
    (ab : F → T0 l g) (t : Tor l (T0 l g)) (i₀ : Fin g) (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (m : F →* Aˣ)
    (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ), IsSurfacePresentation₂ l x ab → IsSupportedAtOneLetter i₀ t → IsMagnusEmbeddingMap U x m → CocycleActionProperties U x ab t m i₀ φ P → 6 ≤ g → K1o U α ab t φ P → K3o U α ab t φ P
def AuxiliaryStatementOne : Prop := ∀ (l g : ℕ) [Fact l.Prime] (N : Matrix (J g) (J g) ℤ_[l]) (k : ℕ), IsNilpotent N →
  N * (of fun a b => (StandardSymplecticEntry a b : ℤ_[l])) + (of fun a b => (StandardSymplecticEntry a b : ℤ_[l])) * Nᵀ = 0 → ∃ (Q N' : Matrix (J g) (J g) ℤ_[l]) (r : ℕ),
    Qᵀ * (of fun a b => (StandardSymplecticEntry a b : ℤ_[l])) * Q = (l : ℤ_[l]) ^ r • (of fun a b => (StandardSymplecticEntry a b : ℤ_[l])) ∧ Qᵀ * N = (l : ℤ_[l]) ^ k • N' * Qᵀ
def CyclotomicUniformizerExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (z : Kb l) (m : ℕ), IsPrimitiveRoot z (l ^ (m + 1)) → ∃ (ϖ : PadicIntAdjoin₂ z) (e : ℕ), (ϖ : Kb l) = z - 1 ∧ 1 ≤ e ∧
  Associated (ϖ ^ e) (l : PadicIntAdjoin₂ z) ∧ (∀ c : PadicIntAdjoin₂ z, ∃ (n : ℤ) (c' : PadicIntAdjoin₂ z), c = n + ϖ * c') ∧ IsAdicComplete (Ideal.span {ϖ}) (PadicIntAdjoin₂ z) ∧ ¬ IsUnit ϖ ∧
  (∀ y ∈ IntermediateField.adjoin ℚ_[l] {z}, ‖y‖ ≤ 1 ↔ y ∈ PadicIntAdjoin₂ z) ∧ ∃ cj : Kb l ≃ₐ[ℚ_[l]] Kb l, cj z * z = 1

end OuterAction₂
end G
end PadicSections
