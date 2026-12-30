import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Corollary
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

def ST.cor_good : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (w₁ : ℕ) (I : Type) [Finite I]
    (E₀ E : PField p) (V₀ : MatrixFunctionTuple C 𝒦 I) (G₁ : PadicAlgCl p → MatrixFunctionTuple C 𝒦 I → (I → Fin C.N → PadicAlgCl p) → Prop)
    (G₂ : MatrixFunctionTuple C 𝒦 I → Prop), IsGood C w₁ E₀ V₀ G₁ G₂ → E₀ ≤ E →
  ∀ (Z B N : Dom E) (wZ : Z) (ρZ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (zZ : I → Fin C.N → Z.Pt → PadicAlgCl p)
    (wB : B) (ρB : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (zB : I → Fin C.N → B.Pt → PadicAlgCl p)
    (wN : N) (ρN : I → 𝒦.fixingSubgroup → Mat (2 * C.b) N) (zN : I → Fin C.N → N.Pt → PadicAlgCl p)
    (f : Z →+* B) (h : N →+* B),
    IsFam C wZ ρZ zZ → IsFam C wB ρB zB → IsFam C wN ρN zN →
    (∃ b₀ : Z.Pt, b₀.f wZ = 0 ∧ (∀ u s, (ρZ u s).map b₀.f = V₀ u s) ∧ ∀ u, TrueAt C b₀ wZ (ρZ u) (zZ u)) →
    IsFamMap C f wZ ρZ zZ wB ρB zB → IsFamMap C h wN ρN zN wB ρB zB → Function.Injective h →
    ∀ n : N.Pt, G₁ (n.f wN) (fun u s => (ρN u s).map n.f) (fun u i => zN u i n)

def ST.cor_control : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (w₁ : ℕ) (I : Type) [Finite I]
    (G₁ : PadicAlgCl p → MatrixFunctionTuple C 𝒦 I → (I → Fin C.N → PadicAlgCl p) → Prop) (G₂ : MatrixFunctionTuple C 𝒦 I → Prop) (c : ℝ),
    2 * (p ^ 2 - 1) ∣ w₁ →
    (∀ V z, G₁ w₁ V z → (∀ u i, z u i ≠ 0) → (∀ u, c < size C 𝒦 (z u)) → G₂ V) →
  ∀ {E E' : PField p} (X : Dom E') (ρX : 𝒦.fixingSubgroup → Mat (2 * C.b) X) (N : Dom E) (wN : N)
    (ρN : I → 𝒦.fixingSubgroup → Mat (2 * C.b) N) (zN : I → Fin C.N → N.Pt → PadicAlgCl p),
    PartD C ρX w₁ wN ρN zN → (∀ n : N.Pt, G₁ (n.f wN) (fun u s => (ρN u s).map n.f) (fun u i => zN u i n)) →
    ∀ x : I → X.Pt, (∀ u, ∃ α, Roots 𝒦 (pt ρX (x u)) α ∧ ∃ i, c < rsize C 𝒦 w₁ (α i)) →
      G₂ fun u => pt ρX (x u)

end ArtinAllFieldsProofs.CrystallinePath
