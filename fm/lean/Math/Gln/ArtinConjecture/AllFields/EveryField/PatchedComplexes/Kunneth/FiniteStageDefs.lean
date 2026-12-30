import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BoundaryValueDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedKunneth
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p M n n' : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)} (b : Bool)

variable (n n' S) in
structure IsStageOf {Y Y' P Q : ArtinAllFields.OperatorCalculus.Cx R} (res : Y ⟶ Y') (op : Oper (n + n') R X S → (Y ⟶ Y)) (op₁ : Oper n R X S → (P ⟶ P)) (op₂ : Oper n' R X S → (Q ⟶ Q))
    (Bd : Oper (n + n') R X S → ℕ → (ℕ → Oper n R X S) → (ℕ → Oper n' R X S) → Prop) (Loc : Oper (n + n') R X S → Filter (BdVal n n' R X S) → Prop) : Prop where
  lin₁ : IsLinearMap R op₁
  lin₂ : IsLinearMap R op₂
  proj : ∀ k, Module.Projective R (P.X k) ∧ Module.Projective R (Q.X k) ∧ Module.Projective R (Y'.X k)
  face : ∃ (Z : ArtinAllFields.OperatorCalculus.Cx R) (ι : Z ⟶ Y) (e : (P ⊗ Q)⟦(deg K * (n * n') : ℤ)⟧ ⟶ Z), IsHomotopyEquivalence e ∧
    (∀ k, Function.Injective (ι.f k).hom ∧ Function.Exact (ι.f k).hom (res.f k).hom ∧ Function.Surjective (res.f k).hom) ∧
    ∀ T : Oper (n + n') R X S, ∃ f, f ≫ ι = ι ≫ op T ∧ (∀ len T₁ T₂, Bd T len T₁ T₂ →
      ArtinAllFields.OperatorCalculus.Htpy (e ≫ f) ((∑ a ∈ Finset.range len, op₁ (T₁ a) ⊗ₘ op₂ (T₂ a))⟦(deg K * (n * n') : ℤ)⟧' ≫ e)) ∧
      ∀ 𝔉, 𝔉.NeBot → Loc T 𝔉 → ∃ G : P ⊗ Q ⟶ P ⊗ Q, ArtinAllFields.OperatorCalculus.Htpy (e ≫ f) (G⟦(deg K * (n * n') : ℤ)⟧' ≫ e) ∧
        ∀ k v, ∀ᶠ t in 𝔉, ((∑ a ∈ Finset.range t.1, op₁ (t.2.1 a) ⊗ₘ op₂ (t.2.2 a)).f k).hom v = (G.f k).hom v

variable (n n' S) in
abbrev IsStage {Y Y' P Q : ArtinAllFields.OperatorCalculus.Cx R} (res : Y ⟶ Y') (op : Oper (n + n') R X S → (Y ⟶ Y)) (op₁ : Oper n R X S → (P ⟶ P)) (op₂ : Oper n' R X S → (Q ⟶ Q))
    (𝒵₁ 𝒵₂ : Set ((Af K)ˣ × R)) (Bd : Oper (n + n') R X S → ℕ → (ℕ → Oper n R X S) → (ℕ → Oper n' R X S) → Prop := fun _ _ _ _ => False) : Prop :=
  IsStageOf n n' X S res op op₁ op₂ Bd (Oper.HasBdLoc b 𝒵₁ 𝒵₂)

end ArtinAllFields.EF.Sh.PatchedKunneth
