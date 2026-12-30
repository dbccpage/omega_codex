import Gln.AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField

namespace PadicSections
namespace G
namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section
abbrev CurvePlacePredicate (n : ℕ) (σ μ : Type) : Type 1 := ∀ (k : Type) [Field k] (X : Cu k n), (σ → HPlace k X.L) → (μ → k) → Prop
def IsUltralimitCurve {k : Type} [Field k] {n : ℕ} (g : ℕ) (U : Ultrafilter ℕ) (X : ℕ → Cu k n) (Y : Cu (UltralimitFunctionField.UP U fun _ => k) n)
    (io : Y.L →ₐ[UltralimitFunctionField.UP U fun _ => k] UltralimitFunctionField.UP U fun i => (X i).L) (pl : (∀ i, HPlace k (X i).L) → HPlace (UltralimitFunctionField.UP U fun _ => k) Y.L) : Prop :=
  IsHyperbolicCurveData _ Y.L Y.A g Y.S ∧ Set.range io = UltralimitFunctionField.BoundedDegreeClasses (k := fun _ => k) (L := fun i => (X i).L) U ∧ (∀ P x, x ∈ (pl P).1 ↔ io x ∈ UltralimitFunctionField.limitPlaceSet (U := U) P) ∧
  Function.Surjective pl ∧ (∀ P Q, pl P = pl Q ↔ ∀ᶠ i in (U : Filter ℕ), P i = Q i) ∧ ∀ c, Y.S c = pl fun i => (X i).S c
def StableUnderIsoAndLimits (g : ℕ) {n : ℕ} {σ μ : Type} (Pq : CurvePlacePredicate n σ μ) : Prop :=
  (∀ (k k' : Type) [Field k] [Field k'] [IsAlgClosed k] [IsAlgClosed k'] (X : Cu k n) (X' : Cu k' n), IsHyperbolicCurveData k X.L X.A g X.S →
    IsHyperbolicCurveData k' X'.L X'.A g X'.S → ∀ (s : k ≃+* k') (θ : X.L ≃+* X'.L), IsLabelledHomOver X X' s θ → ∀ u u' t,
    (∀ a f, f ∈ (u a).1 ↔ θ f ∈ (u' a).1) → Pq k X u t → Pq k' X' u' (s ∘ t)) ∧
  ∀ (k : Type) [Field k] [IsAlgClosed k] (U : Ultrafilter ℕ) (X : ℕ → Cu k n), (∀ i, IsHyperbolicCurveData k (X i).L (X i).A g (X i).S) →
    ∀ Y io pl, IsUltralimitCurve g U X Y io pl → ∀ (u : σ → ∀ i, HPlace k (X i).L) (t : μ → ℕ → k),
    Pq _ Y (fun a => pl (u a)) (fun a => UltralimitFunctionField.mk U (t a)) ↔ ∀ᶠ i in (U : Filter ℕ), Pq k (X i) (fun a => u a i) fun a => t a i
def Q0 : Prop := ∀ (g n : ℕ) (k : Type) [Field k] [IsAlgClosed k] (U : Ultrafilter ℕ) (X : ℕ → Cu k n),
  (∀ i, IsHyperbolicCurveData k (X i).L (X i).A g (X i).S) → IsAlgClosed (UltralimitFunctionField.UP U fun _ => k) ∧ ∃ Y io pl, IsUltralimitCurve g U X Y io pl
def Q1 : Prop := ∀ (g n : ℕ) (σ μ σ' μ' : Type), (∀ Pq : CurvePlacePredicate n σ μ, StableUnderIsoAndLimits g Pq → StableUnderIsoAndLimits g (fun k _ X u t => ¬ Pq k X u t) ∧
    ∀ (e : σ → σ') (e' : μ → μ'), StableUnderIsoAndLimits g (fun k _ X u t => Pq k X (u ∘ e) (t ∘ e') : CurvePlacePredicate n σ' μ')) ∧
  (∀ (ι : Type) [Finite ι] (Pq : ι → CurvePlacePredicate n σ μ), (∀ ν, StableUnderIsoAndLimits g (Pq ν)) → StableUnderIsoAndLimits g fun k _ X u t => ∀ ν, Pq ν k X u t) ∧
  (∀ Pq : CurvePlacePredicate n (σ ⊕ σ') (μ ⊕ μ'), StableUnderIsoAndLimits g Pq → StableUnderIsoAndLimits g fun k _ X u t => ∃ u' t', Pq k X (Sum.elim u u') (Sum.elim t t')) ∧
  (∀ a a' : Fin n ⊕ σ, StableUnderIsoAndLimits g (fun _ _ X u _ => Sum.elim X.S u a = Sum.elim X.S u a' : CurvePlacePredicate n σ μ)) ∧
  ∀ F : MvPolynomial μ ℤ, StableUnderIsoAndLimits g (fun _ _ _ _ t => MvPolynomial.aeval t F = 0 : CurvePlacePredicate n σ μ)
def Q2 : Prop := ∀ g n s j : ℕ, 2 * g + 2 ≤ s + n → StableUnderIsoAndLimits g (fun _ _ X u t => ∃ x, IsAdditionalMarkingBasis X g (u ∘ some) x (t ∘ some) ∧
  ValAt (u none) (x j) (t none) : CurvePlacePredicate n (Option (Fin (s + 1))) (Option (CanonicalBasisIndex g (s + n))))
def Q3 : Prop := ∀ g n 𝓛 (N : ℕ), StableUnderIsoAndLimits g (fun _ _ X u _ => u ∈ TT X g 𝓛 : CurvePlacePredicate n _ Empty) ∧
  StableUnderIsoAndLimits g (fun _ _ X _ _ => (TT X g 𝓛).encard = N : CurvePlacePredicate n Empty Empty) ∧ StableUnderIsoAndLimits g (fun _ _ X _ c => IsChowFormCode X g 𝓛 N c : CurvePlacePredicate n Empty _)
def LimitInseparableSetsConstructible : Prop := ∀ p : ℕ, p.Prime → ∀ (k ι I : Type) [Field k] [IsAlgClosed k] [CharP k p] [Finite ι] (a : I → ι → k) (Z : Set I),
  (∀ (U : Ultrafilter ℕ) (s t : ℕ → I) (θ : (UltralimitFunctionField.UP U fun _ => k) ≃+* UltralimitFunctionField.UP U fun _ => k), (U : Filter ℕ) ≤ Filter.cofinite →
    (∀ c, θ (UltralimitFunctionField.mk U fun i => a (s i) c) = UltralimitFunctionField.mk U fun i => a (t i) c) → (∀ i, s i ∈ Z) → ∃ i, t i ∈ Z) →
  ∃ (T : Finset (Finset (MvPolynomial ι ℤ) × MvPolynomial ι ℤ)), ∀ i, i ∈ Z ↔
    ∃ q ∈ T, (∀ F ∈ q.1, MvPolynomial.aeval (a i) F = 0) ∧ MvPolynomial.aeval (a i) q.2 ≠ 0
def UniformBoundStatement : Prop := ∀ p g n : ℕ, p.Prime → ∃ B : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p], PadicSections.V.IsAlgebraicOverFiniteField k →
  ∀ X : Cu k n, IsHyperbolicCurveData k X.L X.A g X.S → {θ : X.L ≃+* X.L | IsLabelledHomOver X X (RingHom.id k) θ}.encard ≤ B
def S1 : Prop := ∀ p g n : ℕ, p.Prime → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p], PadicSections.V.IsAlgebraicOverFiniteField k → ∀ X : ℕ → Cu k n,
  (∀ i, IsHyperbolicCurveData k (X i).L (X i).A g (X i).S) → ∃ 𝓛, ∃ N : ℕ, 1 ≤ N ∧ {i | (TT (X i) g 𝓛).encard = N}.Infinite

end
end AdditionalMarkingTuples
end G
end PadicSections
