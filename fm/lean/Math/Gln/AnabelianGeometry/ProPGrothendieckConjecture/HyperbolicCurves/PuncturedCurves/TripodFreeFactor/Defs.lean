import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
open ProPGrothendieck.CurveFamilyReduction (Ine)
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C : Set (ValuationSubring L))
def openKernelUnramifiedOutside {T : Type} [Group T] (t : ProPGrothendieck.Ge L →* T) : Prop := IsOpen (t.ker : Set (ProPGrothendieck.Ge L)) ∧ ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → ∀ s : ProPGrothendieck.Ge L, Ine s.1 V → t s = 1
def isFreeBasisUnramifiedOutside {n : ℕ} (z : Fin n → ProPGrothendieck.Ge L) : Prop := ∀ (T : Type) [Group T] [Finite T] (a : Fin n → T), ∃! t : ProPGrothendieck.Ge L →* T, openKernelUnramifiedOutside L C t ∧ t ∘ z = a
end
def holdsForPuncturedCurves (T : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω), Set (ValuationSubring L) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] C,
    Nonempty (AlgebraicClosure K →+* PadicAlgCl p) → L.FG → Algebra.trdeg K L = 1 → C.Finite → T K Ω L C
def DJb : Prop := holdsForPuncturedCurves fun K Ω _ _ _ L C => Cn' L C 2 → ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∈ C → ∃ (r : ℕ) (z : Fin (r + 1) → ProPGrothendieck.Ge L), Ine (z 0).1 V ∧ isFreeBasisUnramifiedOutside L C z
def DJt : Prop := holdsForPuncturedCurves fun K Ω _ _ _ _ _ => ∀ (t : Ω) E, IsThreePointSet (K := K) t E → ∃ z : Fin 2 → ProPGrothendieck.Ge K⟮t⟯, isFreeBasisUnramifiedOutside _ E z
def DJg : Prop := holdsForPuncturedCurves fun K Ω _ _ _ L C => ∀ V, IsPlaceTrivialOnConstants K V → ∃ (x u : Ω) (n : ℕ) (S B : Finset Ω), (∀ a ∈ S, IsAlgebraic K a) ∧ (∀ a ∈ B, IsAlgebraic K a) ∧ 0 ∈ B ∧
  x ∈ Subfield.closure ((L : Set Ω) ∪ S) ∧ u ∈ Subfield.closure ((L : Set Ω) ∪ S) ∧ x ≠ 0 ∧ V.valuation x < 1 ∧ n ≠ 0 ∧ V.valuation x = V.valuation u ^ n ∧
  (∀ V', IsPlaceTrivialOnConstants K V' → V'.valuation x < 1 → (∃ g ∈ ProPGrothendieck.Ge L, ∀ z, g z ∈ V' ↔ z ∈ V) ∧
    ∀ σ : Ω ≃+* Ω, (∀ a, IsAlgebraic K a → σ a = a) → σ u = u → V'.valuation (σ x) < 1 → ∀ f ∈ L, σ f = f) ∧
  (∀ V', IsPlaceTrivialOnConstants K V' → (∀ b ∈ B, V'.valuation (x - b) = 1) → V'.comap (algebraMap L Ω) ∉ C ∧ ∀ σ : Ω ≃+* Ω, (∀ a, IsAlgebraic K a → σ a = a) → σ x = x → Ine σ V' → ∀ f ∈ L, σ f = f) ∧
  ∀ V₁ V₂, IsPlaceTrivialOnConstants K V₁ → IsPlaceTrivialOnConstants K V₂ → ¬ V₁.valuation x < 1 → ¬ V₂.valuation x < 1 → V₁.comap (algebraMap L Ω) ≠ V₂.comap (algebraMap L Ω) →
    ∃ f ∈ Subfield.closure ((L : Set Ω) ∪ {a | IsAlgebraic K a}), (∀ V', IsPlaceTrivialOnConstants K V' → ¬ V'.valuation x < 1 → f ∈ V') ∧ V₁.valuation f < 1 ∧ ¬ V₂.valuation f < 1
def djK (T : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω], ValuationSubring K → Ω → K → Subgroup (Ω ≃ₐ[K] Ω) → Prop) : Prop :=
  ∀ (K Ω : Type) [Field K] [CharZero K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (O : ValuationSubring K) (x : Ω) (ρ : K) (B : Finset K) (U : Subgroup (Ω ≃ₐ[K] Ω)),
    (∀ n : ℕ, n ≠ 0 → O.valuation n = 1) → Transcendental K x → Algebra.IsAlgebraic K⟮x⟯ Ω → ρ ≠ 0 → O.valuation ρ < 1 → 0 ∈ B → (∀ b ∈ B, b ∈ O ∧ ∀ b' ∈ B, O.valuation (b - b') < 1 → b = b') →
    (∀ γ ∈ U, γ x = x) → (∃ A : Finset Ω, ∀ γ : Ω ≃ₐ[K] Ω, γ x = x → (∀ a ∈ A, γ a = a) → γ ∈ U) →
    (∀ P : ValuationSubring Ω, P ≠ ⊤ → (∀ a, algebraMap K Ω a ∈ P) → (∀ b, b ∈ B ∨ b = ρ → P.valuation (x - algebraMap K Ω b) = 1) → ∀ γ : Ω ≃ₐ[K] Ω, γ x = x → Ine γ P → γ ∈ U) → T K Ω O x ρ U
def DJa : Prop := djK fun K Ω _ _ _ O x ρ U => ∀ (T : Ω) (Y : ValuationSubring Ω → Prop) (R W : ValuationSubring Ω),
  (T = x ∧ ∀ W', Y W' ↔ W'.comap (algebraMap K Ω) = O ∧ ¬ W'.valuation x < 1) ∨ (T = x / algebraMap K Ω ρ ∧ ∀ W', Y W' ↔ W'.comap (algebraMap K Ω) = O ∧ T ∈ W') → SurfaceActionWeightCriterion.LiesOverGaussPoint O T R → W < R → Y W →
  ∃ P W' : ValuationSubring Ω, P ≠ ⊤ ∧ (∀ a, algebraMap K Ω a ∈ P) ∧ W' ≤ P ∧ Y W' ∧ (∀ f, (∀ γ ∈ U, γ f = f) → (∀ W'', Y W'' → f ∈ W'') → (W.valuation f < 1 ↔ W'.valuation f < 1)) ∧
    ∀ γ : Ω ≃ₐ[K] Ω, γ x = x → SurfaceActionWeightCriterion.PreservesValuationSubring₃ γ R → SurfaceActionWeightCriterion.PreservesValuationSubring₃ γ W → ∃ u ∈ U, Ine ⇑(γ * u) P
def DJn : Prop := djK fun K Ω _ _ _ O x ρ U => ∀ (H : Subgroup (Ω ≃ₐ[K] Ω)) (Y : ValuationSubring Ω → ValuationSubring Ω → Prop) R W,
  (∀ R W, Y R W ↔ SurfaceActionWeightCriterion.LiesOverGaussPoint O x R ∧ W ≤ R ∧ W.comap (algebraMap K Ω) = O ∧ W.valuation x < 1) → U ≤ H → (∀ γ ∈ H, γ x = x) → Y R W →
  (∀ R' W', Y R' W' → ∃ h ∈ H, ∀ z, (h z ∈ R' ↔ z ∈ R) ∧ (h z ∈ W' ↔ z ∈ W)) →
  ∃ R', SurfaceActionWeightCriterion.LiesOverGaussPoint O (x / algebraMap K Ω ρ) R' ∧ (∀ γ : Ω ≃ₐ[K] Ω, γ x = x → SurfaceActionWeightCriterion.PreservesValuationSubring₃ γ R → SurfaceActionWeightCriterion.PreservesValuationSubring₃ γ W → ∃ u ∈ U, SurfaceActionWeightCriterion.PreservesValuationSubring₃ ⇑(γ * u) R') ∧ ∀ S, U ≤ S → (∀ γ ∈ H, SurfaceActionWeightCriterion.PreservesValuationSubring₃ γ R ∨ SurfaceActionWeightCriterion.PreservesValuationSubring₃ γ R' → γ ∈ S) → H ≤ S
end ProPGrothendieck.HyperbolicCurves
