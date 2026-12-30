import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
def ImageFixingSubgroup₂ {A : Type} (f : A → Ω) : Subgroup (RatGaloisGroup Ω) := ⨅ a, MulAction.stabilizer _ (f a)
variable (Φ : Fr p Ω) (H L K : Subgroup (RatGaloisGroup Ω)) (h : RatGaloisGroup Ω → RatGaloisGroup Ω)
def Fr.GaloisNoNewWeight : Prop := ∀ V (z : RatGaloisGroup Ω → ℤ_[p]) z', z' = (fun x => algebraMap ℚ_[p] ℂ_[p] (z x)) → H ≤ V → V ≤ L → IsFiniteRankAdditiveMap V z' → Set.range (Φ.a (z' ∘ h)) ⊆ Set.range (Φ.a z')
def Fr.GaloisLocallyInduced : Prop := ∀ i, ∃ (β : RatGaloisGroup Ω) (J : Subgroup (RatGaloisGroup Ω)), J.relIndex (Φ.w.inertia (RatGaloisGroup Ω)) ≠ 0 ∧ ∀ x ∈ J, i⁻¹ * x * i ∈ K ∧ (h (i⁻¹ * x * i))⁻¹ * (β⁻¹ * x * β) ∈ H
def Fr.RealPlaceOrThreePlaces : Prop := (∃ L₀ ≥ L, (∀ l ∈ L₀, ∀ x ∈ H, l * x * l⁻¹ ∈ H) ∧ ∃ g, g * Φ.c * g⁻¹ ∈ L₀) ∨ ∃ t : Fin 3 → RatGaloisGroup Ω, ∀ i j, ∀ d ∈ Φ.D, (t j)⁻¹ * d * t i ∈ H → i = j
def LiftsGaloisHomAlong {K L M : Type} [Field K] [Algebra K Ω] [Field L] [Field M] [Algebra L M] (e : M → Ω) (f : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[L] M)) : Prop :=
  ∀ x (g : RatGaloisGroup Ω), (∀ z, g z = x z) → ∀ m, h g (e m) = e (f x m)
end
def ForallFixingSubgroups (T : ∀ (p : ℕ) [Fact p.Prime] (Ω L N : Type) [Field Ω] [Algebra ℚ Ω] [Field L] [NumberField L] [Field N] [Algebra L N] (M : IntermediateField L N), (M →+* Ω) → (H L' : Subgroup (RatGaloisGroup Ω)) → Prop) : Prop :=
  KummerCharacters₂.E.ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ (L N : Type) [Field L] [NumberField L] [Field N] [Algebra L N] [IsAlgClosure L N] (M : IntermediateField L N) (e : M →+* Ω), T p Ω L N M e (ImageFixingSubgroup₂ e) (ImageFixingSubgroup₂ (e ∘ algebraMap L M))
def ForallLiftedGaloisHoms (T : ∀ (p : ℕ) [Fact p.Prime] (Ω K L M : Type) [Field Ω] [Algebra ℚ Ω] [Field K] [NumberField K] [Algebra K Ω] [Field L] [NumberField L] [Field M] [Algebra L M], (M →+* Ω) →
    ((Ω ≃ₐ[K] Ω) →* (M ≃ₐ[L] M)) → (H L' K' : Subgroup (RatGaloisGroup Ω)) → Prop) : Prop := ForallFixingSubgroups fun p _ Ω L _ _ _ _ _ _ _ M e H L' =>
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K Ω] (f : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[L] M)), IsGalois L M → IsCharacterClosedField p M → Continuous f → T p Ω K L M e f H L' (ImageFixingSubgroup₂ (algebraMap K Ω))
def T0 : Prop := ForallFixingSubgroups fun p _ Ω L _ _ _ _ _ _ _ M e H L' => (IsCharacterClosedField p M → IsCharacterClosedSubgroup p H) ∧ IsOpen (L' : Set (RatGaloisGroup Ω)) ∧ (∀ j : M →+* Ω, ∃ β : RatGaloisGroup Ω, ∀ m, j m = β (e m)) ∧ (∀ z, (∀ g ∈ H, g z = z) → z ∈ Set.range e) ∧
  (IsGalois L M → ∃ r : L' →* (M ≃ₐ[L] M), IsOpenQuotientMap r ∧ ∀ g m, e (r g m) = g.1 (e m))
def T1 : Prop := ForallLiftedGaloisHoms fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ e f H L' K' => (∃ h, LiftsGaloisHomAlong h e f) ∧ ∀ h, LiftsGaloisHomAlong h e f → IsContinuousHomToQuotient p H L' K' h
def T2 : Prop := ForallFixingSubgroups fun p _ Ω _ _ _ _ _ _ _ _ M _ H L' => IsNormalOverRealSubfield M ∨ P3 p M → ∀ Φ : Fr p Ω, Φ.RealPlaceOrThreePlaces H L'
def T3 : Prop := ForallLiftedGaloisHoms fun p _ Ω _ _ _ _ _ _ _ _ _ _ _ _ e f H _ K' => ∀ h, LiftsGaloisHomAlong h e f → ∀ Φ : Fr p Ω, Lc p f ↔ Φ.GaloisLocallyInduced H K' h
def T4 : Prop := ForallLiftedGaloisHoms fun p _ Ω _ _ _ _ _ _ _ _ _ _ _ _ e f H L' _ => ∀ h, LiftsGaloisHomAlong h e f → ∀ Φ : Fr p Ω, HasNoNewWeight f Φ.lg ↔ Φ.GaloisNoNewWeight H L' h
def OfT : Prop := (T0 → T1 ∧ T2 ∧ T3) ∧ (T0 → WeightsExistUnique → T4) ∧ (T0 → T1 → T2 → T3 → T4 → WeightDataExists → FamilyPullback₂ → InertiaAgreementStatement → WeightOrInertiaCases → LC → HomFromEmbeddingConverse ∧ (LocalHomCoreStatement → HomFromEmbedding)) ∧ (T0 → WeightDataExists → InertiaAgreementStatement → NormalizedSubgroupStatement → GaloisIsomorphismStatement ∧ NoAbelianNormalTrivialInertiaCentraliser ∧ (HomFromEmbedding → SinglePlaceOverP))
end ProPGrothendieck.NumberFieldCase₂
