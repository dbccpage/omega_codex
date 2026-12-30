import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.RecurrencesAndSeparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces

def St_e5a : Prop := ∀ (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M] [IsGalois F M] (o : K →ₐ[F] M) (N N₁ : ℕ) S (S₀ : Finset (Pl F)) S₁ (SM : Finset (Pl M)) (c D : Sys K) (κ : Pl K → ℂ) Y Dl (B : Multiset (ShiftedCuspidalTerm S)) (𝒰 : Ultrafilter ℕ) (u₀ : Pl M) (V : Finset (Pl K)), ExcludedPlaceSets N N₁ S S₀ S₁ SM → ProductsExactOffLevelPlaces F → StF F M → (∀ g : K →ₐ[F] M, @StF K M _ _ _ _ g.toRingHom.toAlgebra) →
  PowersAreUnramifiedCharacters κ → Fre V (fun w => w.asIdeal.inertiaDeg (𝓞 F)) κ → (∀ g : K →ₐ[F] M, gU g u₀ ∈ V) → u₀ ∉ SM → HasResidueDegreeOne F u₀ → HasTwistedInductionParameters F S c D κ Y → IsLiftOfTerms o S SM Dl → (∀ y, {x | y ∈ Dl x}.Finite) → (𝒰 : Filter ℕ) ≤ cofinite → EisensteinSums.MultisetCountsTendsto 𝒰 Y B →
  (∃ A, MulPreservesSpanInjective (fM F SM) A ∧ A * EisensteinSums.sm (fM F SM) (B.bind Dl) = A * ph SM c D o o) ∧ ∀ p : DegreeOnePlacePairs F SM, p.1.1 = u₀ → EisensteinSums.sm (fM F SM) (B.bind Dl) p = ph SM c D o o p
def SeparationFromLiftIdentity : Prop := ∀ (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M] [IsGalois F M] (o : K →ₐ[F] M) (N N₁ : ℕ) S (S₀ : Finset (Pl F)) S₁ (SM : Finset (Pl M)) (c D : Sys K) (n n' : ℕ) Dl (B : Multiset (ShiftedCuspidalTerm S)) (u₀ : Pl M), ExcludedPlaceSets N N₁ S S₀ S₁ SM → HasNonzeroEntriesOfCard S n c → HasNonzeroEntriesOfCard S n' D → IsLiftOfTerms o S SM Dl → u₀ ∉ SM → HasResidueDegreeOne F u₀ →
  (∀ p : DegreeOnePlacePairs F SM, p.1.1 = u₀ → EisensteinSums.sm (fM F SM) (B.bind Dl) p = ph SM c D o o p) → ∀ v ∉ S, (evO B v).card = n * n'
def St_e5c : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (N : ℕ) (S : Finset (Pl K)) (c D : Sys K) (n n' r : ℕ) (κ : Pl K → ℂ) (V : Finset (Pl K)) Y (B : Multiset (ShiftedCuspidalTerm S)) (𝒰 : Ultrafilter ℕ), OvN N S → HasNonzeroEntriesOfCard S n c → HasNonzeroEntriesOfCard S n' D → Fre V (fun w => w.asIdeal.inertiaDeg (𝓞 F)) κ →
  HasTwistedInductionParameters F S c D κ Y → (∀ j, (Y j).card ≤ r) → (𝒰 : Filter ℕ) ≤ cofinite → EisensteinSums.MultisetCountsTendsto 𝒰 Y B → (∀ v ∉ S, (evO B v).card = n * n') →
  ∀ v ∉ S, HasResidueDegreeOne F v → (∀ w : Pl K, w.under (𝓞 F) = v.under (𝓞 F) → w ∈ V) → evO B v = ten (c v) (D v)
def SeparationAtDegreeOnePlaces : Prop := ∀ (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M] [IsGalois F M] (o : K →ₐ[F] M) (N N₁ : ℕ) S (S₀ : Finset (Pl F)) S₁ (SM : Finset (Pl M)) (c D : Sys K) (n n' : ℕ) Dl (u₀ : Pl M), ExcludedPlaceSets N N₁ S S₀ S₁ SM → ProductsExactOffLevelPlaces F → StF F M → (∀ g : K →ₐ[F] M, @StF K M _ _ _ _ g.toRingHom.toAlgebra) → HasNonzeroEntriesOfCard S n c → HasNonzeroEntriesOfCard S n' D → (∀ e : Pl K → ℂ, satakeSystemTheory.Cusp S (ch e) → IsAutomorphicAtDegreeOnePlaces F S (tn (res K (ind (k := F) K (tw c e))) D)) →
  IsLiftOfTerms o S SM Dl → (∀ y, {x | y ∈ Dl x}.Finite) → u₀ ∉ SM → HasResidueDegreeOne F u₀ → ∀ W : Finset (Pl K), ∃ B : Multiset (ShiftedCuspidalTerm S), (∃ A, MulPreservesSpanInjective (fM F SM) A ∧ A * EisensteinSums.sm (fM F SM) (B.bind Dl) = A * ph SM c D o o) ∧ ∀ v ∈ W, v ∉ S → HasResidueDegreeOne F v → evO B v = ten (c v) (D v)
def St_sep : Prop := ProductsFromTransfers.I_sep

end GeneralLinearForms.RecurrencesAndSeparation
