import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison
open ArtinAllFields.Ch ArtinAllFields.Cx

def YBasic : Prop := ∀ (p N : ℕ) (K R W : Type) [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  (X : Side p K) (𝒮 : Submodule R (GA K N → W)) (ι : Type) (h : ι → (GA K N → W) → (GA K N → W)),
  (X.sys 𝒮 ∅).Valid → HStable (X.sys 𝒮 ∅) h →
  Y X 𝒮 ∅ (N - 1) = X.sys 𝒮 ∅ ∧ ∀ (σ : Finset ℕ) (i : ℕ), (Y X 𝒮 σ i).Valid ∧ HStable (Y X 𝒮 σ i) h

def YExact : Prop := ∀ (p N : ℕ) (K R W : Type) [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  (X : Side p K) (𝒮 : Submodule R (GA K N → W)) (σ : Finset ℕ) (i : ℕ),
  (X.sys 𝒮 ∅).Valid → 1 ≤ i → i < N → σ ⊆ Finset.Ioo i N →
  (Y X 𝒮 (insert i σ) (i - 1)).IsMap (Y X 𝒮 σ (i - 1)) id id id ∧ (Y X 𝒮 σ (i - 1)).IsMap (Y X 𝒮 σ i) id id id ∧
  Function.Injective ((Y X 𝒮 (insert i σ) (i - 1)).map (Y X 𝒮 σ (i - 1)) id id) ∧
  Function.Surjective ((Y X 𝒮 σ (i - 1)).map (Y X 𝒮 σ i) id id) ∧
  LinearMap.range ((Y X 𝒮 (insert i σ) (i - 1)).map (Y X 𝒮 σ (i - 1)) id id) =
    LinearMap.ker ((Y X 𝒮 σ (i - 1)).map (Y X 𝒮 σ i) id id)

def AbsentSES : Prop := ∀ (R Γ I A : Type) [CommRing R] [IsDomain R] [Group Γ] [AddCommGroup A] [Module R A]
  (Φa Φb Φc : Sys R Γ I A) (ι : Type) (h : ι → A → A) (θ : FreeAlgebra R ι →ₐ[R] R),
  Φa.Valid → Φb.Valid → Φc.Valid → Φa.IsMap Φb id id id → Φb.IsMap Φc id id id →
  HStable Φa h → HStable Φb h → HStable Φc h →
  Function.Injective (Φa.map Φb id id) → Function.Surjective (Φb.map Φc id id) →
  LinearMap.range (Φa.map Φb id id) = LinearMap.ker (Φb.map Φc id id) →
  AbsentSys Φa h θ → AbsentSys Φb h θ → AbsentSys Φc h θ

def DevissageAbsence : Prop := ∀ (p N : ℕ) (K R W : Type) [Field K] [NumberField K] [CommRing R] [IsDomain R] [AddCommGroup W]
  [Module R W] (X : Side p K) (𝒮 : Submodule R (GA K N → W)) (ι : Type) (h : ι → (GA K N → W) → (GA K N → W))
  (θ : FreeAlgebra R ι →ₐ[R] R), (X.sys 𝒮 ∅).Valid → HStable (X.sys 𝒮 ∅) h →
  (∀ σ ⊆ Finset.Ioo 0 N, AbsentSys (Y X 𝒮 σ 0) h θ) → AbsentSys (X.sys 𝒮 ∅) h θ

def Step3J : Prop := YBasic → YExact → AbsentSES → DevissageAbsence

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
