import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.FormsAndMeasures
set_option autoImplicit false
open NumberField IsDedekindDomain ArtinGalois.AutZ
open scoped Classical
noncomputable section
namespace ArtinGalois.UnitaryWeilRepresentation

def IsCMConj {k : Type} [Field k] [NumberField k] (ck : k ≃+* k) : Prop :=
  (∀ (τ : k →+* ℂ) x, τ (ck x) = starRingEnd ℂ (τ x)) ∧ ∃ x, ck x ≠ x

def UnrOut {k : Type} [Field k] [NumberField k] (ck : k ≃+* k) (p : ℕ) : Prop :=
  ∀ w : RamanujanSelberg.Pl k, (p : 𝓞 k) ∉ w.asIdeal → (∀ x : 𝓞 k, x ∈ w.asIdeal ↔ RingOfIntegers.mapRingHom ck.toRingHom x ∈ w.asIdeal) →
    ∃ x : 𝓞 k, RingOfIntegers.mapRingHom ck.toRingHom x - x ∉ w.asIdeal

def IsCMType {k : Type} [Field k] (Φ₀ : Set (k →+* ℂ)) : Prop := ∀ τ, τ ∈ Φ₀ ↔ (starRingEnd ℂ).comp τ ∉ Φ₀

def SplittingCharacterExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [NumberField K] [Field k] [NumberField k]
  (c : K ≃+* K) (ck : k ≃+* k) (a : k →+* K) (Φ₀ : Set (k →+* ℂ)), p ≠ 2 →
  (∀ x, c (c x) = x) → IsCMConj ck → (∀ x, c (a x) = a (ck x)) → UnrOut ck p → IsCMType Φ₀ →
  ∃ μ : HeckeCharacter₂ K, μ.Alg (fun σ => if σ.comp a ∈ Φ₀ then 1 else 0) ∧
    (∀ w : RamanujanSelberg.Pl K, (p : 𝓞 K) ∉ w.asIdeal → ∀ y : (w.adicCompletion K)ˣ, Valued.v y.1 = 1 → μ.χ (locId w y) = 1) ∧
    ∀ i, AdExt c i → ∀ z : (RamanujanSelberg.Ad K)ˣ, i z = z →
      (μ.χ z : ℂ) = (if ∃ (y : (RamanujanSelberg.Ad K)ˣ) (x : K), c x = x ∧ (z : RamanujanSelberg.Ad K) = y * i y * algebraMap K _ x then 1 else -1) *
        (√‖((nu K).χ z : ℂ)‖ : ℝ)

def IsKudlaSplittingCharacter (p : ℕ) (K : Type) [Field K] [NumberField K] (c : K ≃+* K) (wt : Emb K → ℤ) (μ : HeckeCharacter₂ K) : Prop :=
  μ.Alg wt ∧
    (∀ w : RamanujanSelberg.Pl K, (p : 𝓞 K) ∉ w.asIdeal → ∀ y : (w.adicCompletion K)ˣ, Valued.v y.1 = 1 → μ.χ (locId w y) = 1) ∧
    ∀ i, AdExt c i → ∀ z : (RamanujanSelberg.Ad K)ˣ, i z = z →
      (μ.χ z : ℂ) = (if ∃ (y : (RamanujanSelberg.Ad K)ˣ) (x : K), c x = x ∧ (z : RamanujanSelberg.Ad K) = y * i y * algebraMap K _ x then 1 else -1) *
        (√‖((nu K).χ z : ℂ)‖ : ℝ)

def HeckeCharacterExtensionOfOpenSubgroup : Prop := ∀ (K : Type) [Field K] [NumberField K] (H : Subgroup (RamanujanSelberg.Ad K)ˣ), IsOpen (H : Set (RamanujanSelberg.Ad K)ˣ) →
  ∀ χ₀ : H →* ℂˣ, Continuous χ₀ → (∀ (x : Kˣ) (hx : Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom x ∈ H), χ₀ ⟨_, hx⟩ = 1) →
    ∃ μ : HeckeCharacter₂ K, ∀ h : H, μ.χ h = χ₀ h

def SplittingCharacterCM : Prop := HeckeCharacterExtensionOfOpenSubgroup → ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (ck : k ≃+* k) (Φ₀ : Set (k →+* ℂ)), p ≠ 2 →
  IsCMConj ck → UnrOut ck p → IsCMType Φ₀ → ∃ μ : HeckeCharacter₂ k, IsKudlaSplittingCharacter p k ck (fun τ => if τ ∈ Φ₀ then 1 else 0) μ

def SplittingCharacterNorm : Prop := ∀ (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [NumberField K] [Field k] [NumberField k]
  (c : K ≃+* K) (ck : k ≃+* k) (a : k →+* K) (Φ₀ : Set (k →+* ℂ)),
  (∀ x, c (c x) = x) → IsCMConj ck → (∀ x, c (a x) = a (ck x)) → IsCMType Φ₀ →
  ∀ μk : HeckeCharacter₂ k, IsKudlaSplittingCharacter p k ck (fun τ => if τ ∈ Φ₀ then 1 else 0) μk →
    ∃ μ : HeckeCharacter₂ K, IsKudlaSplittingCharacter p K c (fun σ => if σ.comp a ∈ Φ₀ then 1 else 0) μ

def SplittingCharacterOfCMNorm : Prop := HeckeCharacterExtensionOfOpenSubgroup → SplittingCharacterCM → SplittingCharacterNorm → SplittingCharacterExists

end ArtinGalois.UnitaryWeilRepresentation
