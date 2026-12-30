import Gln.ArtinConjecture.AllFields.EveryField.Operators.SiteDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GeneralTransferDefs
noncomputable section
open scoped Classical
open Matrix Topology
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx
variable {k K R M I J : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [CommRing R] [Fintype J] {N : ℕ} (S T : Set (Pl K))

def IsDegenerateHomSimplex (r : List (MatrixSiteVertex k K N)) : Prop := ∃ F : CoordSubspace K N,
  (F ≠ ⊤ ∧ ∀ v ∈ r, (v.2 : Set (SquareMatrix₁₃ N K)) ⊆ parab (⊤, F)) ∨ F ≠ ⊥ ∧ ∀ v ∈ r, parab (⊤, F) ⊆ v.2

def locs (𝒜 : Set (Mat K N N → R)) : Submodule R (Mat K N N → R) := .span R {h | ∃ U, Kron.IsTest (invOn N S) U ∧ ∃ a ∈ 𝒜, h = U.indicator a}

def detOn (y : Mat K N N) : (Af K)ˣ := if h : IsUnit (idem S * (y.det - 1) + 1) then h.unit else 1

def cl (x : (Af K)ˣ) (y : Mat K N N) : (Af K)ˣ := part Sᶜ x / detOn S y

structure IsOff (φ : Mat K N N → M) : Prop where
  smooth : ∀ y ∈ invOn N S, ∀ᶠ y' in 𝓝 y, φ y' = φ y
  off : ∀ y ∈ invOn N S, ∀ y' ∈ invOn N S, idem Tᶜ • y = idem Tᶜ • y' → φ y = φ y'

variable (𝒮 : Submodule R (Mat K N N → R))

def IsSeries (ι : ℂ →+* R) (G : (Mat K N N → R) → R) : Prop := ∀ ℓ : R →+ ℂ, (∀ c x, ℓ (ι c * x) = c * ℓ x) → ∀ h ∈ 𝒮, ∃ ω : GeneralLinearOver K N → ℂ,
  ∀ φ : Mat K N N → ℂ, IsOff S T φ → HasSum (fun l => φ (rat l).val * ω l) (ℓ (G (ι ∘ φ * h)))

structure IsCo (B : (Af K)ˣ → List (MatrixSiteVertex k K N) → (Mat K N N → R) →ₗ[R] R) : Prop where
  dead : ∀ x r, IsDegenerateHomSimplex r → ∀ h ∈ 𝒮, B x r h = 0
  unram : ∀ x u, IsSUnit S u → ∀ r, ∀ h ∈ 𝒮, B (x * u) r h = B x r h
  inv : ∀ x (γ : GeneralLinearOver K N × GeneralLinearOver K N) r, ∀ h ∈ 𝒮, B (x * princ (γ.1.det / γ.2.det)) (r.map (MatrixSiteVertex.act γ)) h = B x r (h ∘ move .univ γ)

structure IsEuler (a : Pl K → ℕ → Matrix J J R) (s : J → Finset I) (x : I → (Af K)ˣ) (r : I → List (MatrixSiteVertex k K N)) (h : I → Mat K N N → R) : Prop where
  mem : ∀ i, h i ∈ 𝒮
  int : ∀ i y, h i y ≠ 0 → ∀ v ∉ S, ArtinSoluble.Z.K.Ad.val v ((x i).val * y.det) ≤ 1
  cycle : ∀ B, IsCo S 𝒮 B → ∀ j, ∑ i ∈ s j, cob (B (x i) · (h i)) (r i) = 0
  euler : ∀ B, IsCo S 𝒮 B → (∀ x r, ∀ h ∈ 𝒮, cob (B x · h) r = 0) → ∀ v ∉ S, ∀ j,
    ∑ i ∈ s j, B (x i) (r i) ({y | ArtinSoluble.Z.K.Ad.val v ((x i).val * y.det) = 1}.indicator (h i)) =
      ∑ n ∈ Finset.range (N + 1), ∑ j', a v n j j' * ∑ i ∈ s j', B (x i * unif v ^ n) (r i) (h i)

end ArtinAllFields.EF.Op.EulerCycleRatio
