import Gln.ArtinConjecture.AllFields.SphereSpectrum.OperatorDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FieldFunctoriality
noncomputable section
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient
open Ch ArtinAllFields.Cx
variable {p N : ℕ} {K L R G G₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G] [MulSemiringAction G L]
  [Group G₀] (X : Side p K) (T : Set (Pl K)) (Y : Side p L) (S : Set (Pl L)) (i : K →+* L) (σ : G)

def absKer {E J : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] (c : List (Kron.LVx E J) → Set (J → Af E) → R)
    (s : List (GL J E)) (U : Set (J → Af E)) : R := ArtinSoluble.Z.K.prism (·, ⊥) (·, ⊤) (c · U) s

structure IsLayer : Prop where
  up : IsGalLev G Y S
  lev : IsLev p T
  order : orderOf σ = p
  fixed : IsFixed i (Subgroup.zpowers σ)
  unram : IsUnram (Subgroup.zpowers σ) S
  side : below i ⁻¹' X.P = Y.P
  places : below i ⁻¹' T = S

section
variable {W W₀ : Type} [AddCommGroup W] [Module R W] [AddCommGroup W₀] [Module R W₀] {𝒮 : Submodule R (GA L N → W)}
  {𝒮₀ : Submodule R (GA K N → W₀)} (m : W → W) (r : W → W₀)

structure IsStrict (Z : (srcSys G Y 𝒮).Ch → (Y.sys 𝒮 ∅).Ch) (Z₀ : (srcSys G₀ X 𝒮₀).Ch → (X.sys 𝒮₀ ∅).Ch)
    (z : (Y.sys 𝒮 .univ).Ch →ₗ[R] (Y.sys 𝒮 ∅).Ch) : Prop where
  isHom : IsHom 0 z
  eqv : ∀ x : (Y.sys 𝒮 .univ).Ch, z (Sys.map _ _ (vertexEmbeddingMap (gal L σ)) (galFn σ m) x) = Sys.map _ _ (vertexEmbeddingMap (gal L σ)) (galFn σ m) (z x)
  htpy : ∃ H : (srcSys G Y 𝒮).Ch →ₗ[R] (Y.sys 𝒮 ∅).Ch, Deg 1 H ∧ ∀ x : (srcSys G Y 𝒮).Ch,
    H (Sys.map _ _ (galoisActVertex σ) (galFn σ m) x) = Sys.map _ _ (vertexEmbeddingMap (gal L σ)) (galFn σ m) (H x) ∧
      Z x - z (Sys.map _ _ Prod.fst id x) = d (H x) + H (d x)
  br : ∀ β : (Y.sys 𝒮 ∅).Ch →ₗ[R] (X.sys 𝒮₀ ∅).Ch, (∀ x, β (Sys.map _ _ (vertexEmbeddingMap (gal L σ)) (galFn σ m) x) = β x) →
    (∀ s, ∀ φ ∈ 𝒮, β (Sys.of _ (List.map (vertexEmbeddingMap i) s) φ) = Sys.of _ s (r ∘ φ ∘ adelicGeneralLinearMap i)) →
    ∀ s, ∀ φ ∈ 𝒮, galFn σ m φ = φ → β (z (Sys.of _ (List.map (vertexEmbeddingMap i) s) φ)) = Z₀ (Sys.of _ (s.map (·, 1)) (r ∘ φ ∘ adelicGeneralLinearMap i))

end

def Reduces [Fact p.Prime] [Algebra ℤ_[p] R] (f : List (Set (GA L N) × G) → List (SubspaceFlagVertex L N) → ℤ) (e : EqKer N L R G)
    (f₀ : List (Set (GA K N) × G₀) → List (SubspaceFlagVertex K N) → ℤ) (e₀ : EqKer N K R G₀) (u : R) : Prop :=
  ∀ la : (Af L)ˣ → R, IsClassFn S la → (∀ x, la (ideleMap (gal L σ) x) = la x) →
  ∀ (W W₀ : Type) [AddCommGroup W] [Module R W] [AddCommGroup W₀] [Module R W₀] (π : Submodule R (GA L N → W)) (π₀ : Submodule R (GA K N → W₀))
    (m : Module.End R W) (r : W →ₗ[R] W₀), m ^ p = 1 → (∀ w, r (m w) = r w) → (∀ φ ∈ π, galFn σ m φ ∈ π) → (∀ φ ∈ π, r ∘ φ ∘ adelicGeneralLinearMap i ∈ π₀) →
    ∃ z, IsStrict X Y i σ m r (eqZeta Y S f e la (coef S (cong p L N) π))
      (fun x => u • eqZeta X T f₀ e₀ (la ∘ ideleMap i) (coef T (cong p K N) π₀) x) z

end ArtinAllFields.SphereSpectrum.BrauerQuotient
