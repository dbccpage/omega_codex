import Gln.GaussianModel.Corollaries.Claims
import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCovers
import Gln.GaussianModel.Foundations.CompactLieGroups.SimpleFactors

open Filter Topology Matrix MeasureTheory Function NumberField IsDedekindDomain
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)

noncomputable section
namespace GeneralLinearForms.Unique

section
variable {ι G G' Γ A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [Group Γ] [TopologicalSpace Γ] [Group A] [TopologicalSpace A] {d : ℕ}

def tr (ρ : Rep G d) (g : G) : ℂ := (ρ g).1.trace
def IsUnitaryRepCharacter (f : G → ℂ) : Prop := ∃ (d : ℕ) (ρ : Rep G d), tr ρ = f
def IsCharacterOn₂ (H : Subgroup G) (f : G → ℂ) : Prop := IsUnitaryRepCharacter fun h : H => f h
def IrrOn (s : Set G) (ρ : Rep G d) : Prop := 0 < d ∧ ∀ M : Matrix (Fin d) (Fin d) ℂ, (∀ g ∈ s, Commute M (ρ g).1) → ∃ c : ℂ, M = c • 1
def AgreeOnRelated (R : G → G' → Prop) (f : G → ℂ) (f' : G' → ℂ) : Prop := ∀ g g', R g g' → f g = f' g'

structure Half (R : G → G' → Prop) : Prop where
  total : ∀ g, ∃ g', R g g'
  conj : ∀ g g' h, R g g' → R (h * g * h⁻¹) g'
  pow : ∀ g g' (k : ℕ), R g g' → R (g ^ k) (g' ^ k)
  twin : ∀ f, IsUnitaryRepCharacter f → ∃ f', IsUnitaryRepCharacter f' ∧ AgreeOnRelated R f f'
def Match (R : G → G' → Prop) : Prop := Half R ∧ Half (flip R)

structure Classes (R : G → G' → Prop) : Prop where
  closed : IsClosed {p : G × G' | R p.1 p.2}
  classes : ∀ g g' h h', R g g' → R h h' → (IsConj g h ↔ IsConj g' h')
  irr : ∀ (d e : ℕ) (ρ : Rep G d) (ρ' : Rep G' e), AgreeOnRelated R (tr ρ) (tr ρ') → d = e ∧ (IrrOn Set.univ ρ ↔ IrrOn Set.univ ρ')
  haar : ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G'] (μ : Measure G) (μ' : Measure G') [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] f f', Continuous f → Continuous f' → AgreeOnRelated R f f' → ∫ g, f g ∂μ = ∫ g, f' g ∂μ'
  abelian : ∃ e : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization G', ∀ g g', R g g' → e (QuotientGroup.mk g) = QuotientGroup.mk g'

variable (F : ι → G → Prop) (F' : ι → G' → Prop)
def SameFrobeniusEigenvalues (f : G → ℂ) (f' : G' → ℂ) : Prop := ∀ᶠ v in cofinite, ∀ u u', F v u → F' v u' → ∀ k : ℕ, f (u ^ k) = f' (u' ^ k)
def Rel (g : G) (g' : G') : Prop := ∀ f f', IsUnitaryRepCharacter f → IsUnitaryRepCharacter f' → SameFrobeniusEigenvalues F F' f f' → ∀ k : ℕ, f (g ^ k) = f' (g' ^ k)
def Keeps (R : G → G' → Prop) : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [IsLie H] (π : G' →ₜ* H),
  ∀ᶠ v in cofinite, ∀ u u' g', F v u → F' v u' → R u g' → ∃ y, π g' = π (y * u' * y⁻¹)
def SameClasses : Prop := Match (Rel F F') ∧ Classes (Rel F F') ∧ Keeps F F' (Rel F F')
def down (N : Subgroup G) (v : ι) (a : G ⧸ N) : Prop := ∃ u, F v u ∧ QuotientGroup.mk u = a

variable (γ : G →ₜ* Γ) (γ' : G' →ₜ* Γ)
abbrev componentMapKernel : Subgroup G := γ.toMonoidHom.ker
abbrev pre (U : Subgroup Γ) : Subgroup G := U.comap γ.toMonoidHom
def Over : Prop := Surjective γ ∧ IsConnected (componentMapKernel γ : Set G)
abbrev IdentityComponentCentre : Subgroup G := componentMapKernel γ ⊓ Subgroup.centralizer (componentMapKernel γ)

structure OneSidedClosedCorrespondence (S : G → G' → Prop) : Prop where
  closed : IsClosed {p : G × G' | S p.1 p.2}
  same : ∀ g g', S g g' → γ g = γ' g'
  total : ∀ g, ∃ g', S g g'
  conj : ∀ g g' h h', S g g' → γ h = γ' h' → S (h * g * h⁻¹) (h' * g' * h'⁻¹)
  pow : ∀ g g' (k : ℕ), S g g' → S (g ^ k) (g' ^ k)
  twin : ∀ U : Subgroup Γ, IsOpen (U : Set Γ) → ∀ f, IsCharacterOn₂ (pre γ U) f → ∃ f', IsCharacterOn₂ (pre γ' U) f' ∧ ∀ g g', S g g' → γ g ∈ U → f g = f' g'
def Strong (S : G → G' → Prop) : Prop := Over γ ∧ Over γ' ∧ OneSidedClosedCorrespondence γ γ' S ∧ OneSidedClosedCorrespondence γ' γ (flip S)
def Inside (C : Subgroup (G × G')) (S : G → G' → Prop) : Prop := ∀ p ∈ C, S p.1 p.2
def Graph (S : G → G' → Prop) (Φ : Subgroup (G × G')) : Prop :=
  Inside Φ S ∧ ∃ φ : componentMapKernel γ ≃ₜ* componentMapKernel γ', ∀ p, p ∈ Φ ↔ ∃ x : componentMapKernel γ, p = (x.1, (φ x).1)
def Aligned (S : G → G' → Prop) (Φ : Subgroup (G × G')) : Prop := Graph γ γ' S Φ ∧ ∀ g, ∃ C, Φ ≤ C ∧ Inside C S ∧ ∃ g', (g, g') ∈ C

def Adapted (N : Subgroup G) (N' : Subgroup G') [N.Normal] [N'.Normal] (e : G ⧸ N ≃ₜ* G' ⧸ N') : Prop :=
  (∀ g g', e (QuotientGroup.mk g) = QuotientGroup.mk g' → γ g = γ' g') ∧ Keeps (down F N) (down F' N') (e · = ·)

structure Same : Prop where
  classes : SameClasses F F'
  aligned : ∃ S Φ, (∀ g g', S g g' → Rel F F' g g') ∧ Strong γ γ' S ∧ Aligned γ γ' S Φ
  images : ∀ (d : ℕ) (ρ : Rep G d) (ρ' : Rep G' d), SameFrobeniusEigenvalues F F' (tr ρ) (tr ρ') → ∀ σ : Γ,
    ∃ B, (fun g => B * ρ g * B⁻¹) '' (pre γ (.zpowers σ) : Set G) = ρ' '' (pre γ' (.zpowers σ) : Set G')
  adjoint : ∃ e, Adapted F F' γ γ' (IdentityComponentCentre γ) (IdentityComponentCentre γ') e ∧ ∀ e', Adapted F F' γ γ' (IdentityComponentCentre γ) (IdentityComponentCentre γ') e' →
    ∃ y ∈ componentMapKernel γ, ∀ g, e' (QuotientGroup.mk g) = e (QuotientGroup.mk (y * g * y⁻¹))
end

open GaussianFoundations LanglandsGroupTheory
open GaussianFoundations.Motives (GalQ)
structure Model where
  L : Lin
  [world : World L]
  [large : Integers.Large L]
  Θ : Integers.Theta L
  Z : Flow
  N : Integers.Cover Θ Z
  equipped : Equipped L
  absolute : IsAbsolute N
attribute [instance] Model.world Model.large

def Model.Fr (M : Model) (p : Nat.Primes) (x : M.Z.ker) : Prop := ∃ z, IsFrobenius M.N p z ∧ M.Z.phase z = x
def Model.IsFrobeniusPhase (M : Model) {E : Type} [Field E] [NumberField E] (Λ : Labels M.N E) (v : HeightOneSpectrum (𝓞 E)) (x : ↥(Λ.group ⊓ M.Z.ker)) : Prop :=
  ∃ u, Λ.IsFrob v u ∧ M.Z.phase u = x
def Model.IsGal (M : Model) (γ : M.Z.ker →ₜ* GalQ) : Prop :=
  Over γ ∧ ∀ U ∈ 𝓝 (1 : GalQ), ∀ᶠ p : Nat.Primes in cofinite, ∀ x, M.Fr p x → ∃ σ, Motives.IsFrobenius p σ ∧ σ⁻¹ * γ x ∈ U

def JoinUnique : Prop := ∀ M M' : Model, (∃ γ, M.IsGal γ) ∧
  (∀ (E : Type) [Field E] [NumberField E], ModelCorollaries.Statement.Claims E → ∀ (Λ : Labels M.N E) (Λ' : Labels M'.N E), SameClasses (M.IsFrobeniusPhase Λ) (M'.IsFrobeniusPhase Λ')) ∧
  (ModelCorollaries.Statement.Claims ℚ → ∀ γ γ', M.IsGal γ → M'.IsGal γ' → Same M.Fr M'.Fr γ γ')

end GeneralLinearForms.Unique
