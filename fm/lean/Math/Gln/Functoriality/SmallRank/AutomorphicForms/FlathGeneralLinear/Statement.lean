import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
structure RestrictedProductData (I : Type) (G : I → Type) [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] (H : Type) [Group H]
    [TopologicalSpace H] where
  Kc : ∀ v, ℕ → Subgroup (G v)
  CompactOpenSubgroupIsOpen : ∀ v m, IsOpen (Kc v m : Set (G v))
  CompactOpenSubgroupIsCompact : ∀ v m, IsCompact (Kc v m : Set (G v))
  CompactOpenSubgroupBasis : ∀ v, ∀ U ∈ 𝓝 (1 : G v), ∃ m, ∀ k ∈ Kc v m, k ∈ U
  ev : ∀ v, H →* G v
  ev_cont : ∀ v, Continuous (ev v)
  emb : ∀ v, G v →* H
  emb_cont : ∀ v, Continuous (emb v)
  ev_emb : ∀ v g, ev v (emb v g) = g
  ev_ne : ∀ v v' g, v' ≠ v → ev v' (emb v g) = 1
  ext : ∀ h h', (∀ v, ev v h = ev v h') → h = h'
  ae : ∀ h, ∀ᶠ v in cofinite, ev v h ∈ Kc v 0
  box_cpt : ∀ m : I → ℕ, IsCompact {h | ∀ v, ev v h ∈ Kc v (m v)}
  box_open : ∀ m : I → ℕ, (∀ᶠ v in cofinite, m v = 0) → IsOpen {h | ∀ v, ev v h ∈ Kc v (m v)}
  basis : ∀ U ∈ 𝓝 (1 : H), ∃ m : I → ℕ, (∀ᶠ v in cofinite, m v = 0) ∧ ∀ h, (∀ v, ev v h ∈ Kc v (m v)) → h ∈ U
section loc
variable {G : Type} [Group G] [TopologicalSpace G] (N : Set G) (χ : G → ℂ)
def IsWhittakerModel (𝒲 : Submodule ℂ (G → ℂ)) : Prop := IrrAdmFn 𝒲 ∧ ∀ W ∈ 𝒲, ∀ u ∈ N, ∀ g, W (u * g) = χ u * W g
def LocalWhittakerUniqueness : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V),
  Admis π → Irred π → IsUnitarizableSmooth π → ∀ lam lam' : V →ₗ[ℂ] ℂ, (∀ u ∈ N, ∀ x, lam (π u x) = χ u * lam x) →
  (∀ u ∈ N, ∀ x, lam' (π u x) = χ u * lam' x) → lam ≠ 0 → ∃ c : ℂ, lam' = c • lam
def SphOne (K : Subgroup G) : Prop := ∀ 𝒲, IsWhittakerModel N χ 𝒲 → ∀ W ∈ 𝒲, W ≠ 0 → (∀ k ∈ K, rt k W = W) → W 1 ≠ 0
def Sph (K : Subgroup G) (W : G → ℂ) : Prop := W 1 = 1 ∧ ∀ k ∈ K, rt k W = W
end loc
section glob
variable {I : Type} {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] {H : Type} [Group H]
  [TopologicalSpace H] (R : RestrictedProductData I G H) (N : ∀ v, Set (G v)) (χ : ∀ v, G v → ℂ)
def RestrictedProductData.IsWhittakerAtEveryPlace {Y : Type} [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ H Y) (Λ : Y →ₗ[ℂ] ℂ) : Prop :=
  ∀ v, ∀ u ∈ N v, ∀ y, Λ (τ (R.emb v u) y) = χ v u * Λ y
def RestrictedProductData.Pure (𝒰 : ∀ v, Submodule ℂ (G v → ℂ)) (W : ∀ v, G v → ℂ) : Prop :=
  (∀ v, W v ∈ 𝒰 v) ∧ ∀ᶠ v in cofinite, Sph (R.Kc v 0) (W v)
def RestrictedProductData.Span (𝒰 : ∀ v, Submodule ℂ (G v → ℂ)) : Submodule ℂ (H → ℂ) :=
  Submodule.span ℂ {P | ∃ W, R.Pure 𝒰 W ∧ P = fun h => ∏ᶠ v, W v (R.ev v h)}
def RestrictedProductWhittakerUniqueness : Prop := (∀ v, LocalWhittakerUniqueness (N v) (χ v)) → (∀ᶠ v in cofinite, SphOne (N v) (χ v) (R.Kc v 0)) →
  ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ H Y), Admis τ → Irred τ → IsUnitarizableSmooth τ →
  ∀ Λ : Y →ₗ[ℂ] ℂ, R.IsWhittakerAtEveryPlace N χ τ Λ → Λ ≠ 0 →
  (∀ Λ', R.IsWhittakerAtEveryPlace N χ τ Λ' → ∃ c : ℂ, Λ' = c • Λ) ∧
  (∃ 𝒰, (∀ v, IsWhittakerModel (N v) (χ v) (𝒰 v)) ∧ (∀ᶠ v in cofinite, ∃ W ∈ 𝒰 v, Sph (R.Kc v 0) W) ∧
    ∀ y, (fun h => Λ (τ h y)) ∈ R.Span 𝒰) ∧
  ∀ 𝒰, (∀ v, IrrAdmFn (𝒰 v)) → (∀ y, (fun h => Λ (τ h y)) ∈ R.Span 𝒰) → ∀ W, R.Pure 𝒰 W →
    ∃ y, ∀ h, Λ (τ h y) = ∏ᶠ v, W v (R.ev v h)
end glob
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def HalfBd (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) : Prop := ∀ ρ, l.Cusp ρ → ∀ 𝒰, IsCompL ψ l ρ 𝒰 →
  ∀ v (𝔣 : Fam n v.1) z, 𝔣.Unr → 𝒰 v ≤ 𝔣.FamilyWhittakerModel (ψ.loc v) z → (∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W) → ∀ i, |(z i).re| ≤ 1 / 2
end LocalHarmonicAnalysis
