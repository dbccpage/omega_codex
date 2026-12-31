import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.DiagonalMatrices
namespace ArtinAllFields.EF.Sh.Meta
variable {n q : ℕ} {K E : Type} [Field K] [Group E]

structure IsCover (q : ℕ) (π : E →* GL (Fin (n + 1)) K) (ℓ : Kˣ →* E) (C : Subgroup Kˣ) (𝔪 : NonUnitalSubring K) : Prop where
  odd : Odd q
  onto : Function.Surjective π
  central : ∀ a, π a = 1 → ∀ x, Commute a x
  pow : ∀ a, π a = 1 → a ^ q = 1
  last : ∀ x, π (ℓ x) = dg (Pi.mulSingle (.last n) x)
  comm : ∀ x y s t, π x = dg s → π y = dg t → (∀ i, s i ∈ C) → Commute x y
  unit : ∀ x ∈ 𝔪, ∃ c ∈ C, c.val = 1 + x ∧ c⁻¹.val - 1 ∈ 𝔪
  frac : ∀ x : K, ∃ d ∈ 𝔪, d ≠ 0 ∧ d * x ∈ 𝔪

structure IsSplit (π : E →* GL (Fin (n + 1)) K) (ℓ : Kˣ →* E) (C : Subgroup Kˣ) (𝔪 : NonUnitalSubring K)
    (s : GL (Fin (n + 1)) K → E) (τ : (Fin (n + 1) → Kˣ) → E) : Prop where
  sec : ∀ γ, π (s γ) = γ
  mul : ∀ γ δ : GL (Fin (n + 1)) K, (∀ i j, (δ.val - 1) i j ∈ 𝔪) → s (γ * δ) = s γ * s δ
  conj : ∀ g : E, ∃ d : K, ∀ δ : GL (Fin (n + 1)) K, (∀ i j, d * (δ.val - 1) i j ∈ 𝔪) → g * s δ * g⁻¹ = s (π g * δ * (π g)⁻¹)
  tor_sec : ∀ t, π (τ t) = dg t
  tor_mul : ∀ t t', (∀ i : Fin n, t' i.castSucc ∈ C) → τ (t * t') = τ t * τ t'
  tor_near : ∀ t : Fin (n + 1) → Kˣ, (∀ i, (t i).val - 1 ∈ 𝔪) → τ t = s (dg t)
  tor_last : ∀ x, τ (Pi.mulSingle (.last n) x) = ℓ x

end ArtinAllFields.EF.Sh.Meta
