import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.Defs
noncomputable section
namespace ArtinSoluble.R
open DiscreteCohomology
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]

variable (A) in
abbrev Setting.Layer.chars (B : D.Layer) (k : Type) [AddCommGroup k] [Module A k] : Submodule A (D.GK → k) :=
  Z1p (Representation.trivial A D.GK k) (B.U.toSubgroup ⊓ D.K1.toSubgroup)

structure Iota (T : D.Tower) (lam : ℤ_[p]ˣ) (𝔫 : Ideal A) (ρ : Representation A D.GK V) where
  rel : D.Layer → (D.GK → V) → (D.GK → A ⧸ 𝔫) → Prop
  p_mem : (p : A) ∈ 𝔫
  kills : ∀ a ∈ 𝔫, ∀ v : V, a • v = 0
  isModule : T.IsModule ρ
  invariants : ∃ v₀ : V, (∀ g, ρ g v₀ = v₀) ∧ (∀ a : A, a • v₀ = 0 → a ∈ 𝔫) ∧
    ∀ B, T.Bot B → ∀ v ∈ Z0 ρ B.U, ∃ a : A, a • v₀ = v
  bot {B h ψ} : rel B h ψ → T.Bot B
  cocycle {B h ψ} : rel B h ψ → h ∈ Z1p ρ B.U
  char {B h ψ} : rel B h ψ → ψ ∈ B.chars A (A ⧸ 𝔫)
  congr {B h ψ h' ψ'} : rel B h ψ → (∀ g : D.GK, (g : 𝔾 p) ∈ B.U → h g = h' g) →
    (∀ g : D.GK, (g : 𝔾 p) ∈ B.U → (g : 𝔾 p) ∈ D.K1 → ψ g = ψ' g) → rel B h' ψ'
  add {B h ψ h' ψ'} : rel B h ψ → rel B h' ψ' → rel B (h + h') (ψ + ψ')
  smul {B h ψ} (a : A) : rel B h ψ → rel B (a • h) (a • ψ)
  anti {B B' h ψ} : rel B h ψ → T.Bot B' → B' ≤ B → rel B' h ψ
  conj {B h ψ} : rel B h ψ → ∃ n : ℕ, ∀ l : ℕ, (p : ℤ_[p]) ^ n ∣ lam - l → ∀ g g' : D.GK, (g : 𝔾 p) ∈ D.K1 →
    B.toGal g' = B.toGal g ^ l → rel B (fun x => ρ g' (h (g'⁻¹ * x * g'))) fun x => ψ (g⁻¹ * x * g)
  eq_zero {B ψ} : rel B 0 ψ → ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → (g : 𝔾 p) ∈ D.K1 → ψ g = 0
  inj {B h} : rel B h 0 → h ∈ B1 ρ B.U
  large (s : Finset V) : ∃ (W : Submodule A V) (B₀ L : D.Layer), T.Over B₀ L ∧ (∀ v ∈ s, v ∈ W) ∧ W ≤ Z0 ρ L.U ∧
    (∀ g, ∀ v ∈ W, ρ g v ∈ W) ∧ (∀ v ∈ W, rel B₀ (fun g => ρ g v - v) 0) ∧
    ∀ B ≤ B₀, T.Bot B → ∀ h ∈ Z1p ρ B.U, (∀ g, h g ∈ W) → ∃ ψ, rel B h ψ

variable {T : D.Tower} {lam : ℤ_[p]ˣ} {𝔫 : Ideal A} {ρ : Representation A D.GK V}

structure Iota.Full (I : Iota T lam 𝔫 ρ) (e : V ≃ₗ[A] (ZMod p → A ⧸ 𝔫)) (B : D.Layer) : Prop where
  bot : T.Bot B
  act : ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → ∀ v j, e (ρ g v) (D.rot g + j) = e v j
  act_σ : ∀ v j, e (ρ D.σK v) (-j) = e v j
  trivial : ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → (g : 𝔾 p) ∈ D.K1 → ∀ v, ρ g v = v
  total : ∀ h ∈ Z1p ρ B.U, ∃ ψ, I.rel B h ψ
  onto : ∀ ψ ∈ B.chars A (A ⧸ 𝔫), ∃ h, I.rel B h ψ
  coboundary : ∀ h ∈ B1 ρ B.U, I.rel B h 0
  loc {h ψ} : I.rel B h ψ → ∀ x : D.GK, (x : 𝔾 p) ∈ B.U → (x : 𝔾 p) ∈ D.K1 →
    (∀ d (hd : d ∈ D.Kc), h (D.conjGaloisGroupK d (D.basicData_Kc_le_F hd) x) = 0) → ψ x = 0

end ArtinSoluble.R
