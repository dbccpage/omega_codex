import Gln.ArtinConjecture.AllFields.Chains.FundamentalChainDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination.Chains
noncomputable section
open Filter Topology
namespace ArtinAllFields.Ch.PD
export ArtinSoluble.L.Op.FiniteDomination (dl ex bd mp sp)
variable (Γ : Type) {I J M : Type} [Group Γ] [MulAction Γ I] [MulAction Γ J] [AddCommGroup M]

def pair (η : List I → ℤ) (c : List I → M) : M := ∑ᶠ s, η s • c s

def push (F : List I → List J →₀ ℤ) (c : List I → M) (t : List J) : M := pair (F · t) c

def Cof (c : List I → M) : Prop := ∃ T : Finset (List I), ∀ t, c t ≠ 0 → ∃ γ : Γ, t.map (γ • ·) ∈ T

def IsOrientationForm (η : List I → ℤ) : Prop := ∀ s : List I, {γ : Γ | η (s.map (γ • ·)) ≠ 0}.Finite

def Eqv (F : List I → List J →₀ ℤ) : Prop := ∀ (γ : Γ) (s : List I), F (s.map (γ • ·)) = mp (γ • ·) (F s)

structure IsOp (F : List I → List J →₀ ℤ) : Prop where
  eqv : Eqv Γ F
  nil : F [] = dl []
  bd : ∀ s, bd (F s) = cob F s
  len : ∀ s t, F s t ≠ 0 → t.length = s.length

variable {Γ} in
structure IsCh (ρ : Representation ℤ Γ M) (n : ℕ) (c : List I → M) : Prop where
  len : ∀ t, c t ≠ 0 → t.length = n
  eqv : ∀ (γ : Γ) (t : List I), c (t.map (γ • ·)) = ρ γ (c t)
  cof : Cof Γ c

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Set V}

def Cvx (B : Set X) : Prop := Convex ℝ (Subtype.val '' B)

def hull (s : List X) : Set X := Subtype.val ⁻¹' convexHull ℝ (Subtype.val '' {x | x ∈ s})

def CochainSupportedOn (B : Set X) (α : List X → ℤ) : Prop := ∀ s, α s ≠ 0 → ∃ p ∈ B, p ∈ hull s

def Off (B : Set X) (c : List X → M) : Prop := ∀ s, ∀ p ∈ B, p ∈ hull s → c s = 0

def Cpt (α : List X → ℤ) : Prop := ∃ B, IsCompact B ∧ CochainSupportedOn B α

variable (X) in
structure Orient (D : ℕ) where
  tr : (List X → ℤ) → ℤ
  θ : X → List X → ℤ
  supp : ∀ p, CochainSupportedOn {p} (θ p)
  closed : ∀ p, cob (θ p) = 0
  len : ∀ p s, θ p s ≠ 0 → s.length = D + 1
  tr_θ : ∀ p, tr (θ p) = 1
  tr_sub : ∀ α β, Cpt α → Cpt β → cob α = 0 → cob β = 0 → tr (α - β) = tr α - tr β
  tr_cob : ∀ β, Cpt β → tr (cob β) = 0
  exact : ∀ B α, IsCompact B → Cvx B → CochainSupportedOn B α → cob α = 0 → tr α = 0 → ∃ β, CochainSupportedOn B β ∧ cob β = α

def Orient.Inv [MulAction Γ X] {D : ℕ} (o : Orient X D) : Prop := ∀ (γ : Γ) p, o.tr (fun s => o.θ p (s.map (γ • ·))) = 1

variable (X) in
structure IsLin [MulAction Γ X] : Prop where
  isOpen : IsOpen X
  convex : Convex ℝ X
  lin : ∀ γ : Γ, ∃ A : V →L[ℝ] V, ∀ x : X, (γ • x).1 = A x

variable (X) in
structure IsProper [MulAction Γ X] : Prop extends IsLin Γ X where
  proper : ∀ B : Set X, IsCompact B → {γ : Γ | ∃ x ∈ B, γ • x ∈ B}.Finite
  tf : ∀ γ : Γ, IsOfFinOrder γ → γ = 1

structure IsSmall [MulAction Γ X] (Sm : List X → Prop) : Prop where
  act : ∀ (γ : Γ) s, Sm s → Sm (s.map (γ • ·))
  near : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ s, (∀ y ∈ s, y ∈ U) → Sm s

variable {K : Type} [Field K] {N : ℕ}

structure IsLat (Δ : Subgroup (GeneralLinearOver K N)) (Λ : Submodule ℤ (Fin N → K)) : Prop where
  fg : Λ.FG
  smul : ∀ a : NumberField.RingOfIntegers K, ∀ v ∈ Λ, (a : K) • v ∈ Λ
  full : ∀ v, ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ Λ
  stable : ∀ γ ∈ Δ, ∀ v ∈ Λ, γ.val.mulVec v ∈ Λ

def sv (ev : (Fin N → K) → V →ₗ[ℝ] ℝ) (Λ : Submodule ℤ (Fin N → K)) (Q : X) (a : ℝ) : CoordSubspace K N := .span K {x | x ∈ Λ ∧ ev x Q ≤ a}

variable (X) in
structure IsForms [MulAction (GeneralLinearOver K N) X] (ev : (Fin N → K) → V →ₗ[ℝ] ℝ) (q : GeneralLinearOver K N → CoordSubspace K N → V) : Prop extends IsLin (GeneralLinearOver K N) X where
  ext : ∀ Q Q', (∀ x, ev x Q = ev x Q') → Q = Q'
  ev_smul : ∀ (γ : GeneralLinearOver K N) x (Q : X), ev (γ.val.mulVec x) (γ • Q).1 = ev x Q
  nonneg : ∀ x (Q : X), 0 ≤ ev x Q
  add_mem : ∀ c > (0 : ℝ), ∀ Q ∈ X, ∀ Q', (∀ x, 0 ≤ ev x Q') → c • Q + Q' ∈ X
  near : ∀ t > (1 : ℝ), ∀ P : X, ∃ U ∈ 𝓝 P, ∀ Q ∈ U, ∀ Q' ∈ U, ∀ x, ev x Q.1 ≤ t * ev x Q'.1
  q_bot : ∀ g, q g ⊥ ∈ X
  q_smul : ∀ γ g F x, ev (γ.val.mulVec x) (q (γ * g) (CoordSubspace.move γ F)) = ev x (q g F)
  q_nonneg : ∀ g F x, 0 ≤ ev x (q g F)
  q_zero : ∀ g, ∀ F, ∀ x ∈ F, ev x (q g F) = 0
  q_pos : ∀ g F (Λ : Submodule ℤ (Fin N → K)), Λ.FG → ∃ c > 0, ∀ x ∈ Λ, x ∉ F → c ≤ ev x (q g F)
  inv : ∀ D (o : Orient X D), o.Inv (GeneralLinearOver K N)
  proper : ∀ Δ : Subgroup (GeneralLinearOver K N), IsNeat Δ → IsProper Δ X
  bdd : ∀ Δ Λ, IsLat Δ Λ → ∀ B : Set X, IsCompact B → ∃ ε > 0, ∃ R, ∀ Q ∈ B, sv ev Λ Q ε = ⊥ ∧ sv ev Λ Q R = ⊤
  mahler : ∀ Δ Λ, IsNeat Δ → IsLat Δ Λ → ∀ F R, ∀ ε > 0, ∃ B : Set X, IsCompact B ∧
    ∀ (Q : X) a, sv ev Λ Q ε = ⊥ → sv ev Λ Q R = ⊤ → sv ev Λ Q a = F → ∃ γ ∈ Δ ⊓ par F, γ • Q ∈ B

end ArtinAllFields.Ch.PD
