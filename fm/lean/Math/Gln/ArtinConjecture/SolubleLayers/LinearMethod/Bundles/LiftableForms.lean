import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.SignedPermutation
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts R R.Setting

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {A A' K : Type} [CommRing A] [CommRing A'] [Field K]

variable (D A) in
structure Forms where
  lay : ∀ (L : D.Layer) (Q : Finset D.Probe), Bool → Finset (L.Places Q) → A
  blk : ∀ (L : D.Layer) (Q : Finset D.Probe), Bool → Finset Q → L.Gal → A

@[simps] def Forms.map (F : Forms D A) (f : A →+* A') : Forms D A' :=
  ⟨fun L Q t J => f (F.lay L Q t J), fun L Q t J g => f (F.blk L Q t J g)⟩

variable (D A) in
abbrev Lifts : Type := ∀ (L : D.Layer) (Q : Finset D.Probe), Pair (L.Places Q) A

abbrev Lifts.map (w : Lifts D A) (f : A →+* A') : Lifts D A' := fun L Q t => f ∘ w L Q t

variable {L B : D.Layer} {Q Q' : Finset D.Probe}

variable (L Q) in
abbrev cPl : L.Places Q → L.Places Q := Prod.map id L.cGal
abbrev galMulPlaces (g : L.Gal) : L.Places Q → L.Places Q := Prod.map id (g * ·)
abbrev under (h : L ≤ B) : L.Places Q → B.Places Q := Prod.map id (Layer.res h)
abbrev placesInclusion (h : Q ⊆ Q') : L.Places Q → L.Places Q' := Prod.map (fun q => ⟨q, h q.2⟩) id
abbrev two {α β : Type} (f : α → β) : α ⊕ α → β ⊕ β := Sum.map f f

def project (f : A →+* A') (η : L.Gal →* A') (v : L.Places Q ⊕ L.Places Q → A) (k : Q ⊕ Q) : A' :=
  ∑ g, η g⁻¹ * f (v (two (·, g) k))

def expOf (lam : ℤ_[p]ˣ) (L : D.Layer) : ℕ := (⟨lam, 1, 1⟩ : Relabel D).exp L

def HasBlock (lam : ℤ_[p]ˣ) (b : Finset Q → L.Gal → A) (W : Submodule A (L.Places Q ⊕ L.Places Q → A))
    (f : A →+* A') (η : L.Gal →* A') : Prop := ∀ v : Q → _, (∀ j, v j ∈ W) → ∀ J J',
  pluckerVector₂ (.of fun k j => project f η (v j) k) (sel J) * ∑ g, f (b J' g) * η g ^ expOf lam L =
    pluckerVector₂ (.of fun k j => project f η (v j) k) (sel J') * ∑ g, f (b J g) * η g ^ expOf lam L

variable (L Q) in
structure Solves (F : Forms D K) (lam : ℤ_[p]ˣ) (w : Lifts D K) : Prop extends IsPair L.r (F.lay L Q) (w L Q) where
  iso : ∀ t, ∀ v ∈ space (w L Q t), ∀ v' ∈ space (w L Q t), Charts.form (cPl L Q) v v' = 0
  inv : ∀ t (g : L.Gal) a, w L Q t (two (galMulPlaces g) ∘ a ∘ galMulPlaces g⁻¹) = w L Q t a
  pull : ∀ t (B : D.Layer) (h : L ≤ B), w L Q t ≠ 0 → ∀ v ∈ space (w B Q t), v ∘ two (under h) ∈ space (w L Q t)
  drop : ∀ t Q' (h : Q' ⊆ Q), w L Q' t ≠ 0 → (∃ J, w L Q t (sel (Finset.image (placesInclusion h) J)) ≠ 0) →
    ∀ v ∈ space (w L Q t), (∀ z : L.Places Q, z.1.1 ∉ Q' → v (.inl z) = 0) → v ∘ two (placesInclusion h) ∈ space (w L Q' t)
  block : L.Abelian → ∀ t η, HasBlock lam (F.blk L Q t) (space (w L Q t)) (.id K) η

def Forms.Liftable (F : Forms D K) (N : D.Layer → ℕ) (𝓒 : Finset (D.Layer × Finset D.Probe)) : Prop :=
  ∃ (lam : ℤ_[p]ˣ) (w : Lifts D K), ¬ (p : ℤ_[p]) ∣ lam + 1 ∧ ∀ L Q, (L, Q) ∈ 𝓒 → L.Safe → L.Splits Q →
    Solves L Q F lam w ∧ (N L ≤ Q.card → Rigid L.cGal L.r (w L Q))

end ArtinSoluble.L.LagrangianBundles
