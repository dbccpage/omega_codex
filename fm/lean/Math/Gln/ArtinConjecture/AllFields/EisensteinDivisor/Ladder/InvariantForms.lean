import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Cone
noncomputable section
namespace ArtinAllFields.EisensteinLadder
variable {n : ℕ} {R Γ : Type} [CommRing R] [Monoid Γ]

structure IsInvForm (x : ConeRepresentation n Γ R) (b : Γ → Γ → R) : Prop where
  symm : ∀ g h, b g h = b h g
  inv : ∀ z z' : Γ →₀ R, (∀ a, (z.sum fun g c => c * levi x g a) = 0) →
    (∀ a, (z'.sum fun g c => c * levi x g a) = 0) → ∀ u,
    (z.sum fun g c => z'.sum fun h d => c * d * (b (g * u) h - b g (u * h))) = 0

abbrev LowLetters (n : ℕ) := Full n ⊕ Fin 4 ⊕ Bool × Bool × Option (Levi n) × Bool

abbrev Quad (n : ℕ) (Γ : Type) := Bool → Bool → Option (Levi n) → Γ
def Quad.members (q : Quad n Γ) : Set Γ := {g | ∃ a s i, q a s i = g}

def lowQuad (ℓ : LowLetters n → Γ) : Quad n Γ := fun a s i =>
  (if s then 1 else (List.ofFn fun k => ℓ (.inr (.inl k))).prod) *
    (ℓ (.inr (.inr (a, s, i, false))) * ℓ (.inr (.inr (a, s, i, true))))

def phi (x : ConeRepresentation n Γ R) (G : (Option (Levi n) → Γ) → (Option (Levi n) → Γ) → R) (q : Quad n Γ) : R :=
  G (q false false) (q false true) * e0 x (q true false) (q true true) -
    G (q true false) (q true true) * e0 x (q false false) (q false true)

structure LowReady {k : Type} [CommRing k] (x : ConeRepresentation n Γ k) (ℓ : LowLetters n → Γ) : Prop where
  frame : frameDet (full x) (ℓ ∘ .inl) ≠ 0
  triv : ∀ j, x (ℓ (.inr (.inl j))) = 1
  reg : ∀ a i j, (x (lowQuad ℓ a false i * lowQuad ℓ a true j)).reg ≠ 0

end ArtinAllFields.EisensteinLadder
