import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FieldEmbedding
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F
open Ch ArtinAllFields.Cx MulAction
variable (p N : ℕ) {L P : Type} [Field L]

variable (L) in
def Low [NumberField L] : Prop := ∀ Δ : Subgroup (GeneralLinearOver L N), IsNeat Δ → ∀ n, n + 1 < dimX L N → ∀ z : List (SubspaceFlagVertex L N) → ZMod p, Fn.Sup (tits L N) Δ (n + 1) z →
  (∀ t, Fn.del (tits L N) z t = 0) → ∃ w, Fn.Sup (tits L N) Δ (n + 2) w ∧ ∀ t, z t = Fn.del (tits L N) w t

variable {p N} in
structure IsNorm [MulAction (GeneralLinearOver L N) P] (g : L →+* L) (s : P → P) (n : ℕ) (x : P → List (SubspaceFlagVertex L N) → ZMod p) : Prop where
  sup : ∀ a, Fn.Sup (tits L N) (stabilizer (GeneralLinearOver L N) a) n (x a)
  eqv : ∀ (γ : GeneralLinearOver L N) a t, x (γ • a) (List.map (γ • ·) t) = x a t
  inv : ∀ a t, x (s a) (List.map (vertexEmbeddingMap g) t) = x a t
  free : ∀ a t, s a = a → List.map (vertexEmbeddingMap g) t = t → x a t = 0
  neat : ∀ a, x a ≠ 0 → IsNeat (stabilizer (GeneralLinearOver L N) a)

def Smith (g : L →+* L) : Prop := ∃ b, ∀ n ≥ b, ∀ (P : Type) [MulAction (GeneralLinearOver L N) P] (s : P → P), (∀ (γ : GeneralLinearOver L N) a, s (γ • a) = generalLinearEmbeddingMap g γ • s a) →
  s^[p] = id → ∀ x : P → List (SubspaceFlagVertex L N) → ZMod p, IsNorm g s n x → (∀ a t, Fn.del (tits L N) (x a) t = 0) →
    ∃ y, IsNorm g s (n + 1) y ∧ ∀ a t, Fn.del (tits L N) (y a) t = x a t

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F
