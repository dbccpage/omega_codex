import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}

variable (D) in
structure IsAnti (F' : Subgroup (𝔾 p)) (Q : Set (Place p)) (γ : 𝔾 p → ℤ_[p]) : Prop where
  add : ∀ g ∈ F' ⊓ D.E.E, ∀ h ∈ F' ⊓ D.E.E, γ (g * h) = γ g + γ h
  cont : ContinuousOn γ (F' ⊓ D.E.E : Subgroup _)
  anti : ∀ g ∈ F' ⊓ D.E.E, γ (complexConjugation p * g * (complexConjugation p)⁻¹) = -γ g
  unr : ∀ w ∉ pPlaces p ∪ Q, ∀ g ∈ F' ⊓ D.E.E, g ∈ w.I → γ g = 0

variable (D) in
structure Seeds where
  F' : LimitField p
  galois : IsGaloisExt F'.toSubgroup D.F
  index : D.F.toSubgroup.relIndex F' = p
  split : ∀ w ∈ pPlaces p, w.Split F' D.F
  inert : Finset (Place p)
  many : 4 * F'.toSubgroup.index < inert.card
  apart : (inert : Set (Place p)).InjOn (·.prime F')
  spec : ∀ w ∈ inert, w.IsFixed ∧ w.I ≤ D.E.E ∧ ¬ w.D ⊓ F' ≤ D.E.E ∧ ¬ w.I ⊓ F' ≤ D.F ∧ ∀ g ∈ w.D ⊓ F', (p : ℤ_[p]) ∣ eps p g - 1
  S : D.K.Lev
  level : D.IsLevel D.all.set S
  stable : ArtinSoluble.IsLevel F' S.set
  (γ γ' : 𝔾 p → ℤ_[p])
  anti : IsAnti D F' ∅ γ
  anti' : IsAnti D F' S.set γ'
  triv : ∀ w ∈ D.V ∪ D.half, ∀ g ∈ w.D ⊓ F', γ g = 0
  triv' : ∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ F', γ' g = 0
  kill : ∀ w ∈ pPlaces p, ∃ g : D.K.G, ↑g ∈ w.D ∧ D.K.σ g ≠ 0 ∧ γ g = 0
  γ₁ : 𝔾 p → ℤ_[p]
  anti₁ : IsAnti D F' ∅ γ₁
  ne₁ : (∀ w ∈ pPlaces p, ∃ g ∈ w.I ⊓ F', γ₁ g ≠ 0) ∧ ∀ v ∈ S.primes, ¬ Wild v → γ₁ (frob v) ≠ 0
  ne : ∃ g ∈ D.Γ, γ g ≠ 0 ∧ γ' g ≠ 0
  deep : ∀ v ∈ S.primes, ¬ Wild v → γ (frob v) ≠ 0 ∧ γ' (frob v) ≠ 0 ∧ 3 * D.N * ‖γ' (tau v)‖ ≤ ‖γ' (frob v)‖

end ArtinAllFields.EF.LocalAtP
