import Gln.ArtinConjecture.AllFields.Lifts.Patterns.Defs
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.SetDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftPatterns
open ArtinSoluble Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {Λ k : Type} [CommRing Λ] [Field k] (b : LiftingRing.Base F)

def dead : Set F.G := LiftingRing.sigma '' b.null ∪ tau '' (b.ram \ b.null : Set F.Prime)

def IsFrobeniusFamily (φ : b.null → F.G) : Prop := ∀ w, ((frob w.1)⁻¹ * φ w).1 ∈ w.1.place.I

@[simps t g τ ord] def base (φ : b.null → F.G) (P : GPt F n Λ) : Base b.null n Λ :=
  ⟨P.t, fun w => (P.x (φ w)).y, fun w => (P.x (tau w.1)).y, fun w => LiftingRing.Δ w.1, ⨆ g ∈ dead b, P.trivialityIdeal g ⊔ .span (Set.range (P.x g).e)⟩

def Inner (S : F.Lev) (P : GPt F n k) : Prop := ∀ (k' : Type) [Field k'] (f : k →+* k') (δ : S.Tor (n + 1) →* k'ˣ), (∀ v ∈ S.primes, LiftingRing.CharsAt (P.map f) δ v) →
  ∀ I, S.Contributes δ I → ∃ K, (∀ v : S.primes, Wild v.1 → I v = K) ∧ ∀ j, P.t j ≠ 0 → (j.castSucc ∈ K ↔ j.succ ∈ K)

end ArtinAllFields.GaloisLifts.LiftPatterns
