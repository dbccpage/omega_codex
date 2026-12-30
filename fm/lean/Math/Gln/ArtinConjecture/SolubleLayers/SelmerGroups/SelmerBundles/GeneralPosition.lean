import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GeneralPosition.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.Expansion

namespace ArtinSoluble.MatRep
open Matrix Lines Charts Density Expansion

variable {p : ℕ} [Fact p.Prime] {A κ I : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Field κ] [CharZero κ] [Algebra A κ] {K : LimitField p}
  [Finite I] {ι : I → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

theorem exists_general_position (hp : p ≠ 2) {E : ImagQuad p} {T : Set (Place p)} (hT : IsLevel K T)
    {H : Subgroup K.toSubgroup} (hH : IsDeepCoset T H 1) (ρ : I → MatRep K.toSubgroup Unit κ)
    (S : I → Set (Place p)) (Q : ∀ i, ι i → Marked p) (hST : ∀ i, S i ∪ primes K (Q i) ⊆ T)
    (hL : ∀ i, (ρ i).Lined A E (S i) (S i \ E.P) (Q i) 1)
    (reg : ∀ i, ∀ v ∈ S i \ E.P, localInv (ρ i).lin v = ⊥)
    (reg' : ∀ i, ∀ v ∈ E.P, localInv ((ρ i).tate A).lin v = ⊥)
    (hS : ∀ i, SahLemmaHypotheses (Sum.elim ρ (fun i => (ρ i).tate A) i).lin H)
    (hD : Distinct fun i => (Sum.elim ρ (fun i => (ρ i).tate A) i).lin) :
    ∃ (n : ℕ) (Q' : Fin (n + 1) → Marked p), IsNew K T Q' ∧ (∀ j, Q' j ∈ coset H 1) ∧
      let q := fun i => Sum.elim (Q i) Q'
      let Δ := fun i J => (ρ i).galVec A (S i) (S i \ E.P) (q i) 1 (sel J)
      (∀ i, Irreducible (form (fun J => MvPolynomial.C (Δ i J)) (MvPolynomial.X ∘ Sum.inl) (MvPolynomial.X ∘ Sum.inr))) ∧
      ∀ i j (u : κ), (∀ x y : Marked p → ℕ, form (Δ i) (fun w => x (q i w)) (fun w => y (q i w)) =
        u * form (Δ j) (fun w => x (q j w)) (fun w => y (q j w))) → i = j :=
  GenPos.main hT hH ρ S (fun i => S i \ E.P) Q hST hL reg
    (fun i v hv => reg' i v (by_contra fun h => hv.2 ⟨hv.1, h⟩)) hS hD

end ArtinSoluble.MatRep
