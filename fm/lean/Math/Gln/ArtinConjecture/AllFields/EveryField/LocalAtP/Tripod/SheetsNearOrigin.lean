import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.RootAndOrigins
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.GoodPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lift
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}
variable {a : J} {B : Bases O A} {𝔜 : Chain O A} {ω : Ideal (PlainUniversalRing O D J n)}

theorem locus_minimal (un : B.Under 𝔜) (k : ℕ) : ∀ᶠ S in high A, ∀ Z : Set ℕ,
    (Cond.locus { zero := Z } (𝔜.pt 0 k) S).comap (plainToLadder O D k) ∈ (fl O S 0 (edges Z) 1).minimalPrimes := high_le (TripodOrigins.minimal un k)

theorem IsOrigin.locus_le (o : IsOrigin d B.toRoots a ω) (un : B.Under 𝔜) : ∀ᶠ S in high A,
    ∀ (k) (e : Fin (k + 1) → _) (Q Z) (π : Equiv.Perm _) (Z' : Set ℕ), IsFigure d Q Z e → StrictMono (π.symm ∘ e) → .inr a ∉ Q → .inr a ∉ Z →
      (∀ j : Fin k, j.1 ∈ Z' → ∃ q ∈ Q, q ∈ Z ∧ 0 < ex d q (e j.castSucc) (e j.succ) + ex d q (e j.succ) (e j.castSucc)) →
      (Cond.locus { zero := Z' } (𝔜.pt 0 k) S).comap (plainToLadder O D k) ≤ (sat (fl O S d Z π) (ω.comap (toK O D J n))).comap (figureAlgHom O D d Q e) := high_le (TripodOrigins.locus_le un o)

end ArtinAllFields.EF.LocalAtP.TripodSolutions
