import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.ComplementarySummands
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SummandTwists.TwistedLimit
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}

theorem twist (O : Type) [CommRing O] [IsScal p O] (A : D.Cls) (C : Type) [Field C] [CharZero C] [IsAlgClosed C] [Algebra O C] : ∀ᶠ S in far A,
    ∀ (N : Num O C) (z : U₃ O D →ₐ[O] N.Λ) (f) (γ : D.K.G), Good S (d₃ D) (RingHom.ker z) → FreeAcross (d₃ D) D.K.G S (.range (vx D 2)) (RingHom.ker z) →
    Shape 0 z → z f ≠ 0 → Spread (((u₃ O D).map z).charpoly (d₃ D) γ) → ∃ k : ℕ, ∀ (u : WildPrime D.K) (j : ℤ), ∃ z' : U₃ O D →ₐ[O] N.Λ,
      plainSolutionIdeal O (d₃ D) D.K.G S ≤ RingHom.ker z' ∧ Shape (fun v => if v = u then p ^ k * j else 0) z' ∧ z' f ≠ 0 ∧
      Spread (((u₃ O D).map z').charpoly (d₃ D) γ) ∧ z'.comp (leg O D (ab D)) = z.comp (leg O D (ab D)) ∧
      IsTwist (figureAux (d₃ D) (Q₂ D) (vx D 2) ((u₃ O D).map z')) (figureAux (d₃ D) (Q₂ D) (vx D 2) ((u₃ O D).map z)) :=
  far_isLevel.mono fun _ lev N => SummandTwists.twist₃ (SummandTwists.p_mem N.E) (SummandTwists.dvd_pow O) lev.1

end ArtinAllFields.EF.LocalAtP.TripodSolutions
