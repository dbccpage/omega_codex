import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.Main
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.FreePoints
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {𝔭 𝔮 : Ideal (PlainUniversalRing O D J n)}
  {I : Set (Fin (n + 1))} (h : Std D d H) (lev : D.IsLevel A.set S) (q : 𝔭.IsPrime) (l : plainSolutionIdeal O d H S ≤ 𝔭)
  (sep : ∀ v ∈ S.primes, ¬ Wild v → ((atP 𝔭).charpoly d (frob v)).Separable)
include h lev q l sep

theorem FreeAt.smoothAt (f : FreeAt d H S 𝔭) : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d H) (plainSolutionIdeal O d H S) 𝔭 := Smo.smoothAt h lev q l sep f

omit h lev q l sep in
def part {R : Type} [CommRing R] (I : Set (Fin (n + 1))) (a : R) (y : Mat n R) : Mat n R :=
  .of fun i k => if i ∈ I ↔ k ∈ I then (if i ∈ I then a else 1) * y i k else 0

theorem FreeAcross.lift (fr : FreeAcross d H S I 𝔭) {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {f : R →ₐ[E.κ] R'} (onto : Function.Surjective f)
    (x : Tay E (PlainUniversalRing O D J n) R') [IsLocalHom x.pt] (e : x.prime = 𝔭) (hx : plainSolutionIdeal O d H S ≤ x.ker)
    {Q : Pl D J n R} (hQ : IsPlainSolution d H E.Λ S Q) (s : Q.Splits d I)
    (r : ∀ g, (part I 1 (Q.r g)).map f = part I 1 (x.sol.r g)) (j : ∀ v, (part I 1 (Q.j v).y).map f = part I 1 (x.sol.j v).y)
    {L : Loc D.K n R} (hL : IsPlainLocalData d H E.Λ L Q.l) (t : L.t = Q.t) (c : ∀ v g, part I 1 (L.c v g).y = part I 1 (Q.c v g).y)
    (eL : L.map f = x.sol.toLoc) (el : f ∘ Q.l = x.sol.l) :
    ∃ y : Tay E (PlainUniversalRing O D J n) R, y.map f = x ∧ plainSolutionIdeal O d H S ≤ y.ker ∧ y.sol.toLoc = L ∧ y.sol.l = Q.l ∧
      (∀ g, ∃ a, part I 1 (y.sol.r g) = part I a (Q.r g)) ∧ ∀ v, ∃ a, part I 1 (y.sol.j v).y = part I a (Q.j v).y :=
  have := Smo.isCNL_quotient_of_le h q l
  Smo.lift h lev (FractionRing (PlainUniversalRing O D J n ⧸ 𝔭)) (Ideal.Quotient.mkₐ O 𝔭) Ideal.Quotient.mk_surjective (atP 𝔭) rfl sep fr onto x
    (e.trans (Ideal.Quotient.mkₐ_ker O 𝔭).symm) hx hQ s r j hL t c eL el

end ArtinAllFields.EF.LocalAtP
