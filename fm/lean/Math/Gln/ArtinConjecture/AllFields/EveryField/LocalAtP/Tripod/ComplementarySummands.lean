import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SubstitutionSolutions
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SummandTwists.BlockDiagonalSum
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}

theorem link {k'} {e' : Fin (k' + 1) → Fin (n + 1)} (h : IsFigure d Q Z e) (h' : IsFigure d Q Z e') (co : Bijective (Sum.elim e e'))
    (sy : H = D.K.G ∨ H = D.F ∧ Symm d Q) (lev : D.IsLevel A.set S) (z : PlainUniversalRing O D J n →ₐ[O] E.Λ) [IsLocalHom z] (mem : plainSolutionIdeal O d H S ≤ RingHom.ker z)
    (sep : ∀ v ∈ S.primes, ¬ Wild v → ((atP (RingHom.ker z)).charpoly d (frob v)).Separable) (fr : FreeAcross d H S (.range e') (RingHom.ker z))
    (ne : ∀ q ∉ Q, z (parameters₂ (uP O D J n) q) ≠ 0) (sp : SplitAt e ((uP O D J n).map z).toLoc)
    {R : ArtinLocalAlgebra E.κ} (τ : Fin n ⊕ J → R) (res : ∀ q, R.r (τ q) = algebraMap _ _ (z (parameters₂ (uP O D J n) q))) (zero : ∀ q ∈ Z, τ q = 0)
    (x : Tay E (PlainUniversalRingEmpty O D k) R) (x' : Tay E (PlainUniversalRingEmpty O D k') R) (pt : x.pt = z.comp (figureAlgHom O D d Q e)) (pt' : x'.pt = z.comp (figureAlgHom O D d Q e'))
    (s : plainSolutionIdeal O 0 H S ≤ x.ker) (s' : plainSolutionIdeal O 0 H S ≤ x'.ker) (t : x.sol.t = figureParam d Q e τ) (t' : x'.sol.t = figureParam d Q e' τ) (w : x'.sol.w = x.sol.w) :
    ∃ y : Tay E (PlainUniversalRing O D J n) R, y.pt = z ∧ plainSolutionIdeal O d H S ≤ y.ker ∧ parameters₂ y.sol = τ ∧ SplitAt e y.sol.toLoc ∧ y.comp (figureAlgHom O D d Q e) = x ∧
      (figureAux d Q e' y.sol).toLoc = x'.sol.toLoc ∧ IsTwist (figureAux d Q e' y.sol) x'.sol :=
  SummandTwists.Two.link ⟨h, h', co⟩ sy lev z mem sep fr ne sp τ res zero x x' pt pt' s s' t t' w

end ArtinAllFields.EF.LocalAtP.TripodSolutions
