import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def isTowerDatum {S : Set (HPlace k L)} {x : HPlace k L} (z : ℕ → k)
    (W : towerPlace k L A l (insert x S)) {r : ℕ} (Wc : Fin r → towerPlace k L A l (insert x S))
    (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hr : D.r = r)
    (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S) : Prop :=
  (∀ (g : D.E) (y : twT k L A l S) (y' : twT k L A l (insert x S)), (y' : A) = (y : A) →
    ((eb (g : DatumQuotientGroup D) y : twT k L A l S) : A) = ((e g y' : twT k L A l (insert x S)) : A)) ∧
  twCan z W (e D.de) ∧ (∀ i, twCan z (Wc i) (e (D.c (Fin.cast hr.symm i)))) ∧
  (twStab W = (Subgroup.zpowers (e D.de)).topologicalClosure) ∧
  (∀ i, twStab (Wc i) = (Subgroup.zpowers (e (D.c (Fin.cast hr.symm i)))).topologicalClosure) ∧
  ((sdJ D).map e.toMulEquiv.toMonoidHom =
    (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure)

def towerDatumHypotheses (S : Set (HPlace k L)) (x : HPlace k L) (z : ℕ → k)
    (W : towerPlace k L A l (insert x S)) {r : ℕ} (Wc : Fin r → towerPlace k L A l (insert x S)) : Prop :=
  twTowHyp k L A l S ∧ x ∉ S ∧ twRoots k l z ∧ W.1.comap (algebraMap L _) = x.1 ∧
    (∀ i, ∃ V ∈ S, (Wc i).1.comap (algebraMap L _) = V.1) ∧
    ∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1

def frobeniusPushAt : Prop :=
  ∀ (S : Set (HPlace k L)) (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x S)) (r : ℕ)
    (Wc : Fin r → towerPlace k L A l (insert x S)), towerDatumHypotheses S x z W Wc →
    ∀ (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hr : D.r = r)
      (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S), isTowerDatum z W Wc D e hr eb →
    ∀ (Q : ℕ) (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S)), twFrob Q php →
      Q % l = 1 → W.1.comap php.toRingHom = W.1 →
    ∀ phD : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D,
      (∀ g g' : D.E, twIsConj php (e g) (e g') → phD (g : DatumQuotientGroup D) = (g' : DatumQuotientGroup D)) →
      ∃ rho : DatumQuotientGroup D → ℕ → (D.E ≃ₜ* D.E), sdPush D phD Q rho ∧
        ∀ g g' : D.E, twIsConj php (e g) (e g') → rho 1 1 g = g'

def frobeniusPush : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    frobeniusPushAt (k := k) (L := L) (A := A) (l := l)


end G
end PadicSections

end
