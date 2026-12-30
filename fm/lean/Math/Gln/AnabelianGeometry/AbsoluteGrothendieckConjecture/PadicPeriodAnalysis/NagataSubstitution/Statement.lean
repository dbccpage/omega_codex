import Mathlib

universe u

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution

open MvPolynomial

noncomputable section

def contentOneSubmonoid (S : Type*) [CommRing S] [IsLocalRing S] (n : ℕ) :
    Submonoid (MvPolynomial (Fin n) S) where
  carrier := {f | MvPolynomial.map (IsLocalRing.residue S) f ≠ 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_ne_zero ha hb

abbrev contentOneLocalization (S : Type*) [CommRing S] [IsLocalRing S] (n : ℕ) :=
  Localization (contentOneSubmonoid S n)

def nagataPolySubst (S : Type*) [CommRing S] {g : ℕ} (N : Fin g → ℕ) :
    MvPolynomial (Fin (g + 1)) S →ₐ[S] MvPolynomial (Fin (g + 1)) S :=
  aeval (Fin.cases (X 0) (fun j => X j.succ + X 0 ^ N j))

def hasTailContentOneDenom (S : Type*) [CommRing S] [IsLocalRing S] {g : ℕ}
    (a : contentOneLocalization S (g + 1)) : Prop :=
  ∃ (f : MvPolynomial (Fin (g + 1)) S) (t : MvPolynomial (Fin g) S),
    t ∈ contentOneSubmonoid S g ∧
      a * algebraMap _ (contentOneLocalization S (g + 1)) (rename Fin.succ t) =
        algebraMap _ (contentOneLocalization S (g + 1)) f

def nagataUnitCoeff : Prop :=
  ∀ (S : Type u) [CommRing S] [IsLocalRing S],
    (∀ x ∈ IsLocalRing.maximalIdeal S, IsNilpotent x) →
    ∀ (g : ℕ) (q : MvPolynomial (Fin (g + 1)) S), q ∈ contentOneSubmonoid S (g + 1) →
      ∃ (N : Fin g → ℕ) (D : ℕ), IsUnit ((finSuccEquiv S g (nagataPolySubst S N q)).coeff D)

def unitCoeffDvdCancel : Prop :=
  ∀ (A : Type u) [CommRing A] (q h : Polynomial A) (t : A),
    (∃ D, IsUnit (q.coeff D)) → Polynomial.C t ∣ q * h → Polynomial.C t ∣ h

def nagataPolynomialityCriterion : Prop :=
  ∀ (S : Type u) [CommRing S] [IsLocalRing S],
    (∀ x ∈ IsLocalRing.maximalIdeal S, IsNilpotent x) →
    ∀ (g : ℕ) (q : MvPolynomial (Fin (g + 1)) S), q ∈ contentOneSubmonoid S (g + 1) →
      ∃ N : Fin g → ℕ, ∀ (a : contentOneLocalization S (g + 1)) (b : MvPolynomial (Fin (g + 1)) S),
        a * algebraMap _ (contentOneLocalization S (g + 1)) (nagataPolySubst S N q) =
            algebraMap _ (contentOneLocalization S (g + 1)) (nagataPolySubst S N b) →
          hasTailContentOneDenom S a →
            ∃ c : MvPolynomial (Fin (g + 1)) S, a = algebraMap _ (contentOneLocalization S (g + 1)) c

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution
