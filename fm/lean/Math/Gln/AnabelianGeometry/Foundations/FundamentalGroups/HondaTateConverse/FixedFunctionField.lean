import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.HomologyForm
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt

namespace PadicSections
namespace G

open Classical B ProSigmaTower

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

def towerFixedField {p : ℕ} (N : Subgroup (primeToPGaloisGroup k L A p)) : Subfield (primeToPTower k L A p) :=
  fixedSubfieldOfSet ((fun σ : primeToPGaloisGroup k L A p => σ.toRingEquiv) '' (N : Set (primeToPGaloisGroup k L A p)))

noncomputable def towerFixedFieldAlgebra {p : ℕ} (N : Subgroup (primeToPGaloisGroup k L A p)) :
    Algebra k (towerFixedField (k := k) (L := L) (A := A) N) :=
  (RingHom.codRestrict ((algebraMap L (primeToPTower k L A p)).comp (algebraMap k L))
    (towerFixedField (k := k) (L := L) (A := A) N) (by
      rintro c _ ⟨σ, -, rfl⟩
      exact σ.commutes _)).toAlgebra

def ConjPreservesInertia : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ N : Subgroup (primeToPGaloisGroup k L A p), IsOpen (N : Set (primeToPGaloisGroup k L A p)) →
    ∀ (g₀ : primeToPGaloisGroup k L A p) (j : ℕ), 1 ≤ j → N.map (semidirectConj₂ V.ph g₀ j) = N →
      PreservesSubgroupAndSet (semidirectConj₂ V.ph g₀ j) N (inertiaOffOrbits N V.c ∅)

def FixedFieldIsFunctionField : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ N : Subgroup (primeToPGaloisGroup k L A p), IsOpen (N : Set (primeToPGaloisGroup k L A p)) →
    ∀ (g₀ : primeToPGaloisGroup k L A p) (j : ℕ), 1 ≤ j → N.map (semidirectConj₂ V.ph g₀ j) = N →
      letI := towerFixedFieldAlgebra (k := k) (L := L) (A := A) N
      IsFunField k (towerFixedField (k := k) (L := L) (A := A) N) ∧ (∃ gN : ℕ, IsGenus k (towerFixedField (k := k) (L := L) (A := A) N) (gN : ℤ)) ∧
      ∃ s : ConstantPreservingAut₃ k (towerFixedField (k := k) (L := L) (A := A) N), (∀ t : (towerFixedField (k := k) (L := L) (A := A) N), ((s.σ t : (towerFixedField (k := k) (L := L) (A := A) N)) : primeToPTower k L A p) = g₀ (((ps : RingAut (primeToPTower k L A p)) ^ j) t)) ∧
        (∀ c : k, s.σ (algebraMap k (towerFixedField (k := k) (L := L) (A := A) N) c) = algebraMap k (towerFixedField (k := k) (L := L) (A := A) N) (c ^ (q ^ j))) ∧
        ∀ x : (towerFixedField (k := k) (L := L) (A := A) N), {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite

def FixedFieldPlacesOrbits : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ N : Subgroup (primeToPGaloisGroup k L A p), IsOpen (N : Set (primeToPGaloisGroup k L A p)) →
      letI := towerFixedFieldAlgebra (k := k) (L := L) (A := A) N
      ∃ e : Quotient (MulAction.orbitRel N (primeToPTowerPlaces k L A p)) ≃ HPlace k (towerFixedField (k := k) (L := L) (A := A) N),
        ∀ x : primeToPTowerPlaces k L A p, (e (Quotient.mk _ x)).1 = x.1.comap (towerFixedField (k := k) (L := L) (A := A) N).subtype

def FixedFieldRamification : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ N : Subgroup (primeToPGaloisGroup k L A p), IsOpen (N : Set (primeToPGaloisGroup k L A p)) →
      ∀ x : primeToPTowerPlaces k L A p, ∃ π : (towerFixedField (k := k) (L := L) (A := A) N), x.1.valuation (π : primeToPTower k L A p) < 1 ∧
        (∀ a : (towerFixedField (k := k) (L := L) (A := A) N), x.1.valuation (a : primeToPTower k L A p) < 1 →
          x.1.valuation (a : primeToPTower k L A p) ≤ x.1.valuation (π : primeToPTower k L A p)) ∧
        ∀ t : L, x.1.valuation (algebraMap L _ t) < 1 →
          (∀ a : L, x.1.valuation (algebraMap L _ a) < 1 →
            x.1.valuation (algebraMap L _ a) ≤ x.1.valuation (algebraMap L _ t)) →
          x.1.valuation (algebraMap L _ t) =
            x.1.valuation (π : primeToPTower k L A p) ^ inertiaExponent N V.c x

def AutRestrictsToSubgroup : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ N : Subgroup (primeToPGaloisGroup k L A p), IsOpen (N : Set (primeToPGaloisGroup k L A p)) →
      ∀ τ : A ≃ₐ[L] A, (∀ t : (towerFixedField (k := k) (L := L) (A := A) N), τ ((t : primeToPTower k L A p) : A) = ((t : primeToPTower k L A p) : A)) →
        ∃ σ ∈ N, ∀ t : primeToPTower k L A p, ((σ t : primeToPTower k L A p) : A) = τ (t : A)

def KummerUnramifiedCharsFree : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ N : Subgroup (primeToPGaloisGroup k L A p), IsOpen (N : Set (primeToPGaloisGroup k L A p)) →
    ∀ (g₀ : primeToPGaloisGroup k L A p) (j : ℕ), 1 ≤ j → N.map (semidirectConj₂ V.ph g₀ j) = N →
      letI := towerFixedFieldAlgebra (k := k) (L := L) (A := A) N
      ∀ s : ConstantPreservingAut₃ k (towerFixedField (k := k) (L := L) (A := A) N), (∀ t : (towerFixedField (k := k) (L := L) (A := A) N), ((s.σ t : (towerFixedField (k := k) (L := L) (A := A) N)) : primeToPTower k L A p) = g₀ (((ps : RingAut (primeToPTower k L A p)) ^ j) t)) →
      ∀ gN : ℕ, IsGenus k (towerFixedField (k := k) (L := L) (A := A) N) (gN : ℤ) →
      ∀ (l : ℕ) (_ : Fact l.Prime), l ≠ p →
      ∀ hσ : PreservesSubgroupAndSet (semidirectConj₂ V.ph g₀ j) N (inertiaOffOrbits N V.c ∅),
      ∃ (_ : Module.Free ℤ_[l] (posX l N (inertiaOffOrbits N V.c ∅)))
        (_ : Module.Finite ℤ_[l] (posX l N (inertiaOffOrbits N V.c ∅))),
        Module.finrank ℤ_[l] (posX l N (inertiaOffOrbits N V.c ∅)) = 2 * gN ∧
        (∀ c : ℕ, 1 ≤ c → ∃ (b : Module.Basis (Fin (2 * gN)) ℤ_[l] (posX l N (inertiaOffOrbits N V.c ∅)))
          (x : Fin (2 * gN) → Pic k (towerFixedField (k := k) (L := L) (A := A) N)) (M : Matrix (Fin (2 * gN)) (Fin (2 * gN)) ℤ),
          (∀ i, x i ∈ HR.pic0Set k (towerFixedField (k := k) (L := L) (A := A) N) ∧ (l ^ c : ℕ) • x i = 0) ∧
          (∀ a : Fin (2 * gN) → ℤ, ∑ i, a i • x i = 0 → ∀ i, ((l ^ c : ℕ) : ℤ) ∣ a i) ∧
          (∀ y ∈ HR.pic0Set k (towerFixedField (k := k) (L := L) (A := A) N), (l ^ c : ℕ) • y = 0 → ∃ a : Fin (2 * gN) → ℤ, y = ∑ i, a i • x i) ∧
          (∀ j', Pic.push s (x j') = ∑ i, M i j' • x i) ∧
          ((∀ i i', PadicInt.toZModPow c (LinearMap.toMatrix b b
              (((q ^ j : ℕ) : ℤ_[l]) • pullbackCharacters l N (inertiaOffOrbits N V.c ∅) _ hσ) i i') = (M i i' : ZMod (l ^ c))) ∨
           (∀ i i', PadicInt.toZModPow c (LinearMap.toMatrix b b
              (((q ^ j : ℕ) : ℤ_[l]) • pullbackCharacters l N (inertiaOffOrbits N V.c ∅) _ hσ) i i') = (M i' i : ZMod (l ^ c))))) ∧
        ∀ (a : ℕ) (f : N →* Multiplicative (ZMod (l ^ a))), IsOpen (f.ker : Set N) →
          (∀ n : N, (n : primeToPGaloisGroup k L A p) ∈ inertiaOffOrbits N V.c ∅ → f n = 1) →
          ∃ ch : posX l N (inertiaOffOrbits N V.c ∅), ∀ n : N,
            Multiplicative.toAdd (f n) = PadicInt.toZModPow a (ch.1 n)

end G
end PadicSections
