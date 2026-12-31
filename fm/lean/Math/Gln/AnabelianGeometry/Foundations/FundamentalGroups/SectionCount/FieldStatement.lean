import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.TameResidueStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.GroupDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.CochainStatement

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def kummerResidueFactsAt (pi : (A ≃ₐ[L] A) →* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)))
    (cz : HPlace k L → (A ≃ₐ[L] A)) (c : ℕ) : Prop :=
  (∀ χ : (A ≃ₐ[L] A) →* Multiplicative (ZMod (l ^ c)), Continuous χ →
      {V | χ (cz V) ≠ 1}.Finite ∧ ∑ᶠ V, Multiplicative.toAdd (χ (cz V)) = 0) ∧
    (∀ f : HPlace k L → ZMod (l ^ c), (Function.support f).Finite → ∑ᶠ V, f V = 0 →
      ∃ χ : (A ≃ₐ[L] A) →* Multiplicative (ZMod (l ^ c)), Continuous χ ∧
        ∀ V, Multiplicative.toAdd (χ (cz V)) = f V) ∧
    ∀ b : (A ≃ₐ[L] A) → ZMod (l ^ c), IsLocallyConstant b →
      (∀ x y, pi y = 1 → b (x * y) = b x + b y ∧ b (y * x) = b y + b x) →
      (∀ V, b (cz V) = 0) → ∀ y, pi y = 1 → b y = 0

def noCuspKummerFacts : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ z : ℕ → k, twRoots k l z →
    CompactSpace (A ≃ₐ[L] A) ∧ Infinite (HPlace k L) ∧
    ∃ (pi : (A ≃ₐ[L] A) →* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)))
      (cz : HPlace k L → (A ≃ₐ[L] A)),
      Continuous pi ∧ Function.Surjective pi ∧ (∀ si, cntRes si (pi si)) ∧
      (∀ V, (∃ O : ValuationSubring A, O.comap (algebraMap L A) = V.1 ∧
          ∀ y : A, cz V y ∈ O ↔ y ∈ O) ∧ ∀ c : ℕ, cntTame (l := l) z c (cz V) V 1) ∧
      ∀ c : ℕ, kummerResidueFactsAt pi cz c

def rootsOfUnityAndPlacesExist : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) →
    (∃ z : ℕ → k, twRoots k l z) ∧ ∀ x : HPlace k L,
      ∃ W : towerPlace k L A l (insert x (∅ : Set (HPlace k L))), W.1.comap (algebraMap L _) = x.1

def frobeniusFixedPlacesFinite : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l Q : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) →
    ∀ ph : twT k L A l (∅ : Set (HPlace k L)) ≃+* twT k L A l ∅, twFrob Q ph →
      (fixedPlacesOfTowerAut ph).Finite

def frobeniusConjContinuous : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l Q : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) →
    ∀ ph : twT k L A l (∅ : Set (HPlace k L)) ≃+* twT k L A l ∅, twFrob Q ph →
      ∃ phD : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)) ≃ₜ* towerGaloisGroup₂ k L A l ∅, ∀ g, twIsConj ph g (phD g)

def sectionDescendsToQuotient : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ z : ℕ → k, twRoots k l z →
    ∀ (D : SdDatum l), cntAx D →
    ∀ (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)))
      (rho0 : DatumQuotientGroup D → (D.E ≃ₜ* D.E)), sdPush0 D rho0 →
    ∀ (pi : (A ≃ₐ[L] A) →* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))), Continuous pi →
      Function.Surjective pi → (∀ si, cntRes si (pi si)) → CompactSpace (A ≃ₐ[L] A) →
    ∀ (c : ℕ) (ep : D.E → ZMod (l ^ c)), isInvariantAdditiveResidue D ep → ∀ ka : ZMod (l ^ c),
    ∀ (th : DatumQuotientGroup D →* DatumQuotientGroup D), Continuous th →
    ∀ (thR : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)) → towerGaloisGroup₂ k L A l ∅ → Prop),
      (∀ g : DatumQuotientGroup D, ∀ g', thR (eb g) g' ↔ g' = eb (th g)) →
    ∀ iz : HPlace k L → ZMod (l ^ c), cntSec D rho0 eb z c ep ka thR iz →
    ∀ U : Subgroup D.E, U.Normal → IsOpen (U : Set D.E) →
      ∃ (AA : DatumQuotientGroup D → (D.E ≃* D.E)) (w : DatumQuotientGroup D → DatumQuotientGroup D → D.E)
        (b : (A ≃ₐ[L] A) → ZMod (l ^ c)),
        isSectionModGammaTwo D rho0 U th AA ∧ cntDefect D AA w ∧ IsLocallyConstant b ∧
        cntPullCob (fun si => eb.symm (pi si)) (defectCochain D ep w) b ∧
        ∀ (V : HPlace k L) (O : ValuationSubring A), O.comap (algebraMap L A) = V.1 →
          ∀ ta : A ≃ₐ[L] A, (∀ y : A, ta y ∈ O ↔ y ∈ O) →
            ∀ m : ZMod (l ^ c), cntTame z c ta V m → b ta = ka * iz V * m

end G
end PadicSections

end
