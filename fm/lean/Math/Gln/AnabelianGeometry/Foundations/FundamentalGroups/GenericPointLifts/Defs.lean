import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def GenericPointLiftHypotheses : Prop :=
  BaseChangeFunctionFieldExists ∧ ConstantReductionRankOne ∧ TowerAutomorphismExtension ∧ ResidueAutomorphismInduced ∧ TrivialLiftActsInner ∧ LiftActionContinuous ∧
    GaussRingPreserved ∧ TowerPlacesOverPoints ∧ TowerReductionExists ∧ TowerEmbeddingExists ∧ RankOneOverPlace

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}

def InducedLiftAutomorphisms (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))) (D : SdDatum l)
    (Φ : D.E ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (si : A ≃ₐ[L] A) (h : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))) : Set (D.E ≃ₜ* D.E) :=
  {α | ∃ τ : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))),
    (∀ y, τ (io y) = io (h y)) ∧
    (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si b))) ∧
    ∀ x : D.E, twIsConj τ (Φ x) (Φ (α x))}

def GenericPointReductionContext (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x (∅ : Set (HPlace k L))))
    (Wc : Fin 0 → towerPlace k L A l (insert x (∅ : Set (HPlace k L)))) (D : SdDatum l)
    (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x (∅ : Set (HPlace k L)))) (hr : D.r = 0)
    (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))) (O : ValuationSubring A)
    [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (_R : TowerReduction k L A F AA O G l (∅ : Set (HPlace k L)) x (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) io) :
    Prop :=
  IsBaseChangeFunctionField k L A F ∧ IsAlgClosed AA ∧ Algebra.IsAlgebraic F AA ∧
  towerDatumHypotheses ∅ x z W Wc ∧ isTowerDatum z W Wc D e hr eb ∧
  (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) ∧
  O.comap (algebraMap L A) = x.1 ∧
  (∀ (c : k) (h : algebraMap k A c ∈ O),
    algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c) ∧
  (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) ∧
  ∀ (y₀ : twT k L A l (∅ : Set (HPlace k L))) (y : twT k L A l (insert x (∅ : Set (HPlace k L)))), (y : A) = (y₀ : A) → (y ∈ W.1 ↔ (y : A) ∈ O)

def GenericPointGroupIso {x : HPlace k L} {D : SdDatum l}
    (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x (∅ : Set (HPlace k L)))) {O : ValuationSubring A}
    [Algebra (IsLocalRing.ResidueField O) L] {G : GoodRed A O F L}
    {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    (R : TowerReduction k L A F AA O G l (∅ : Set (HPlace k L)) x (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) io) :
    D.E ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) :=
  e.trans R.red.symm
end

def GenericPointIsoRestriction : Prop :=
  GenericPointLiftHypotheses → ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] (l : ℕ)
    (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x (∅ : Set (HPlace k L))))
    (Wc : Fin 0 → towerPlace k L A l (insert x (∅ : Set (HPlace k L)))) (D : SdDatum l)
    (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x (∅ : Set (HPlace k L)))) (hr : D.r = 0)
    (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))) (O : ValuationSubring A)
    [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (R : TowerReduction k L A F AA O G l (∅ : Set (HPlace k L)) x (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) io),
    GenericPointReductionContext x z W Wc D e hr eb O G io R →
    ∀ (x' : D.E) (y : twT k L A l (∅ : Set (HPlace k L))), (GenericPointGroupIso e R) x' (io y) = io (eb (sdPi D x') y)
def PairLiftExists : Prop :=
  GenericPointLiftHypotheses → ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] (l : ℕ)
    (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x (∅ : Set (HPlace k L))))
    (Wc : Fin 0 → towerPlace k L A l (insert x (∅ : Set (HPlace k L)))) (D : SdDatum l)
    (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x (∅ : Set (HPlace k L)))) (hr : D.r = 0)
    (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))) (O : ValuationSubring A)
    [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (R : TowerReduction k L A F AA O G l (∅ : Set (HPlace k L)) x (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) io),
    GenericPointReductionContext x z W Wc D e hr eb O G io R →
    ∀ (si : A ≃ₐ[L] A) (h : twT k L A l (∅ : Set (HPlace k L)) ≃ₐ[L] twT k L A l (∅ : Set (HPlace k L))), ((InducedLiftAutomorphisms io D (GenericPointGroupIso e R)) si h).Nonempty
def LiftPreservesGeneratorConjugacy : Prop :=
  GenericPointLiftHypotheses → ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] (l : ℕ)
    (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x (∅ : Set (HPlace k L))))
    (Wc : Fin 0 → towerPlace k L A l (insert x (∅ : Set (HPlace k L)))) (D : SdDatum l)
    (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x (∅ : Set (HPlace k L)))) (hr : D.r = 0)
    (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))) (O : ValuationSubring A)
    [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (R : TowerReduction k L A F AA O G l (∅ : Set (HPlace k L)) x (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) io),
    GenericPointReductionContext x z W Wc D e hr eb O G io R →
    ∀ (si : A ≃ₐ[L] A) (g : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))), cntRes si g →
      ∀ α ∈ (InducedLiftAutomorphisms io D (GenericPointGroupIso e R)) si g, ∃ j ∈ sdJ D, α D.de = j * D.de * j⁻¹
def LiftTrivialNearIdentity : Prop :=
  GenericPointLiftHypotheses → ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] (l : ℕ)
    (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x (∅ : Set (HPlace k L))))
    (Wc : Fin 0 → towerPlace k L A l (insert x (∅ : Set (HPlace k L)))) (D : SdDatum l)
    (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x (∅ : Set (HPlace k L)))) (hr : D.r = 0)
    (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))) (O : ValuationSubring A)
    [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (R : TowerReduction k L A F AA O G l (∅ : Set (HPlace k L)) x (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) io),
    GenericPointReductionContext x z W Wc D e hr eb O G io R →
    ∀ U : Subgroup D.E, U.Normal → IsOpen (U : Set D.E) →
      ∃ Vg : Subgroup (A ≃ₐ[L] A), IsOpen (Vg : Set (A ≃ₐ[L] A)) ∧ ∀ si ∈ Vg,
        ∀ g : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)), cntRes si g →
          ∃ α ∈ (InducedLiftAutomorphisms io D (GenericPointGroupIso e R)) si g, ∀ x' : D.E, α x' * x'⁻¹ ∈ U
def AutomorphismFixesCompositum : Prop :=
  GenericPointLiftHypotheses → ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] (l : ℕ)
    (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x (∅ : Set (HPlace k L))))
    (Wc : Fin 0 → towerPlace k L A l (insert x (∅ : Set (HPlace k L)))) (D : SdDatum l)
    (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x (∅ : Set (HPlace k L)))) (hr : D.r = 0)
    (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))) (O : ValuationSubring A)
    [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (R : TowerReduction k L A F AA O G l (∅ : Set (HPlace k L)) x (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) io),
    GenericPointReductionContext x z W Wc D e hr eb O G io R →
    ∀ τ : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))), (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F b)) →
      (∀ a : L, τ (algebraMap F _ (algebraMap L F a)) = algebraMap F _ (algebraMap L F a)) →
      ∀ f : F, τ (algebraMap F _ f) = algebraMap F _ f
def IsTameSection {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    (D : SdDatum l) (z : ℕ → k) (c : ℕ) (ep : D.E → ZMod (l ^ c)) (ka : ZMod (l ^ c))
    (iz : HPlace k L → ZMod (l ^ c)) (a : (A ≃ₐ[L] A) → (D.E ≃ₜ* D.E)) : Prop :=
  (∀ (si si' : A ≃ₐ[L] A) (x : D.E), a (si * si') x = a si (a si' x)) ∧
  (∀ U : Subgroup D.E, U.Normal → IsOpen (U : Set D.E) →
    ∃ Vg : Subgroup (A ≃ₐ[L] A), IsOpen (Vg : Set (A ≃ₐ[L] A)) ∧
      ∀ si ∈ Vg, ∀ x : D.E, a si x * x⁻¹ ∈ U) ∧
  ∀ (V : HPlace k L) (O : ValuationSubring A), O.comap (algebraMap L A) = V.1 →
    ∀ ta : A ≃ₐ[L] A, (∀ y : A, ta y ∈ O ↔ y ∈ O) →
      ∃ j ∈ sdJ D, (∀ x : D.E, a ta x = j * x * j⁻¹) ∧
        ∀ m : ZMod (l ^ c), cntTame z c ta V m → ep j = ka * iz V * m

def TameSectionsThroughLifts : Prop :=
  GenericPointLiftHypotheses → ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] (l : ℕ)
    (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x (∅ : Set (HPlace k L))))
    (Wc : Fin 0 → towerPlace k L A l (insert x (∅ : Set (HPlace k L)))) (D : SdDatum l)
    (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x (∅ : Set (HPlace k L)))) (hr : D.r = 0)
    (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))) (O : ValuationSubring A)
    [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (R : TowerReduction k L A F AA O G l (∅ : Set (HPlace k L)) x (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) io),
    GenericPointReductionContext x z W Wc D e hr eb O G io R →
    ∀ (c : ℕ) (ep : D.E → ZMod (l ^ c)), isInvariantAdditiveResidue D ep →
      ∃ ka : ZMod (l ^ c), IsUnit ka ∧
        (∀ x0 : HPlace k L, ∃ a : (A ≃ₐ[L] A) → (D.E ≃ₜ* D.E),
          (∀ si, a si ∈ (InducedLiftAutomorphisms io D (GenericPointGroupIso e R)) si 1) ∧ IsTameSection D z c ep ka (Set.indicator {x0} (fun _ => 1)) a) ∧
        ∀ (Q : ℕ) (ph : twT k L A l (∅ : Set (HPlace k L)) ≃+* twT k L A l (∅ : Set (HPlace k L))), twFrob Q ph →
          ∃ a : (A ≃ₐ[L] A) → (D.E ≃ₜ* D.E),
            (∀ si g g', cntRes si g → twIsConj ph g g' → a si ∈ (InducedLiftAutomorphisms io D (GenericPointGroupIso e R)) si g') ∧
            IsTameSection D z c ep ka (Set.indicator (fixedPlacesOfTowerAut ph) (fun _ => 1)) a
def AutomorphismRestrictsToTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (si : A ≃ₐ[L] A), ∃ g : towerGaloisGroup₂ k L A l S, cntRes si g

def TowerAutomorphismExtends : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), IsAlgClosed A → Algebra.IsAlgebraic L A →
    (∀ g : towerGaloisGroup₂ k L A l S, ∃ si : A ≃ₐ[L] A, cntRes si g) ∧
    ∀ Vg : Subgroup (A ≃ₐ[L] A), IsOpen (Vg : Set (A ≃ₐ[L] A)) →
      ∃ V : Set (towerGaloisGroup₂ k L A l S), IsOpen V ∧ (1 : towerGaloisGroup₂ k L A l S) ∈ V ∧
        ∀ g ∈ V, ∃ si ∈ Vg, cntRes si g

def ValuationRingExtendsFromTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (x : HPlace k L), IsAlgClosed A → Algebra.IsAlgebraic L A →
    ∀ W : towerPlace k L A l (insert x (∅ : Set (HPlace k L))), W.1.comap (algebraMap L _) = x.1 →
      ∃ O : ValuationSubring A, O.comap (algebraMap L A) = x.1 ∧
        ∀ (y₀ : twT k L A l (∅ : Set (HPlace k L))) (y : twT k L A l (insert x (∅ : Set (HPlace k L)))), (y : A) = (y₀ : A) → (y ∈ W.1 ↔ (y : A) ∈ O)

end G
end PadicSections

end
