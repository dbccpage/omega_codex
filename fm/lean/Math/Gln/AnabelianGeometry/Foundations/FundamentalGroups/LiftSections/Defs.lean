import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.SectionConstruction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def GenericPointIsFunctionField : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F], IsBaseChangeFunctionField k L A F → IsFunField A F

def PlaceFixingLiftContinuity : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 →
    ∀ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))),
      ¬ twOverSet A F (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) _ W.1 →
    ∀ U : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))), U.Normal →
      IsOpen (U : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))) →
      ∃ Vg : Subgroup (A ≃ₐ[L] A), IsOpen (Vg : Set (A ≃ₐ[L] A)) ∧ ∀ si ∈ Vg,
        ∀ τ : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) ≃+*
          twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))),
          (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si b))) →
          (∀ a : L, τ (algebraMap F _ (algebraMap L F a)) = algebraMap F _ (algebraMap L F a)) →
          (∀ m, τ m ∈ W.1 ↔ m ∈ W.1) →
          ∀ g g', twIsConj τ g g' → g' * g⁻¹ ∈ U

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}

def IsTameLiftActionAt
    (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (D : SdDatum l) (Φ : D.E ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (z : ℕ → k) (c : ℕ) (ep : D.E → ZMod (l ^ c)) (ka : ZMod (l ^ c))
    (iz : HPlace k L → ZMod (l ^ c)) (Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))) :
    Prop :=
  ∀ (V : HPlace k L) (O : ValuationSubring A), O.comap (algebraMap L A) = V.1 →
    ∀ ta : A ≃ₐ[L] A, (∀ y : A, ta y ∈ O ↔ y ∈ O) →
    ∀ τ : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) ≃+*
      twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))),
      (∀ y, τ (io y) = io y) →
      (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (ta b))) →
      (∀ m, τ m ∈ Wx.1 ↔ m ∈ Wx.1) →
      ∃ j : D.E, (∀ y, Φ j (io y) = io y) ∧ (∀ g g', twIsConj τ g g' → g' = Φ j * g * (Φ j)⁻¹) ∧
        ∀ m : ZMod (l ^ c), cntTame z c ta V m → ep j = ka * iz V * m
end

def CRdSixC2SecResStmt : Prop :=
  GenericPointLiftHypotheses → ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA]
    [Algebra F AA] (l : ℕ)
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
        (∀ (x0 : HPlace k L) (V0 : towerPlace k L A l (∅ : Set (HPlace k L)))
          (Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))),
          V0.1.comap (algebraMap L _) = x0.1 → Wx.1.comap io = V0.1 →
          IsTameLiftActionAt io D (GenericPointGroupIso e R) z c ep ka (Set.indicator {x0} (fun _ => 1)) Wx) ∧
        ∀ (Q : ℕ) (ph : twT k L A l (∅ : Set (HPlace k L)) ≃+* twT k L A l (∅ : Set (HPlace k L))),
          twFrob Q ph → ∀ Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))),
          (∀ y, Wx.1.valuation (io y - algebraMap F _ (algebraMap A F
            (((ph.symm y : twT k L A l (∅ : Set (HPlace k L))) : A) ^ Q))) < 1) →
          IsTameLiftActionAt io D (GenericPointGroupIso e R) z c ep ka
            (Set.indicator (fixedPlacesOfTowerAut ph) (fun _ => 1)) Wx

end G
end PadicSections

end
