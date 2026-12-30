import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}

def CRdSixC2SecResFE
    (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (E : IntermediateField L (twT k L A l (∅ : Set (HPlace k L)))) :
    IntermediateField F (twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))) :=
  IntermediateField.adjoin F (io '' (E : Set (twT k L A l (∅ : Set (HPlace k L)))))

def CRdSixC2SecResKum
    (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (D : SdDatum l) (Φ : D.E ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (B : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))))
    (z : ℕ → k) (c : ℕ) (chi : D.E → ZMod (l ^ c))
    (y : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))) : Prop :=
  y ≠ 0 ∧
  (∀ j ∈ sdJ D, Φ j y = algebraMap F _ (algebraMap L F (algebraMap k L (z c))) ^ (chi j).val * y) ∧
  B.valuation (y ^ (l ^ c)) = 1 ∧
  ∃ E : IntermediateField L (twT k L A l (∅ : Set (HPlace k L))), FiniteDimensional L E ∧
    l ^ c ∣ Module.finrank L E ∧
    ∃ hf : y ^ (l ^ c) ∈ CRdSixC2SecResFE io E,
      letI : Algebra A (CRdSixC2SecResFE io E) :=
        ((algebraMap F (CRdSixC2SecResFE io E)).comp (algebraMap A F)).toAlgebra
      ∃ Hd Dv : HDiv A (CRdSixC2SecResFE io E),
        (∀ P : HPlace A (CRdSixC2SecResFE io E), (Hd P = 1 ↔ ∃ P0 ∈ ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)),
            P.1.comap (algebraMap F (CRdSixC2SecResFE io E)) = P0.1) ∧ (Hd P = 0 ∨ Hd P = 1)) ∧
        IsDivOf A (CRdSixC2SecResFE io E) ⟨_, hf⟩ (Hd + ((l ^ c : ℕ) : ℤ) • Dv)
end

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}

def CRdSixC2SecResValAt
    (io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (D : SdDatum l) (Φ : D.E ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))
    (z : ℕ → k) (c : ℕ) (chi : D.E → ZMod (l ^ c))
    (iz : HPlace k L → ZMod (l ^ c)) (Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))) : Prop :=
  ∀ (V : HPlace k L) (O : ValuationSubring A), O.comap (algebraMap L A) = V.1 →
    ∀ ta : A ≃ₐ[L] A, (∀ y : A, ta y ∈ O ↔ y ∈ O) →
    ∀ τ : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))),
      (∀ y, τ (io y) = io y) →
      (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (ta b))) →
      (∀ m, τ m ∈ Wx.1 ↔ m ∈ Wx.1) →
      ∀ j ∈ sdJ D, (∀ y, Φ j (io y) = io y) →
        (∀ g g', twIsConj τ g g' → g' = Φ j * g * (Φ j)⁻¹) →
        ∀ m : ZMod (l ^ c), cntTame z c ta V m → chi j = iz V * m
end

def CRdSixC2SecResOneStmt : Prop :=
  ∀ (A K Kb : Type) [Field A] [Field K] [Algebra A K] [Field Kb] (O : ValuationSubring A)
    [Algebra (IsLocalRing.ResidueField O) Kb] (S : Set (HPlace A K)), IsClosedEquicharRankOneValuedField A O →
    ∀ (R : GoodReductionWithPlaces A O K Kb S) (b : K), b ∈ R.Gr.A →
    ∀ (P : HPlace A K) (Wb : HPlace (IsLocalRing.ResidueField O) Kb), R.Gr.RedAt P Wb →
      (∀ P' : HPlace A K, R.Gr.RedAt P' Wb → b ∈ P'.1) →
      ∃ (a : A) (ha : a ∈ O), P.1.valuation (b - algebraMap A K a) < 1 ∧
        Wb.1.valuation (R.Gr.red b - algebraMap _ Kb (IsLocalRing.residue O ⟨a, ha⟩)) < 1

def CRdSixC2SecResKumStmt : Prop :=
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
      ∃ ka : ZMod (l ^ c), IsUnit ka ∧ ∃ (chi : D.E → ZMod (l ^ c)) (y : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))),
        CRdSixC2SecResKum io D (GenericPointGroupIso e R) R.B z c chi y ∧ ∀ j ∈ sdJ D, ep j = ka * chi j

def CRdSixC2SecResInnStmt : Prop :=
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
    ∀ (V : HPlace k L) (O' : ValuationSubring A), O'.comap (algebraMap L A) = V.1 →
      ∀ ta : A ≃ₐ[L] A, (∀ y : A, ta y ∈ O' ↔ y ∈ O') →
      ∀ τ : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))),
        (∀ y, τ (io y) = io y) →
        (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (ta b))) →
        ∃ j ∈ sdJ D, (∀ y, GenericPointGroupIso e R j (io y) = io y) ∧
          ∀ g g', twIsConj τ g g' → g' = GenericPointGroupIso e R j * g * (GenericPointGroupIso e R j)⁻¹

def CRdSixC2SecResValPtStmt : Prop :=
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
    ∀ (c : ℕ) (chi : D.E → ZMod (l ^ c)) (y : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))),
      CRdSixC2SecResKum io D (GenericPointGroupIso e R) R.B z c chi y →
      ∀ (x0 : HPlace k L) (V0 : towerPlace k L A l (∅ : Set (HPlace k L))) (Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))),
        V0.1.comap (algebraMap L _) = x0.1 → Wx.1.comap io = V0.1 →
        CRdSixC2SecResValAt io D (GenericPointGroupIso e R) z c chi (Set.indicator {x0} (fun _ => 1)) Wx

def CRdSixC2SecResValFrStmt : Prop :=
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
    ∀ (c : ℕ) (chi : D.E → ZMod (l ^ c)) (y : twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))),
      CRdSixC2SecResKum io D (GenericPointGroupIso e R) R.B z c chi y →
      ∀ (Q : ℕ) (ph : twT k L A l (∅ : Set (HPlace k L)) ≃+* twT k L A l (∅ : Set (HPlace k L))),
        twFrob Q ph → ∀ Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))),
        (∀ y, Wx.1.valuation (io y - algebraMap F _ (algebraMap A F
          (((ph.symm y : twT k L A l (∅ : Set (HPlace k L))) : A) ^ Q))) < 1) →
        CRdSixC2SecResValAt io D (GenericPointGroupIso e R) z c chi (Set.indicator (fixedPlacesOfTowerAut ph) (fun _ => 1)) Wx

end G
end PadicSections

end
