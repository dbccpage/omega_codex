import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyConditions
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeightedAbstractCalculus
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section CurveFamilyCalculus

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] {π : E →* HE.GK K}

structure FrobeniusWitness (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (m b : ℕ) where
  s : ValuationSubring (HE.Cl K)
  d : ℕ
  g : HE.GK K
  hs : s ∈ PL
  hg : g ∈ Gla m b
  hpow : ∀ j : ℕ, HE.act (g ^ j) s = s
  hFr : HE.Fr p g s d

variable {C : CurveFamilyAnyGenus p l n K π} {PL : Set (ValuationSubring (HE.Cl K))} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}
  {m b : ℕ}

def PtQ (C : CurveFamilyAnyGenus p l n K π) (s : ValuationSubring (HE.Cl K)) (V : ValuationSubring (C.L s)) : Prop :=
  V ≠ ⊤ ∧ (∀ c : kF (K := K) p, algebraMap _ (C.L s) c ∈ V) ∧ ∀ i, V ≠ (C.S s i).1

abbrev PtG (w : FrobeniusWitness C PL Gla m b) : Type := {V : ValuationSubring (C.L w.s) // PtQ C w.s V}

def valuationSubringMapEquiv {L : Type} [Field L] (σ : L ≃+* L) : ValuationSubring L ≃ ValuationSubring L where
  toFun V := V.comap σ.symm.toRingHom
  invFun V := V.comap σ.toRingHom
  left_inv V := by ext x; simp [ValuationSubring.mem_comap]
  right_inv V := by ext x; simp [ValuationSubring.mem_comap]

open Classical in
def frG (w : FrobeniusWitness C PL Gla m b) (d' : ℕ) : Equiv.Perm (PtG w) :=
  if h : ∀ V, PtQ C w.s V ↔ PtQ C w.s (valuationSubringMapEquiv (C.tr (w.g ^ (d' / w.d)) w.s w.s (w.hpow _)) V) then
    Equiv.subtypeEquiv (valuationSubringMapEquiv (C.tr (w.g ^ (d' / w.d)) w.s w.s (w.hpow _))) h
  else 1

def DgG (w : FrobeniusWitness C PL Gla m b) : Set ℕ := {d' | ∃ j, 1 ≤ j ∧ d' = w.d * j ∧ w.g ^ j ∈ Gla m b}

variable (C PL Gla m b) in
def CurveFamilyPointData : FrobeniusPointData where
  I := FrobeniusWitness C PL Gla m b
  Pt := PtG
  Dg := DgG
  fr := frG

end CurveFamilyCalculus


section CalcGP

variable (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] {π : E →* HE.GK K}

def labelledPlace {C : CurveFamilyAnyGenus p l n K π} {PL : Set (ValuationSubring (HE.Cl K))} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}
    {m b r : ℕ} (x : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r) : Fin n ⊕ Fin r → HPlace (kF (K := K) p) (C.L x.1.s) :=
  Sum.elim (C.S x.1.s) fun j => ⟨(x.2.2 j).1, (x.2.2 j).2.2.1, (x.2.2 j).2.1⟩

open Classical in
def BaseFamilyCalculus [Fact l.Prime] (PP : ValuationSubring Qb) (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K))
    (sm : (m b : ℕ) → ℕ → (r : ℕ) → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → Prop)
    (r₁ m b : ℕ) (RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)) : Prop :=
  (CurveFamilyPointData C PL Gla m b).HasPeriodicPoints ∧ ACalc2 PP (CurveFamilyPointData C PL Gla m b) r₁ RR ∧
  (∀ r, ∀ e ∈ RR r, ∀ σ ∈ Gla m b, ∀ x x' : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r, x ∈ AXs _ r → x' ∈ AXs _ r →
    ∀ h : HE.act σ x.1.s = x'.1.s, x'.2.1 = x.2.1 →
    (∀ j, (x'.2.2 j).1 = (x.2.2 j).1.comap (C.tr σ x.1.s x'.1.s h).symm.toRingHom) → e x' = e x) ∧
  (∀ z : Qbˣ, (∃ N, 1 ≤ N ∧ z ^ N = 1) →
    (fun x : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) 0 => MonoidAlgebra.single (z ^ (x.2.1 / ab p l b)) (1 : ℤ)) ∈ RR 0) ∧
  (∀ r j, m ≤ j → b ≤ j → ∀ y ∈ AXs _ r, ∃ e ∈ RR r, ∀ x ∈ AXs _ r,
    uMap PP (e x) = if sm m b j r x y then 1 else 0) ∧
  ∀ e ∈ RR 0, ∃ (N : Type) (_ : Field N) (_ : Algebra ℚ_[l] N) (_ : FiniteDimensional ℚ_[l] N)
      (_ : TopologicalSpace N) (_ : IsModuleTopology ℚ_[l] N) (ι : Qb →+* AlgebraicClosure N)
      (d₁ d₂ : ℕ) (R₁ : Gla m b →* Matrix.GeneralLinearGroup (Fin d₁) N)
      (R₂ : Gla m b →* Matrix.GeneralLinearGroup (Fin d₂) N),
      (∀ i j, Continuous fun g => (R₁ g : Matrix (Fin d₁) (Fin d₁) N) i j) ∧
      (∀ i j, Continuous fun g => (R₂ g : Matrix (Fin d₂) (Fin d₂) N) i j) ∧
      (∀ g i j, IsIntegralOverPadicInt l ((R₁ g : Matrix (Fin d₁) (Fin d₁) N) i j)) ∧
      (∀ g i j, IsIntegralOverPadicInt l ((R₂ g : Matrix (Fin d₂) (Fin d₂) N) i j)) ∧
      (∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ →
        HE.below s ∉ S → ∀ g : Gla m b, HE.InertAt (g : HE.GK K) s → R₁ g = 1 ∧ R₂ g = 1) ∧
      ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) 0, ∀ g : Gla m b, (g : HE.GK K) = x.1.g ^ (x.2.1 / x.1.d) →
        ∃ A₁ A₂ : Multiset Qbˣ, e x = ofUnitsMultiset A₁ - ofUnitsMultiset A₂ ∧
          EigIs ι (R₁ g⁻¹ : Matrix (Fin d₁) (Fin d₁) N) (A₁.map (↑)) ∧
          EigIs ι (R₂ g⁻¹ : Matrix (Fin d₂) (Fin d₂) N) (A₂.map (↑))

def muDiv {C : CurveFamilyAnyGenus p l n K π} {PL : Set (ValuationSubring (HE.Cl K))} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}
    {m b r : ℕ} (x : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r) (μ : Fin n ⊕ Fin r → ℤ) : HDiv (kF (K := K) p) (C.L x.1.s) :=
  ∑ i, Finsupp.single (labelledPlace p l n x i) (μ i)

def DivVal {C : CurveFamilyAnyGenus p l n K π} {PL : Set (ValuationSubring (HE.Cl K))} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}
    {m b r : ℕ} (x : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r) (μ : Fin n ⊕ Fin r → ℤ) (x₀ x₁ : Fin n ⊕ Fin r)
    (f : C.L x.1.s) (c₀ c₁ : kF (K := K) p) : Prop :=
  f ≠ 0 ∧ IsDivOf (kF (K := K) p) (C.L x.1.s) f (muDiv p l n x μ) ∧ c₁ ≠ 0 ∧
    (labelledPlace p l n x x₀).1.valuation (f - algebraMap _ _ c₀) < 1 ∧
    (labelledPlace p l n x x₁).1.valuation (f - algebraMap _ _ c₁) < 1

def A7G (PP : ValuationSubring Qb) (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (m b : ℕ) (RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)) : Prop :=
  ∀ r (μ : Fin n ⊕ Fin r → ℤ) (x₀ x₁ : Fin n ⊕ Fin r), μ x₀ = 0 → μ x₁ = 0 →
    ∀ om : Qbˣ, IsPrimitiveRoot om (l ^ b) → ∃ e ∈ RR r, ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r,
      (∀ f c₀ c₁, DivVal p l n x μ x₀ x₁ f c₀ c₁ →
        ∀ i : ℕ, (c₀ / c₁) ^ ((p ^ x.2.1 - 1) / l ^ b) = ze b x.1.s ^ i →
          uMap PP (e x) = uMap PP (MonoidAlgebra.single (om ^ i) 1)) ∧
      ((¬ ∃ f : C.L x.1.s, f ≠ 0 ∧ IsDivOf (kF (K := K) p) (C.L x.1.s) f (muDiv p l n x μ)) → uMap PP (e x) = 0)

def A7Z (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (m b : ℕ) (RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)) : Prop :=
  C.g = 0 → ∀ r (μ : Fin n ⊕ Fin r → ℤ) (x₀ x₁ : Fin n ⊕ Fin r), μ x₀ = 0 → μ x₁ = 0 → ∑ i, μ i = 0 →
    ∀ om : Qbˣ, IsPrimitiveRoot om (l ^ b) → ∃ e ∈ RR r, ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r,
      ∀ f c₀ c₁, DivVal p l n x μ x₀ x₁ f c₀ c₁ →
        ∀ i : ℕ, (c₀ / c₁) ^ ((p ^ x.2.1 - 1) / l ^ b) = ze b x.1.s ^ i → e x = MonoidAlgebra.single (om ^ i) 1

def FamilyCalculus [Fact l.Prime] (PP : ValuationSubring Qb) (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (sm : (m b : ℕ) → ℕ → (r : ℕ) → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → Prop) (r₁ : ℕ) : Prop :=
  ∀ m b, 1 ≤ m → 1 ≤ b → ∃ RR, BaseFamilyCalculus p l n PP C PL Gla sm r₁ m b RR ∧ A7G p l n PP C PL Gla ze m b RR

def FamilyCalculusWithZeros [Fact l.Prime] (PP : ValuationSubring Qb) (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (sm : (m b : ℕ) → ℕ → (r : ℕ) → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → Prop) (r₁ : ℕ) : Prop :=
  ∀ m b, 1 ≤ m → 1 ≤ b → ∃ RR, BaseFamilyCalculus p l n PP C PL Gla sm r₁ m b RR ∧ A7Z p l n C PL Gla ze m b RR

end CalcGP

end HR
end G
end PadicSections
