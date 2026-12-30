import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerUniqueness
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section CcLeaves

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}

variable (T : VcTowG p l n K E0 π c0 S PL C (Gla 1 1)) (m b : ℕ) [Fact l.Prime]
  (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb)

def CcHyp (ka : Type) [Field ka] [Algebra ka K] (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) :
    Prop :=
  1 ≤ n ∧ p.Prime ∧ l ≠ p ∧ PP.valuation (p : Qb) < 1 ∧ Finite ka ∧ CharP ka p ∧ B.IsFunField ka K ∧
    S.Finite ∧ CompactSpace E0 ∧ T2Space E0 ∧ TotallyDisconnectedSpace E0 ∧ Continuous π ∧
    Function.Surjective π ∧ (∀ (g : HE.GK K) s, s ∈ PL → HE.act g s ∈ PL) ∧ IsCurveFamily p l n π c0 PL C Gla ze ∧ VcTowOutG T ∧ VcTowUniq T ∧ WeilSchmidtFrobenius ∧
    CurveTraceFormula.Stmt

def pointElementUniqueModKernel : Prop :=
  ∀ r, ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r, (∃ h, isPointElementOverPower T x h ∧ h ∈ ccHs T Gla m b r) ∧
    ∀ h h', isPointElementOverPower T x h → isPointElementOverPower T x h' → ∃ k : T.E r, vcDownG T r k = 1 ∧ h' = k * h * k⁻¹

def ccSubL : Prop := ∀ r, ∃ R : Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂), (R : Set _) = pointFunctionsOfGroupFunctions T Gla m b io PP r

def pointFunctionsClosedUnderOperators : Prop :=
  ∀ r, ∀ e ∈ pointFunctionsOfGroupFunctions T Gla m b io PP r, (∀ i, (fun x => groupRingLambdaCoeff i (e x)) ∈ pointFunctionsOfGroupFunctions T Gla m b io PP r) ∧
    (∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r, ∀ y ∈ (e x).coeff.support, (y : Qb) ∈ PP) ∧
    (∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r, ∀ j, 1 ≤ j → e ⟨x.1, x.2.1 * j, x.2.2⟩ = groupRingPowerMap j (e x)) ∧
    ∃ N, 1 ≤ N ∧ ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r,
      groupRingSumHom (e x) ∈ IntermediateField.adjoin ℚ {z : Qb | z ^ N = 1}

def pointFunctionsDegreeDivisorCondition : Prop :=
  ∀ r, ∀ e ∈ pointFunctionsOfGroupFunctions T Gla m b io PP r, ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r, ∀ d₀,
    d₀ ∈ (CurveFamilyPointData C PL Gla m b).Dg x.1 → d₀ ∣ x.2.1 →
    e ⟨x.1, x.2.1, fun j => (CurveFamilyPointData C PL Gla m b).fr x.1 d₀ (x.2.2 j)⟩ = e x

def closedUnderPullbackInit : Prop :=
  ∀ r, ∀ e ∈ pointFunctionsOfGroupFunctions T Gla m b io PP r,
    (fun x : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) (r + 1) => e ⟨x.1, x.2.1, Fin.init x.2.2⟩) ∈ pointFunctionsOfGroupFunctions T Gla m b io PP (r + 1)

def closedUnderLastCoordinateSum : Prop :=
  ∀ r, ∀ e ∈ pointFunctionsOfGroupFunctions T Gla m b io PP (r + 1), ∃ e' ∈ pointFunctionsOfGroupFunctions T Gla m b io PP r,
    ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r, groupRingSumHom (e' x) =
      ∑ᶠ y ∈ NewFrobeniusFixedPoints (CurveFamilyPointData C PL Gla m b) x x.2.1, groupRingSumHom (e ⟨x.1, x.2.1, Fin.snoc x.2.2 y⟩)

def pointFunctionsSumCondition : Prop :=
  ∀ r, ∃ B' : ℕ, ∃ w ∈ pointFunctionsOfGroupFunctions T Gla m b io PP (r + 1), ∃ w' ∈ pointFunctionsOfGroupFunctions T Gla m b io PP r,
    (∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r, groupRingSumHom (w' x) =
      ∑ᶠ y ∈ NewFrobeniusFixedPoints (CurveFamilyPointData C PL Gla m b) x x.2.1, groupRingSumHom (w ⟨x.1, x.2.1, Fin.snoc x.2.2 y⟩)) ∧
    (∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) (r + 1), EffLe (uMap PP (w x)) B') ∧
    ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r, ∃ e, uMap PP (w' x) = -e ∧ EffLe e B'

def pointFunctionsGaloisCondition : Prop :=
  ∀ r, ∀ e ∈ pointFunctionsOfGroupFunctions T Gla m b io PP r, ∀ σ ∈ Gla m b, ∀ x x' : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r,
    x ∈ AXs _ r → x' ∈ AXs _ r → ∀ h : HE.act σ x.1.s = x'.1.s, x'.2.1 = x.2.1 →
    (∀ j, (x'.2.2 j).1 = (x.2.2 j).1.comap (C.tr σ x.1.s x'.1.s h).symm.toRingHom) → e x' = e x

def rootOfUnityMonomialMem : Prop :=
  ∀ z : Qbˣ, (∃ N, 1 ≤ N ∧ z ^ N = 1) →
    (fun x : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) 0 => MonoidAlgebra.single (z ^ (x.2.1 / ab p l b)) (1 : ℤ))
      ∈ pointFunctionsOfGroupFunctions T Gla m b io PP 0

open Classical in
def pointFunctionsRelationExistence (sm : (m b : ℕ) → ℕ → (r : ℕ) → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → Prop) :
    Prop :=
  ∀ r j, m ≤ j → b ≤ j → ∀ y ∈ AXs (CurveFamilyPointData C PL Gla m b) r, ∃ e ∈ pointFunctionsOfGroupFunctions T Gla m b io PP r,
    ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r, uMap PP (e x) = if sm m b j r x y then 1 else 0

def pointFunctionsLadicCoefficientField : Prop :=
  ∀ e ∈ pointFunctionsOfGroupFunctions T Gla m b io PP 0, ∃ (N : Type) (_ : Field N) (_ : Algebra ℚ_[l] N)
      (_ : FiniteDimensional ℚ_[l] N) (_ : TopologicalSpace N) (_ : IsModuleTopology ℚ_[l] N)
      (ι : Qb →+* AlgebraicClosure N)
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

def rootOfUnityConditionAllGenera (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) : Prop :=
  ∀ r (μ : Fin n ⊕ Fin r → ℤ) (x₀ x₁ : Fin n ⊕ Fin r), μ x₀ = 0 → μ x₁ = 0 →
    ∀ om : Qbˣ, IsPrimitiveRoot om (l ^ b) → ∃ e ∈ pointFunctionsOfGroupFunctions T Gla m b io PP r,
      ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r,
      (∀ f c₀ c₁, DivVal p l n x μ x₀ x₁ f c₀ c₁ →
        ∀ i : ℕ, (c₀ / c₁) ^ ((p ^ x.2.1 - 1) / l ^ b) = ze b x.1.s ^ i →
          uMap PP (e x) = uMap PP (MonoidAlgebra.single (om ^ i) 1)) ∧
      ((¬ ∃ f : C.L x.1.s, f ≠ 0 ∧ IsDivOf (kF (K := K) p) (C.L x.1.s) f (muDiv p l n x μ)) →
        uMap PP (e x) = 0)

def rootOfUnityConditionGenusZero (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) : Prop :=
  C.g = 0 → ∀ r (μ : Fin n ⊕ Fin r → ℤ) (x₀ x₁ : Fin n ⊕ Fin r), μ x₀ = 0 → μ x₁ = 0 → ∑ i, μ i = 0 →
    ∀ om : Qbˣ, IsPrimitiveRoot om (l ^ b) → ∃ e ∈ pointFunctionsOfGroupFunctions T Gla m b io PP r,
      ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r, ∀ f c₀ c₁, DivVal p l n x μ x₀ x₁ f c₀ c₁ →
        ∀ i : ℕ, (c₀ / c₁) ^ ((p ^ x.2.1 - 1) / l ^ b) = ze b x.1.s ^ i →
          e x = MonoidAlgebra.single (om ^ i) 1

structure CcB (sm : (m b : ℕ) → ℕ → (r : ℕ) → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → Prop) :
    Prop where
  hyp2 : (CurveFamilyPointData C PL Gla m b).HasPeriodicPoints
  sub : ccSubL T m b io PP
  a1 : pointFunctionsClosedUnderOperators T m b io PP
  a1p : pointFunctionsDegreeDivisorCondition T m b io PP
  a3 : closedUnderPullbackInit T m b io PP
  a4 : closedUnderLastCoordinateSum T m b io PP
  a8 : pointFunctionsSumCondition T m b io PP
  a1G : pointFunctionsGaloisCondition T m b io PP
  a2a : rootOfUnityMonomialMem T m b io PP
  a5 : pointFunctionsRelationExistence T m b io PP sm
  a6 : pointFunctionsLadicCoefficientField T m b io PP

end CcLeaves

section CcGlue

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}
  [Fact l.Prime]

theorem ccB_calc (T : VcTowG p l n K E0 π c0 S PL C (Gla 1 1)) (m b : ℕ) (io : Qb →+* PadicAlgCl l)
    (PP : ValuationSubring Qb)
    (sm : (m b : ℕ) → ℕ → (r : ℕ) → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → Prop)
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (h : CcB T m b io PP sm) :
    ∃ RR, BaseFamilyCalculus p l n PP C PL Gla sm 0 m b RR ∧
      (rootOfUnityConditionAllGenera T m b io PP ze → A7G p l n PP C PL Gla ze m b RR) ∧
      (rootOfUnityConditionGenusZero T m b io PP ze → A7Z p l n C PL Gla ze m b RR) := by
  choose R hR using h.sub
  have key : ∀ r e, e ∈ R r ↔ e ∈ pointFunctionsOfGroupFunctions T Gla m b io PP r := fun r e => by
    rw [← SetLike.mem_coe, hR r]
  refine ⟨R, ⟨h.hyp2, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [key, pointFunctionsClosedUnderOperators] using h.a1
  · simpa only [key, pointFunctionsDegreeDivisorCondition] using h.a1p
  · simpa only [key, closedUnderPullbackInit] using h.a3
  · simpa only [key, closedUnderLastCoordinateSum] using h.a4
  · intro r _
    have h8 := h.a8
    unfold pointFunctionsSumCondition at h8
    simpa only [key] using h8 r
  · simpa only [key, pointFunctionsGaloisCondition] using h.a1G
  · simpa only [key, rootOfUnityMonomialMem] using h.a2a
  · simpa only [key, pointFunctionsRelationExistence] using h.a5
  · simpa only [key, pointFunctionsLadicCoefficientField] using h.a6
  · intro h7
    simpa only [key, A7G, rootOfUnityConditionAllGenera] using h7
  · intro h7
    simpa only [key, A7Z, rootOfUnityConditionGenusZero] using h7

theorem cc_calcG (T : VcTowG p l n K E0 π c0 S PL C (Gla 1 1)) (io : Qb →+* PadicAlgCl l)
    (PP : ValuationSubring Qb)
    (sm : (m b : ℕ) → ℕ → (r : ℕ) → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → Prop)
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (hB : ∀ m b, 1 ≤ m → 1 ≤ b → CcB T m b io PP sm)
    (h7 : ∀ m b, 1 ≤ m → 1 ≤ b → rootOfUnityConditionAllGenera T m b io PP ze) :
    FamilyCalculus p l n PP C PL Gla ze sm 0 := by
  intro m b hm hb
  obtain ⟨RR, h1, h2, -⟩ := ccB_calc T m b io PP sm ze (hB m b hm hb)
  exact ⟨RR, h1, h2 (h7 m b hm hb)⟩

theorem cc_calcZ (T : VcTowG p l n K E0 π c0 S PL C (Gla 1 1)) (io : Qb →+* PadicAlgCl l)
    (PP : ValuationSubring Qb)
    (sm : (m b : ℕ) → ℕ → (r : ℕ) → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → Prop)
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (hB : ∀ m b, 1 ≤ m → 1 ≤ b → CcB T m b io PP sm)
    (h7 : ∀ m b, 1 ≤ m → 1 ≤ b → rootOfUnityConditionGenusZero T m b io PP ze) :
    FamilyCalculusWithZeros p l n PP C PL Gla ze sm 0 := by
  intro m b hm hb
  obtain ⟨RR, h1, -, h3⟩ := ccB_calc T m b io PP sm ze (hB m b hm hb)
  exact ⟨RR, h1, h3 (h7 m b hm hb)⟩

end CcGlue

section CcSmS

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K}

noncomputable def ccFam (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ) : FrattiniFrame.Fam where
  I := {s // s ∈ PL}
  k := kF (K := K) p
  L := fun s => C.L s.1
  A := fun s => C.A s.1
  p := p
  g := C.g
  l := l
  n := n
  m := m
  b := b
  Q := π.ker ⧸ FrattiniFrame.frattiniSeries₂ π.ker l m
  S := fun s => C.S s.1
  nu := fun s => (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ π.ker l m)).comp (C.al s.1).toMulEquiv.toMonoidHom
  ze := fun s => ze b s.1

noncomputable def objectOfInjectivePoint {C : CurveFamilyAnyGenus p l n K π} {PL : Set (ValuationSubring (HE.Cl K))} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) {m b r : ℕ} (x : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r)
    (hx : Function.Injective x.2.2) : FrattiniFrame.MarkedFamilyMember (ccFam C PL ze m b) where
  i := ⟨x.1.s, x.1.hs⟩
  s := r
  P := fun j => ⟨(x.2.2 j).1, (x.2.2 j).2.2.1, (x.2.2 j).2.1⟩
  inj := by
    intro a c h
    simp only at h
    exact hx (Subtype.ext (Subtype.mk.inj h))
  off := fun a c h => (x.2.2 a).2.2.2 c (congrArg Subtype.val h)

def sameLevelData (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K))) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) :
    (m b : ℕ) → ℕ → (r : ℕ) → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → Prop :=
  fun _ _ j _ x y => ∃ (hx : Function.Injective x.2.2) (hy : Function.Injective y.2.2),
    LabelledGroupData.Same (FrattiniFrame.objectDatum _ j (objectOfInjectivePoint ze x hx)) (FrattiniFrame.objectDatum _ j (objectOfInjectivePoint ze y hy))

end CcSmS

end HR
end G
end PadicSections
