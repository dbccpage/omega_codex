import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusByGenus
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableFunctions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section FamTypes

open FrattiniFrame LabelledGroupData


variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

def TypeFamilyOnPlaces (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ) : Fam where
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
  Q := π.ker ⧸ frattiniSeries₂ π.ker l m
  S := fun s => C.S s.1
  nu := fun s => (QuotientGroup.mk' (frattiniSeries₂ π.ker l m)).comp (C.al s.1).toMulEquiv.toMonoidHom
  ze := fun s => ze b s.1

variable {C : CurveFamilyAnyGenus p l n K π} {PL : Set (ValuationSubring (HE.Cl K))}
  {Gla : ℕ → ℕ → Subgroup (HE.GK K)} {ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p}

def distinctPlacesPointToTypeObject {m b r : ℕ} (x : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r) (h : Function.Injective x.2.2) (m' b' : ℕ) :
    MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m' b') where
  i := ⟨x.1.s, x.1.hs⟩
  s := r
  P := fun j => ⟨(x.2.2 j).1, (x.2.2 j).2.2.1, (x.2.2 j).2.1⟩
  inj := fun _a _a' haa => h (Subtype.ext (congrArg (fun V : HPlace (kF (K := K) p) (C.L x.1.s) => V.1) haa))
  off := fun a c hac => (x.2.2 a).2.2.2 c (congrArg Subtype.val hac)

variable (C PL Gla ze) in
def smG (m b j r : ℕ) (x y : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r) : Prop :=
  ∃ (hx : Function.Injective x.2.2) (hy : Function.Injective y.2.2),
    Same (objectDatum _ j (distinctPlacesPointToTypeObject (ze := ze) x hx m b)) (objectDatum _ j (distinctPlacesPointToTypeObject (ze := ze) y hy m b))

def placeAsSizeZeroObject (m b : ℕ) (s : {s // s ∈ PL}) : MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m b) :=
  ⟨s, 0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩

variable (C PL ze) in
def DefinableValuesOnPlaces (m : ℕ) : Subring ({s // s ∈ PL} → HE.Cl K) :=
  (definableFunctionRing (TypeFamilyOnPlaces C PL ze m 1) 0).map
    (RingHom.pi fun s => (kF (K := K) p).subtype.comp
      (Pi.evalRingHom (fun _ => (TypeFamilyOnPlaces C PL ze m 1).k) (placeAsSizeZeroObject m 1 s)))


end FamTypes

def CurveModelExistenceOnGenera (P : ℕ → Prop) : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ → 1 ≤ n → P g →
    ∃ D : HE.Datum K, D.PL = PL ∧ HE.OmAx l D ∧ HE.EvAx p D ∧ IsLinkedDatumAllGenera p l n g π c PL D ∧
      (AllElementsConstant p D ∨ (HE.FirstRootCondition p l D ∧ HE.Rii p l D))

theorem lawGOn_of_curveModelExistence (P : ℕ → Prop) (hN : LocalFieldExtensionStatement) (hH : UnramifiedRankTwoRepExists) (h0 : FiniteFieldElementStatement) (hF : CurveModelExistenceOnGenera P)
    (hA : AlgebraicCaseAllGenera) (h3 : AlgebraicOfDegreeCondition) (h4 : F4G) : LawGOn P := by
  intro p l n g hp hl hpl hn hg ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hs c S₀ hS hI PL hPL hD hFr
  have hy : AllGeneraHypotheses p l n g π c PL ka S₀ := ⟨hp, hl, hpl, hK, hπ, hs, hS, hI, hPL, hD, hFr⟩
  obtain ⟨D, hDP, hO, hE, hL, hX⟩ := hF p l n g ka K E π c S₀ PL hy hn hg
  have hPl : HE.HasStableValuationRing D := by
    rcases hX with hAlg | ⟨hRi, hRii⟩
    · exact hA p l n g ka K E π c S₀ PL hy D hDP hO hE hL hAlg
    · have hR : HE.DensityEvaluationRootConditions p l D := ⟨(den_iff_isDensePlaceSet p D).2 (hDP ▸ hD), hO, hE, hRi, hRii⟩
      have hK0 := exists_kummerCharacters_of_hypotheses hR (kummerCharacterHypotheses_of_isFunField p l hp hl hpl ka K hK D hR)
      rcases compatibleDegreeReconstruction_of_degreeUpgrades PadicSections.e0 degreeUpgradesToCompatible_holds FunctionFieldChebotarev.weak_chebotarev_holds hN hH h0 p l hp hl hpl ka K hK D hR with h | h
      · exact h
      · exact hA p l n g ka K E π c S₀ PL hy D hDP hO hE hL (h3 p l n g ka K E π c S₀ PL hy D hDP hR hL hK0 h)
  exact h4 p l n g ka K E π c S₀ PL hy D hDP hO hE hL hPl

def IsShiftedDatumPositiveGenus {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* HE.GK K} (PL : Set (ValuationSubring (HE.Cl K))) (m₂ : ℕ) (C : CurveFamilyAnyGenus p l n K π)
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (D : HE.Datum K) : Prop :=
  ∃ I : GenusZeroMaximalIdealLemmas.In (K := K), (Set.range I.pl = PL ∧ ∀ m (ta : I.U → HE.Cl K), ta ∈ I.DF m ↔
      ∃ ta' ∈ DefinableValuesOnPlaces C PL ze (m + m₂), ∀ u (hu : I.pl u ∈ PL), ta u = ta' ⟨I.pl u, hu⟩) ∧
    ∃ h : I.mm.IsMaximal, letI := I.residueFieldStructure h; ∃ e : D.Om ≃+* I.UnionResidueField, D.PL = Set.range I.pl ∧
    (∃ f : ℕ → ℕ, Monotone f ∧ (∀ m, (D.Km m).fixingSubgroup = Gla (f m + m₂) 1) ∧
      ∀ m, ∀ x ∈ D.Omm m, ∃ ta ∈ I.DF (f m), ∃ hta : ta ∈ I.UnionSubring, Ideal.Quotient.mk I.mm ⟨ta, hta⟩ = e x) ∧
    (∀ i (x : D.Om), x ∈ D.R i → ∀ ta : I.UnionSubring, Ideal.Quotient.mk I.mm ta = e x →
      I.AAu (fun u => D.ev i (I.pl u) x = (ta : I.U → HE.Cl K) u)) ∧
    ∀ (g : HE.GK K) (x : D.Om) (ta : I.UnionSubring), Ideal.Quotient.mk I.mm ta = e x →
      ∃ ta' : I.UnionSubring, (ta' : I.U → HE.Cl K) = I.tr g ta ∧ Ideal.Quotient.mk I.mm ta' = e (g • x)

def CurveFamilyAllGenera : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ → 1 ≤ n →
    ∃ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), C.g = g ∧ IsCurveFamily p l n π c PL C Gla ze

def CalcG1 : Prop := WeilSchmidtFrobenius → ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ → 1 ≤ n →
    ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), C.g = g → IsCurveFamily p l n π c PL C Gla ze →
    ∀ (_ : Fact l.Prime) (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 →
      FamilyCalculus p l n PP C PL Gla ze (smG C PL Gla ze) 0

def ShiftedDatumExistsPositiveGenus : Prop := UnitRootPart → GreenBrauerCharacters.Green → ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ → 1 ≤ n → 1 ≤ g →
    ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), C.g = g → IsCurveFamily p l n π c PL C Gla ze →
    (∀ (_ : Fact l.Prime) (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 →
      FamilyCalculus p l n PP C PL Gla ze (smG C PL Gla ze) 0) →
    ∃ m₀, ∀ m₂, m₀ ≤ m₂ → ∃ D : HE.Datum K, HE.OmAx l D ∧ HE.EvAx p D ∧ IsLinkedDatumAllGenera p l n g π c PL D ∧
      IsShiftedDatumPositiveGenus PL m₂ C Gla ze D

def PositiveGenusTrichotomy : Prop := UnitRootPart → GreenBrauerCharacters.Green → ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ → 1 ≤ n → 1 ≤ g →
    ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), C.g = g → IsCurveFamily p l n π c PL C Gla ze →
    (∀ (_ : Fact l.Prime) (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 →
      FamilyCalculus p l n PP C PL Gla ze (smG C PL Gla ze) 0) →
    ∃ m₁, ∀ m₂, m₁ ≤ m₂ → ∀ D : HE.Datum K, HE.OmAx l D → HE.EvAx p D → IsShiftedDatumPositiveGenus PL m₂ C Gla ze D →
      AllElementsConstant p D ∨ (HE.FirstRootCondition p l D ∧ HE.Rii p l D)

theorem curveModelExistence_positive_genus_of_parts (hW : WeilSchmidtFrobenius) (hU : UnitRootPart) (hG : GreenBrauerCharacters.Green) (hF : CurveFamilyAllGenera) (hC : CalcG1) (hO : ShiftedDatumExistsPositiveGenus) (hR : PositiveGenusTrichotomy) :
    CurveModelExistenceOnGenera (1 ≤ ·) := by
  intro p l n g ka K _ _ _ _ _ E _ _ _ _ _ _ π c S₀ PL hy hn hg
  obtain ⟨C, Gla, ze, hCg, hok⟩ := hF p l n g ka K E π c S₀ PL hy hn
  have hc := hC hW p l n g ka K E π c S₀ PL hy hn C Gla ze hCg hok
  obtain ⟨m₀, hm₀⟩ := hO hU hG p l n g ka K E π c S₀ PL hy hn hg C Gla ze hCg hok hc
  obtain ⟨m₁, hm₁⟩ := hR hU hG p l n g ka K E π c S₀ PL hy hn hg C Gla ze hCg hok hc
  obtain ⟨D, hO', hE, hL, hT⟩ := hm₀ (max m₀ m₁) (le_max_left _ _)
  have hDP : D.PL = PL := by
    obtain ⟨I, ⟨hR, -⟩, -, e, hP, -⟩ := hT
    rw [hP, hR]
  exact ⟨D, hDP, hO', hE, hL, hm₁ (max m₀ m₁) (le_max_right _ _) D hO' hE hT⟩

theorem lawG1_of (hW : WeilSchmidtFrobenius) (hU : UnitRootPart) (hG : GreenBrauerCharacters.Green) (hN : LocalFieldExtensionStatement) (hH : UnramifiedRankTwoRepExists) (h0 : FiniteFieldElementStatement) (hF : CurveFamilyAllGenera)
    (hC : CalcG1) (hO : ShiftedDatumExistsPositiveGenus) (hR : PositiveGenusTrichotomy) (hA : AlgebraicCaseAllGenera) (h3 : AlgebraicOfDegreeCondition) (h4 : F4G) : LawGOn (1 ≤ ·) :=
  lawGOn_of_curveModelExistence _ hN hH h0 (curveModelExistence_positive_genus_of_parts hW hU hG hF hC hO hR) hA h3 h4

end HR
end G
end PadicSections
