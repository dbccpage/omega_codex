import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroFrame
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.RootsOfUnityMarking
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements

noncomputable section

namespace PadicSections
namespace G
namespace HR

open ProjectiveLineFamily GenusZeroMaximalIdealLemmas

section GenusZeroDatum

variable (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))

def FamSame (F : MarkedFamilyData p l n π) : Prop :=
  ∀ m b j r (x y : PlaceDegreeTuple K r) (hx : IsObjectPoint F x) (hy : IsObjectPoint F y), x ∈ Dat F.Fm p r m b → y ∈ Dat F.Fm p r m b →
    (F.Fm.same m b j r x y ↔
      LabelledGroupData.Same (FrattiniFrame.objectDatum (GenusZeroFamily F m b) j (ob F m b x hx)) (FrattiniFrame.objectDatum (GenusZeroFamily F m b) j (ob F m b y hy)))

def IsGenusZeroFamilyData (F : MarkedFamilyData p l n π) : Prop :=
  IsValidFamilyData p l n π c PL F ∧ RootMarkingCompatible p l n π c PL F ∧ FamSame p l n π F ∧ (∀ u ∈ PL, Mem F u) ∧
    ∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)

def LevelFixedField (F : MarkedFamilyData p l n π) (m : ℕ) : IntermediateField K (HE.Cl K) :=
  IntermediateField.fixedField (F.Fm.Gla (m + 2) 1) ⊓ separableClosure K (HE.Cl K)

def IsDatumOfFamily (F : MarkedFamilyData p l n π) (hF : ∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)) (D : HE.Datum K) : Prop :=
  ∃ h : (inOf F hF).mm.IsMaximal,
  letI := (inOf F hF).residueFieldStructure h
  ∃ e : D.Om ≃+* (inOf F hF).UnionResidueField, D.PL = Set.range (inOf F hF).pl ∧ HE.OmAx l D ∧ HE.EvAx p D ∧
    (∃ f : ℕ → ℕ, Monotone f ∧ (∀ m, D.Km m = LevelFixedField p l n π F (f m)) ∧
      ∀ m, ∀ x ∈ D.Omm m, ∃ ta ∈ (inOf F hF).DF (f m), ∃ hta : ta ∈ (inOf F hF).UnionSubring,
        Ideal.Quotient.mk (inOf F hF).mm ⟨ta, hta⟩ = e x) ∧
    (∀ i (x : D.Om), x ∈ D.R i → ∀ ta : (inOf F hF).UnionSubring, Ideal.Quotient.mk (inOf F hF).mm ta = e x →
      (inOf F hF).AAu (fun u => D.ev i ((inOf F hF).pl u) x = (ta : (inOf F hF).U → HE.Cl K) u)) ∧
    ∀ (g : HE.GK K) (x : D.Om) (ta : (inOf F hF).UnionSubring), Ideal.Quotient.mk (inOf F hF).mm ta = e x →
      ∃ ta' : (inOf F hF).UnionSubring, (ta' : (inOf F hF).U → HE.Cl K) = (inOf F hF).tr g ta ∧
        Ideal.Quotient.mk (inOf F hF).mm ta' = e (g • x)

end GenusZeroDatum

def GenusZeroFamilyExists : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∃ F : MarkedFamilyData p l n π, IsGenusZeroFamilyData p l n π c PL F

def CalcR2 : Prop := WeilSchmidtFrobenius → ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ F : MarkedFamilyData p l n π, IsGenusZeroFamilyData p l n π c PL F → (∀ (_ : Fact l.Prime) (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 → Calc p l PP F.Fm)

def DatumOnMembers : Prop := UnitRootPart → GreenBrauerCharacters.Green → ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ F : MarkedFamilyData p l n π, IsGenusZeroFamilyData p l n π c PL F → (∀ (_ : Fact l.Prime) (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 → Calc p l PP F.Fm) →
    ∀ hF : (∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)), ∃ D : HE.Datum K, D.PL = PL ∧ IsDatumOfFamily p l n π F hF D

def GenusZeroLinkedDatum : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ F : MarkedFamilyData p l n π, IsGenusZeroFamilyData p l n π c PL F → (∀ (_ : Fact l.Prime) (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 → Calc p l PP F.Fm) →
    ∀ (hF : ∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)) (D : HE.Datum K), D.PL = PL → IsDatumOfFamily p l n π F hF D →
      Link p l n π c PL D

def ROutR2 : Prop := UnitRootPart → GreenBrauerCharacters.Green → ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ F : MarkedFamilyData p l n π, IsGenusZeroFamilyData p l n π c PL F → (∀ (_ : Fact l.Prime) (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 → Calc p l PP F.Fm) →
    ∀ (hF : ∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)) (D : HE.Datum K), D.PL = PL → IsDatumOfFamily p l n π F hF D →
      HE.FirstRootCondition p l D ∧ HE.Rii p l D

theorem existsLinkedDatumGenusZero_of_parts (hW : WeilSchmidtFrobenius) (hU : UnitRootPart) (hG : GreenBrauerCharacters.Green) (hFam : GenusZeroFamilyExists) (hC : CalcR2) (hO : DatumOnMembers)
    (hL : GenusZeroLinkedDatum) (hR : ROutR2) : ExistsLinkedDatumGenusZero := by
  intro p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL hy
  obtain ⟨F, hF⟩ := hFam p l n ka K E π c S PL hy
  have hCa := hC hW p l n ka K E π c S PL hy F hF
  obtain ⟨D, hDP, hLD⟩ := hO hU hG p l n ka K E π c S PL hy F hF hCa hF.2.2.2.2
  have hLk := hL p l n ka K E π c S PL hy F hF hCa hF.2.2.2.2 D hDP hLD
  obtain ⟨hRi, hRii⟩ := hR hU hG p l n ka K E π c S PL hy F hF hCa hF.2.2.2.2 D hDP hLD
  obtain ⟨_, _, _, hOm, hEv, _⟩ := hLD
  exact ⟨D, hDP, ⟨(den_iff_isDensePlaceSet p D).2 (hDP ▸ hy.2.2.2.2.2.2.2.2.2.2.1), hOm, hEv, hRi, hRii⟩, hLk⟩

end HR
end G
end PadicSections
