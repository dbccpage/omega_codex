import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroDatum
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Main

noncomputable section

namespace PadicSections
namespace G
namespace HR

open ProjectiveLineFamily GenusZeroMaximalIdealLemmas

structure FrameHypotheses₂ (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (F : MarkedFamilyData p l n π)
    (hF : ∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)) : Prop where
  unbdd : (inOf F hF).PlacesUnbounded
  o2 : (inOf F hF).O2
  o3 : (inOf F hF).O3
  o4 : (inOf F hF).O4 l
  consts : (inOf F hF).Consts p
  km : (inOf F hF).IsFixingGaloisTower l (LevelFixedField p l n π F)
  count : ∀ h : (inOf F hF).mm.IsMaximal, (inOf F hF).OCount h

def FrameHypothesesHold : Prop := UnitRootPart → GreenBrauerCharacters.Green → ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ F : MarkedFamilyData p l n π, IsGenusZeroFamilyData p l n π c PL F →
    (∀ (_ : Fact l.Prime) (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 → Calc p l PP F.Fm) →
    ∀ hF : (∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)), FrameHypotheses₂ p l n π F hF

theorem datumOnMembers_of (h : FrameHypothesesHold) : DatumOnMembers := by
  intro hU hG p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL hy F hF hC hM
  have hI := h hU hG p l n ka K E π c S PL hy F hF hC hM
  obtain ⟨hmax, D, e, hPL, hOm, hEv, hlev, hev, hact⟩ :=
    (inOf F hM).exists_isMaximal_framedPlacesDatum p l (LevelFixedField p l n π F) hI.unbdd hI.o2 hI.o3 hI.o4 hI.consts hI.km hI.count
  refine ⟨D, ?_, hmax, e, hPL, hOm, hEv, hlev, hev, hact⟩
  rw [hPL]
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    have h1 := v.2.1
    rw [hF.1.2.1] at h1
    exact h1
  · intro hu
    exact ⟨⟨u, hF.2.2.2.1 u hu⟩, rfl⟩

def HoldsOnMemberFrame (P : ∀ (p l n : ℕ) (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (F : MarkedFamilyData p l n π),
    (∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)) → Prop) : Prop :=
  UnitRootPart → GreenBrauerCharacters.Green → ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ F : MarkedFamilyData p l n π, IsGenusZeroFamilyData p l n π c PL F →
    (∀ (_ : Fact l.Prime) (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 → Calc p l PP F.Fm) →
    ∀ hF : (∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)), P p l n K E π F hF

def MembersUnbounded : Prop := HoldsOnMemberFrame fun _ _ _ _ _ _ _ _ _ _ F hF => (inOf F hF).PlacesUnbounded

def InO2 : Prop := HoldsOnMemberFrame fun _ _ _ _ _ _ _ _ _ _ F hF => (inOf F hF).O2

def InO3 : Prop := HoldsOnMemberFrame fun _ _ _ _ _ _ _ _ _ _ F hF => (inOf F hF).O3

def InO4 : Prop := HoldsOnMemberFrame fun _ l _ _ _ _ _ _ _ _ F hF => (inOf F hF).O4 l

def InConsts : Prop := HoldsOnMemberFrame fun p _ _ _ _ _ _ _ _ _ F hF => (inOf F hF).Consts p

def SeparableFixedFieldHypothesis : Prop := HoldsOnMemberFrame fun p l n _ _ _ _ _ _ π F hF => (inOf F hF).IsFixingGaloisTower l (LevelFixedField p l n π F)

def InCount : Prop :=
  HoldsOnMemberFrame fun _ _ _ _ _ _ _ _ _ _ F hF => ∀ h : (inOf F hF).mm.IsMaximal, (inOf F hF).OCount h

theorem frameHypothesesHold_of_parts (h1 : MembersUnbounded) (h2 : InO2) (h3 : InO3) (h4 : InO4) (h5 : InConsts) (h6 : SeparableFixedFieldHypothesis)
    (h7 : InCount) : FrameHypothesesHold := by
  intro hU hG p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL hy F hF hC hM
  exact ⟨h1 hU hG p l n ka K E π c S PL hy F hF hC hM, h2 hU hG p l n ka K E π c S PL hy F hF hC hM,
    h3 hU hG p l n ka K E π c S PL hy F hF hC hM, h4 hU hG p l n ka K E π c S PL hy F hF hC hM,
    h5 hU hG p l n ka K E π c S PL hy F hF hC hM, h6 hU hG p l n ka K E π c S PL hy F hF hC hM,
    h7 hU hG p l n ka K E π c S PL hy F hF hC hM⟩

end HR
end G
end PadicSections

end
