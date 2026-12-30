import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.GroupStatement

namespace PadicSections.G.GoodGraphLimit

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy

variable {E G : Type} [Group E] [TopologicalSpace E] [Group G] [TopologicalSpace G]

def Hyps [IsTopologicalGroup G] (F : Subgroup E) [F.Normal] (d : G →* E ⧸ F) (c : G → E)
    (F0 : Subgroup E) (DD : Set E) : Prop :=
  IsClosed (F : Set E) ∧ commutator E ≤ F ∧ Continuous d ∧ Sys F d c F0 ∧
    (∀ f ∈ F, ∀ e ∈ DD, f * e ∈ DD) ∧ Den c DD ∧ Gen F d ∧ Reg F DD

def IsClosedLiftRelation (F U : Subgroup E) [F.Normal] (d : G →* E ⧸ F) (c : G → E)
    (Gr : Subgroup (E × G)) : Prop :=
  IsClosed (Gr : Set (E × G)) ∧ (∀ g : G, ∃ e : E, (e, g) ∈ Gr) ∧
    (∀ (e : E) (g : G), (e, g) ∈ Gr → QuotientGroup.mk' F e = d g) ∧
    (∀ e : E, (e, (1 : G)) ∈ Gr ↔ e ∈ U) ∧
    (∀ h : G, d h = 1 → c h ∈ U → ((1 : E), h) ∈ Gr)

def Good (F U : Subgroup E) [F.Normal] (d : G →* E ⧸ F) (c : G → E)
    (Gr : Subgroup (E × G)) : Prop :=
  IsClosedLiftRelation F U d c Gr ∧ ∀ (e : E) (g : G), (e, g) ∈ Gr → ∃ u ∈ U, IsConjBySubgroup F (c g) (u * e)

end PadicSections.G.GoodGraphLimit

namespace PadicSections

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy PadicSections.G.GoodGraphLimit

def G.GoodGraphAtLevel : Prop :=
  ∀ (E G : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (F : Subgroup E) [F.Normal]
    (d : G →* E ⧸ F) (c : G → E) (F0 : Subgroup E) (DD : Set E), Hyps F d c F0 DD →
    ∀ Ut : Subgroup E, IsOpen (Ut : Set E) → Ut.Normal →
      ∃ U : Subgroup E, Lvl F U ∧ U ≤ Ut ∧ ∃ Gr : Subgroup (E × G), Good F U d c Gr

def G.HomOfCofinalGoodGraphs : Prop :=
  ∀ (E G : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (F : Subgroup E) [F.Normal]
    (d : G →* E ⧸ F) (c : G → E) (F0 : Subgroup E) (DD : Set E), Hyps F d c F0 DD →
    (∀ Ut : Subgroup E, IsOpen (Ut : Set E) → Ut.Normal →
      ∃ U : Subgroup E, Lvl F U ∧ U ≤ Ut ∧ ∃ Gr : Subgroup (E × G), Good F U d c Gr) →
    ∃ om : G →* E, Continuous om ∧ (∀ g, IsConjBySubgroup F (c g) (om g)) ∧ F0 ≤ d.ker.map om

def G.HomUniqueUpToConjugacy : Prop :=
  ∀ (E G : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (F : Subgroup E) [F.Normal]
    (d : G →* E ⧸ F) (c : G → E) (F0 : Subgroup E) (DD : Set E), Hyps F d c F0 DD →
    ∀ om om' : G →* E, Continuous om → Continuous om' → (∀ g, IsConjBySubgroup F (c g) (om g)) →
      (∀ g, IsConjBySubgroup F (c g) (om' g)) → ∃ f ∈ F, ∀ g, om' g = f * om g * f⁻¹

def G.StableSystemConjugateToHom : Prop :=
  ∀ (E G : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (F : Subgroup E) [F.Normal],
    IsClosed (F : Set E) → commutator E ≤ F → ∀ d : G →* E ⧸ F, Continuous d →
    ∀ (c : G → E) (F0 : Subgroup E) (DD : Set E), Sys F d c F0 →
    (∀ f ∈ F, ∀ e ∈ DD, f * e ∈ DD) → Den c DD → Gen F d → Reg F DD →
    ∃ om : G →* E, Continuous om ∧ (∀ g, IsConjBySubgroup F (c g) (om g)) ∧ F0 ≤ d.ker.map om ∧
      ∀ om' : G →* E, Continuous om' → (∀ g, IsConjBySubgroup F (c g) (om' g)) →
        ∃ f ∈ F, ∀ g, om' g = f * om g * f⁻¹

theorem G.stableSystemConjugateToHom_of_goodGraphs (hL : G.GoodGraphAtLevel) (hM : G.HomOfCofinalGoodGraphs) (hU : G.HomUniqueUpToConjugacy) :
    G.StableSystemConjugateToHom := by
  intro E G _ _ _ _ _ _ _ _ _ _ F _ hF hcomm d hd c F0 DD hS hDD hDen hGen hReg
  have H : Hyps F d c F0 DD := ⟨hF, hcomm, hd, hS, hDD, hDen, hGen, hReg⟩
  obtain ⟨om, hom, hc, h0⟩ := hM E G F d c F0 DD H (hL E G F d c F0 DD H)
  exact ⟨om, hom, hc, h0, fun om' hom' hc' => hU E G F d c F0 DD H om om' hom hom' hc hc'⟩

end PadicSections
