import Mathlib

noncomputable section

namespace PadicSections
namespace G

structure SdDatum (l : ℕ) where
  E : Type
  [grp : Group E]
  [top : TopologicalSpace E]
  [tg : IsTopologicalGroup E]
  [cpt : CompactSpace E]
  [tds : TotallyDisconnectedSpace E]
  proL : ∀ N : Subgroup E, N.Normal → IsOpen (N : Set E) → ∃ a : ℕ, N.index = l ^ a
  fg : ∃ s : Finset E, (Subgroup.closure (s : Set E)).topologicalClosure = ⊤
  r : ℕ
  de : E
  c : Fin r → E

attribute [instance] SdDatum.grp SdDatum.top SdDatum.tg SdDatum.cpt SdDatum.tds

variable {l : ℕ}

def sdJ (D : SdDatum l) : Subgroup D.E :=
  (Subgroup.normalClosure ({D.de} : Set D.E)).topologicalClosure

instance sdJ_normal (D : SdDatum l) : (sdJ D).Normal :=
  Subgroup.is_normal_topologicalClosure _

abbrev DatumQuotientGroup (D : SdDatum l) : Type := D.E ⧸ sdJ D

def sdGen (D : SdDatum l) : Option (Fin D.r) → D.E
  | none => D.de
  | some i => D.c i

def quotientPlaceGenerators (D : SdDatum l) : Fin D.r → DatumQuotientGroup D := fun i => (D.c i : DatumQuotientGroup D)

def sdRank {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) : ℕ :=
  sInf {m | ∃ s : Finset H, s.card = m ∧ (Subgroup.closure (s : Set H)).topologicalClosure = ⊤}

def placeElement₂ {G : Type} [Group G] (H : Subgroup G) (ga w : G) : G :=
  w * ga ^ sInf {e : ℕ | 1 ≤ e ∧ w * ga ^ e * w⁻¹ ∈ H} * w⁻¹

def definesSamePlace {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (gen : ι → G) (H : Subgroup G)
    (x y : ι × G) : Prop :=
  x.1 = y.1 ∧ ∃ h ∈ H, ∃ z ∈ (Subgroup.zpowers (gen x.1)).topologicalClosure, y.2 = h * x.2 * z

def sdReps {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (gen : ι → G) (H : Subgroup G)
    (R : Finset (ι × G)) : Prop :=
  (∀ x : ι × G, ∃ y ∈ R, definesSamePlace gen H y x) ∧
    ∀ y ∈ R, ∀ y' ∈ R, definesSamePlace gen H y y' → y = y'

end G
end PadicSections

end
