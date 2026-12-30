import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FiniteLevels

namespace PadicSections
namespace G

variable {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]

def HasNormalizerHom (D : ProfiniteCorrespondenceDatum G' G) : Prop :=
  ∀ (N₃ : Subgroup G) [N₃.Normal], IsOpen (N₃ : Set G) → ∀ V : Subgroup G', IsOpenNormalSubgroup V →
    ∃ (Nm : Subgroup G') (om : Nm →* G ⧸ N₃), Nm ⊔ V = ⊤ ∧
      ∀ t : Nm, ∃ x : G, ((t : G'), x) ∈ D.CC ∧
        (QuotientGroup.mk x : G ⧸ N₃) ∈ Subgroup.zpowers (om t)

def NormalizerFiniteLevelsOfHom : Prop :=
  ∀ (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
    (D : ProfiniteCorrespondenceDatum G' G), IsGoodCorrespondenceDatum D → HasNormalizerHom D → HasNormalizerFiniteLevels D

theorem existsDegreeCompatibleHom_of_degreeCompCongrModuli (l : ℕ) (hl : l.Prime) (ab : ℕ → ℕ+)
    (hab : ∀ k : ℕ, ∃ b : ℕ, l ^ k ∣ (ab b : ℕ)) (hLim : ContinuousHomOfFiniteLevels) (hT8 : DegreeScaledSectionOfHom)
    (hAl : ExponentOneAtPrimePowers) (hDesc : FiniteLevelDescent) (hB : NormalizerFiniteLevelsOfHom) (D : ProfiniteCorrespondenceDatum G' G)
    (h01 : IsGoodCorrespondenceDatum D) (hA : HasNormalizerHom D)
    (h6 : ∀ th : G' →* G, Continuous th → HasProfinitePowInCorrespondence D th → DegreeCompCongrModuli ab D th) :
    ExistsDegreeCompatibleHom l hl ab D :=
  existsDegreeCompatibleHom_of_levelHom l hl ab hab hLim hT8 hAl hDesc D h01 (hB G' G D h01 hA) h6

end G
end PadicSections
