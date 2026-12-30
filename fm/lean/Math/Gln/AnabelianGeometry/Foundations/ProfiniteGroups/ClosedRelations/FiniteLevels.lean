import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

namespace PadicSections
namespace G

variable {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]

def HasNormalizerFiniteLevels (D : ProfiniteCorrespondenceDatum G' G) : Prop :=
  ∃ U : Subgroup G → Subgroup G', (∀ N, IsOpenNormalSubgroup N → IsOpenNormalSubgroup (U N)) ∧
    ∀ (N₁ : Subgroup G) [N₁.Normal], IsOpen (N₁ : Set G) →
      ∃ (Nm V : Subgroup G') (om : Nm →* G ⧸ N₁), IsOpenNormalSubgroup V ∧ Nm ⊔ V = ⊤ ∧
        (∀ t : Nm, (t : G') ∈ V → om t = 1) ∧
        (∀ t : Nm, ∃ x : G, ((t : G'), x) ∈ D.CC ∧
          (QuotientGroup.mk x : G ⧸ N₁) ∈ Subgroup.zpowers (om t)) ∧
        (∀ g g' x x', g⁻¹ * g' ∈ V → (g, x) ∈ D.CC → (g', x') ∈ D.CC → SameCyclicClassMod N₁ x x') ∧
        ∀ N : Subgroup G, IsOpenNormalSubgroup N → N₁ ≤ N → V ≤ U N ∧
          ∀ t : Nm, (t : G') ∈ U N → ∃ y ∈ N, om t = (QuotientGroup.mk y : G ⧸ N₁)

def FiniteLevelDescent : Prop :=
  ∀ (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
    (D : ProfiniteCorrespondenceDatum G' G), IsGoodCorrespondenceDatum D → HasNormalizerFiniteLevels D → HasFiniteLevelHoms D

theorem existsDegreeCompatibleHom_of_levelHom (l : ℕ) (hl : l.Prime) (ab : ℕ → ℕ+)
    (hab : ∀ k : ℕ, ∃ b : ℕ, l ^ k ∣ (ab b : ℕ)) (hLim : ContinuousHomOfFiniteLevels) (hT8 : DegreeScaledSectionOfHom)
    (hAl : ExponentOneAtPrimePowers) (hDesc : FiniteLevelDescent) (D : ProfiniteCorrespondenceDatum G' G) (h01 : IsGoodCorrespondenceDatum D)
    (hOm : HasNormalizerFiniteLevels D) (h6 : ∀ th : G' →* G, Continuous th → HasProfinitePowInCorrespondence D th → DegreeCompCongrModuli ab D th) :
    ExistsDegreeCompatibleHom l hl ab D :=
  existsDegreeCompatibleHom_of_finiteLevels l hl ab hab hLim hT8 hAl D h01 (hDesc G' G D h01 hOm) h6

end G
end PadicSections
