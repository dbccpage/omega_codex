import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushingCusps.TowerHypothesisStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def GenericInertiaFixesLowerTower : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ S : Set (HPlace k L), twTowHyp k L A l S →
    ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ P : HPlace A F,
      (∀ a : L, P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1) →
    ∀ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), W.1.comap (algebraMap F _) = P.1 →
    ∀ σ ∈ twStab W, ∀ y, σ (io y) = io y

def InertiaOverSetMovesLowerTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (z : HPlace k L), twTowHyp k L A l S → z ∉ S →
    ∀ W' : towerPlace k L A l (insert z S), twOverSet k L S _ W'.1 →
      ∃ σ ∈ twStab W', ∃ y : twT k L A l S, ∀ y' : twT k L A l (insert z S),
        (y' : A) = (y : A) → σ y' ≠ y'

theorem cusp_inertia_lifting_of_fixes_of_moves (hU : GenericInertiaFixesLowerTower) (hN : InertiaOverSetMovesLowerTower) :
    CuspInertiaLiftingOfTowerHyp := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAl hl hl0 S z hT hz O _ G hG hR hO io hio
    R W' hW'
  have hW'' : twOverSet k L (insert z S) _ W'.1 := by
    obtain ⟨V, hV, h⟩ := hW'
    exact ⟨V, Set.mem_insert_of_mem _ hV, h⟩
  obtain ⟨W, ⟨P, hP, hWP⟩, hmap⟩ := R.cusps' W' hW''
  rcases hP with ⟨V, hV, hPV⟩ | hPe
  · exact ⟨W, ⟨P, ⟨V, hV, hPV⟩, hWP⟩, hmap⟩
  · exfalso
    obtain ⟨σ', hσ', y, hy⟩ := hN k L A l S z hT hz W' hW'
    rw [← hmap] at hσ'
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hσ'
    have hfix := hU k L A F AA l hB hAA hAl hl hl0 S hT io hio P hPe W hWP σ hσ y
    obtain ⟨h1, h2⟩ := R.reduction_towerEmbedding y
    obtain ⟨h3, h4⟩ := R.red_r σ ⟨io y, h1⟩
    apply hy _ h2
    have h5 : R.r ⟨σ (io y), h3⟩ = R.r ⟨io y, h1⟩ := by
      congr 1
      exact Subtype.ext hfix
    rw [h4] at h5
    exact h5

end G
end PadicSections
