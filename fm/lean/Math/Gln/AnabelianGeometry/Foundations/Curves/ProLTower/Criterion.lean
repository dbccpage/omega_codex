import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.CriterionHypotheses

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace TowerCriterionProof

theorem towerActionCriterion_of (h1 : TowerLevelIsFunctionField) (h2 : LevelIndexPrimePower) (h3 : LevelParametersPreserved) (h4 : LevelKummerClause) : TowerActionCriterion := by
  intro p l _ _ K _ _ k _ _ _ F _ _ A _ _ hlp hK hb G _ d ρ ha hb' hc hd
  have hH : TowerCriterionHypotheses p l K k F A G d ρ := ⟨hlp, hK, hb, ha, hb', hc, hd⟩
  letI : Algebra k (TT k A F l) := towerConstAlgebra l
  exact ⟨ha, fun J => ⟨h1 p l K k F A G d ρ hH J, h2 p l K k F A G d ρ hH J,
    h3 p l K k F A G d ρ hH J, h4 p l K k F A G d ρ hH J, hd J⟩⟩

end TowerCriterionProof

end PadicSections.G.Mv
