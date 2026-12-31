import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

theorem nonIsotrivialCurveStatement_of_admissible (hT : TowerPairProperty) (hD : ConstantActionExists₂) (hTw : SourceTowerAdmissible) (hTw' : TargetTowerAdmissible) (hGM : TargetBaseGenusNonIsotrivial) : NonIsotrivialCurveStatement := by
  intro p l _ _ K _ _ k _ _ _ F F' _ _ _ _ F₀ F₀' A A' _ _ _ _ g' hlp hK hb hb' hKf hKf' hg hg2 hMo
    φ hov hop
  obtain ⟨d, hd⟩ := hD K k F F₀ A l hb.1 hKf
  have hOK : (towerPairOfHom l F₀ F₀' d φ).IsValidTowerPair l :=
    ⟨hTw p l K k F F' F₀ F₀' A A' hlp hK hb hKf d hd φ,
      hTw' p l K k F F' F₀ F₀' A A' hlp hK hb hb' hKf hKf' d hd φ hov hop,
      fun y => hov.2 y,
      (hGM p l K k F F' F₀ F₀' A A' g' hlp hK hb hb' hKf hKf' hg hg2 hMo d hd φ hov hop).1,
      (hGM p l K k F F' F₀ F₀' A A' g' hlp hK hb hb' hKf hKf' hg hg2 hMo d hd φ hov hop).2⟩
  obtain ⟨e, ψ, h1, h2⟩ := hT p l K k hlp hK (towerPairOfHom l F₀ F₀' d φ) hOK
  exact ⟨e, ψ, fun c => h1 c, fun g y => h2 g y⟩

end PadicSections.G.Mv
