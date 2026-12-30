import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR ProPGrothendieck.SO.M
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
theorem deepLevelsNoFiniteOrbit_of_hypotheses (lv : SO.M.ExistsDeepLevels₂) (b0 : SO.M.B0) (s1 : SO.FiniteOrbits₃.S1) (hx : SO.M.MarkExponentIsMultiplier) : deepLevelsNoFiniteOrbit := by
  intro p _ M E _ _ _ κ χ cκ inn kq bY nt nx N'
  have kc : ∀ e, Continuous (κ e) := fun e => cκ.comp (Continuous.prodMk_right e)
  obtain ⟨-, N, hN⟩ := lv p M
  by_contra hc
  push Not at hc
  obtain ⟨y, my, ny, T, hT⟩ := b0 p M κ.range inn (by rintro _ ⟨e, rfl⟩; exact ⟨_, bY e⟩) fun N₂ => by
    obtain ⟨O, le, cr⟩ := exists_characteristic_level_le M.mk' M.pro (N₂ ⊓ N ⊓ N')
    obtain ⟨l, rfl⟩ := hN O fun y m => (le m).1.2
    obtain ⟨x, fx, x1⟩ := hc l (fun y m => (le m).2) cr
    have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
    obtain ⟨α, ha⟩ := exists_action_on_level₂ l kc kq ko
    refine ⟨l, fun y m => (le m).1.1, cr, _, finite_orbits_orthogonal_family s1 hx cκ inn l ko ha (.of_forall bY) nt x1 ?_⟩
    obtain ⟨u, rfl⟩ := l.sur x
    refine fx.mono fun e w => ?_
    obtain ⟨q, hq⟩ := w u ⟨κ e u, ko e _ u.2⟩ rfl rfl
    exact ⟨q, (((ha e).2 _).2 rfl u ⟨κ e u, ko e _ u.2⟩ rfl) ▸ hq⟩
  exact nx y my ny (eventually_class_preserved_of_finite_classes cκ y T hT)
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
