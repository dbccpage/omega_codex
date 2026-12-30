import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem hyperellipticOrbitLemma_of_layer_metabelian (fl : HyperellipticLayerLemma) (mb : CurveTowers.X.OneCircleForRamifiedLayers) (br : CurveTowers.X.CircleConnectingLemma) : CurveTowers.X.CompleteOrbitLemma := by
  rintro p hp Y T v D x auxiliaryFullCondition na vc xL dx N md ⟨pn, ti, sm, W, dk, kd, lf⟩
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have g2 := Y.sf.1
  have r : ∀ {G : Type} [Group G] (a b : Fin Y.g → G) (c : Fin 0 → G), CuspidalExtension.rel a b c = rel a b := fun _ _ _ => by simp [CuspidalExtension.rel, rel]
  let R : CuspidalExtension.ProPSurfaceGroup p Y.g 0 Y.Q := ⟨Y.a, Y.b, Fin.elim0, Y.pro, (r _ _ _).trans Y.sf.2.1, fun G _ _ h a b c e => by simpa [funext_iff] using Y.sf.2.2 G h a b ((r _ _ _).symm.trans e)⟩
  let Z : A.P.Su p := { Q := Y.Q, g := Y.g, nn := fun O => max 2 (O.index * (2 * Y.g - 2)), odd := Y.odd, pro := Y.pro, sf := ⟨fun _ => le_max_left _ _, (CuspidalExtension.unitriangular_CU_holds p _ _ _ R (by omega)).1,
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).toFinset, by rw [Set.Finite.coe_toFinset]; exact R.dense⟩ }
  have nn : ∀ O : OpenSubgroup Y.Q, Z.nn O.toSubgroup = O.toSubgroup.index * (2 * Y.g - 2) := fun O => max_eq_right ((show 2 ≤ 2 * Y.g - 2 by omega).trans (Nat.le_mul_of_pos_left _ ((Y.pro O).elim fun _ e => e ▸ pow_pos hp.out.pos _)))
  obtain ⟨ζ, z⟩ := SenTheoryCharts.exists_compatible_primitiveRoots_prime_pow p
  have f := fl p Z T Y.a Y.b Y.sf auxiliaryFullCondition
  obtain ⟨I, τ, bg, k⟩ := mb p Z T v D x f na vc xL dx ζ Y.a Y.b W z Y.sf auxiliaryFullCondition sm dk N md pn ti kd lf
  refine ⟨I, τ, bg, fun S o => ?_⟩
  obtain ⟨H, h, m⟩ := k S o
  obtain ⟨U, u, b⟩ := br p Z T N md f g2 nn H m
  refine ⟨U, u.trans h, ?_⟩
  unfold M.CharacterHasAllTails
  rwa [← nn]
end ProPGrothendieck.CurveTowers.V
