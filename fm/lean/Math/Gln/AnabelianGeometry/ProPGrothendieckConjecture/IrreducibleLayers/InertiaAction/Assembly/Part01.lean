import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.FaithfulQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.InertiaCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.IR.J2
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M Filter Topology
theorem ht_by {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) {e : Z.E} {u : ℤ_[p]ˣ} (h : ElementActsOnSecondHomologyBy p Z.j Y.a Y.b e u) : NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (Z.κ e) u := by
  obtain ⟨c, a, b⟩ := h
  obtain rfl : c = Z.κ e := funext fun y => Z.con.2.1 (by rw [a, (Z.inn e y).1])
  exact (h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 b
theorem ht_of (hj : ProPGrothendieck.IR.InertiaCharacterExtendsGlobally) (fq : ProPGrothendieck.IR.J2.FaithfulQuotientExists) (fg : ProPGrothendieck.IR.J2.FaithfulQuotientFinitelyGenerated) (fo : ProPGrothendieck.IR.J2.FaithfulQuotientNoFiniteOrbit) (rg : ProPGrothendieck.IR.J2.FaithfulQuotientRigidity) (tg : ProPGrothendieck.IR.J2.InertiaActionGroupTheorem 0) : ProPGrothendieck.IR.J2.IrreducibleLayersExtensionStatement := by
  intro p _ Y Z W gz fin ⟨x, e, he, u, eH, hu, inf⟩
  obtain ⟨X, m, q⟩ := fq p Y Z
  obtain ⟨χ, -, hχ⟩ := MarkedSurfaceGroups.hi_z Z
  have b := q.2.2.2.2
  obtain rfl : u = X.χ (X.M.π (m e)) := ((hχ _ _).1 (ht_by Z hu)).symm.trans ((hχ _ _).1 (ht_by Z (b e)))
  have f := fun e o => fin e o _ (b e)
  obtain ⟨gm, fg⟩ := fg p Y Z W X m q gz f
  obtain ⟨fc, gl⟩ := fo p Y Z W X m q gz f
  obtain ⟨H, s, oH, cs, hs, iv⟩ := rg p Y Z W X m q gz x
  obtain ⟨t, -, ht⟩ := hs e he eH
  have ev := tg p Y.g X _ Y.odd ⟨⟨_, inf⟩, gm, fg, fc⟩ (Nat.zero_le _) H s oH cs gl ⟨t, ht ▸ inf⟩ iv
  rw [(IsInducing.subtypeVal.comp IsInducing.subtypeVal).nhds_eq_comap, eventually_comap] at ev
  obtain ⟨U, hU, oU, m1⟩ := mem_nhds_iff.1 ((Z.con.2.2.tendsto' 1 _ (map_one _)).eventually ev)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oU m1
  refine hj p Y Z W gz ⟨x, N.toOpenSubgroup, fun e he o eH => ?_⟩
  obtain ⟨t, h1, h2⟩ := hs e he eH
  have := ht_by Z (b e)
  rw [← h2, hU (hN o) t h1] at this
  rw [Ac.H2, ← h1]
  exact this
end ProPGrothendieck.IR.J2
