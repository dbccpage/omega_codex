import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.TwoLevelNodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.FamilyTree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.InnerOnDeeperLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleBaseCase

noncomputable section
namespace ProPGrothendieck.SO.W
open ProPGrothendieck.TowerLevels₃ ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR ProPGrothendieck.SO.M Filter Topology
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [hp : Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Group E] [TopologicalSpace E] {j : Q →* E} {κ : E →* MulAut Q}
theorem w_act (ij : Function.Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹) (cκ : Continuous fun z : E × Q => κ z.1 z.2) (l : UnmarkedLevel p Q) (cr : IsOpenCharacteristicSubgroup l.O.toSubgroup) : ∃ α : E →* MulAut l.Y.Q, (Continuous fun z : E × l.Y.Q => α z.1 z.2) ∧
    (∀ e c, IR.InducesOnLevel j l e c ↔ c = α e) ∧ (∀ s : l.O.toSubgroup, α (j s) = MulAut.conj (l.q s)) ∧ ∀ G, IsInfiniteOnLevel j G l ↔ MulAut.conj.range.relIndex (G.map α) = 0 := by
  have kc := fun e => cκ.comp (Continuous.prodMk_right e)
  have ko : TowerLevels₃.IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
  obtain ⟨α, ha⟩ := exists_action_on_level₂ l kc (by simp [TowerLevels₃.IsStableUnderAction]) ko
  have ad : ∀ e c, IR.InducesOnLevel j l e c ↔ c = α e := fun e d => (inducesOnLevel_iff ij hκ e d).trans ((ha e).2 d)
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have ac : ∀ e (s : l.O.toSubgroup), l.q ⟨_, ko e _ s.2⟩ = α e (l.q s) := fun e s => ((ha e).2 _).2 rfl s _ rfl
  refine ⟨α, ((IsOpenQuotientMap.id.prodMap (MonoidHom.isOpenQuotientMap_of_isQuotientMap (l.con.isClosedMap.isQuotientMap l.con l.sur))).isQuotientMap.continuous_iff.2
    ((l.con.comp ((cκ.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _)).congr fun z => ac z.1 z.2)), ad, fun q => MulEquiv.ext (l.sur.forall.2 fun s => ?_), fun G => ?_⟩
  · rw [← ac, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]; exact congrArg _ (Subtype.ext (ij (by simp [hκ])))
  rw [← infinite_outer_classes_iff_relIndex_eq_zero]
  simp only [IsInfiniteOnLevel, ad, cr, true_and]
  exact forall_congr' fun S => ⟨fun ⟨e, m, h⟩ => ⟨_, ⟨e, m, rfl⟩, h⟩, fun ⟨_, ⟨e, m, rfl⟩, h⟩ => ⟨e, m, h⟩⟩
theorem dn_holds : InfiniteOnLevelDescends := by
  intro p _ P Q E _ _ _ _ _ _ j _ _ _ cj ij n G l₀ l _ iw le cr
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij n
  have cκ := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding cj ij hκ
  obtain ⟨α₀, -, a₀, -, i₀⟩ := w_act ij hκ cκ l₀ iw.1
  obtain ⟨α, -, a, -, i⟩ := w_act ij hκ cκ l cr
  rw [i₀, ← Subgroup.relIndex_comap] at iw
  rw [i, ← Subgroup.relIndex_comap]
  exact Subgroup.relIndex_eq_zero_of_le_left (comap_conj_range_le_of_deeper_level l₀ l le (fun e => cr.2 _ (cκ.comp (.prodMk_right e))) (fun e => (inducesOnLevel_iff ij hκ _ _).1 ((a₀ e _).2 rfl)) fun e => (inducesOnLevel_iff ij hκ _ _).1 ((a e _).2 rfl)) iw
open AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup in
theorem exists_invariant_class_of_normal (ng : SurfaceGraphMultiplier.FiniteOrbitFamilyNormalizer) {Y : ClosedProPSurfaceGroup p} [IsTopologicalGroup E] [CompactSpace E] {α : E →* MulAut Y.Q} (c : Continuous fun z : E × Y.Q => α z.1 z.2) {G : Subgroup E} [G.Normal] (cG : IsClosed (G : Set E)) (i : In Y ≤ G.map α)
    (z : (In Y).relIndex (G.map α) = 0) (h : ∀ e ∈ G, HasMultiplier₂ (α e) 1) {x} (x1 : x ≠ 1) {V : OpenSubgroup E} (v : ∀ e ∈ V, e ∈ G → ∃ q, α e x ∈ Cyc (q * x * q⁻¹)) : ∃ y ≠ 1, ∃ W : OpenSubgroup E, ∀ e ∈ W, ∃ q, α e y ∈ Cyc (q * y * q⁻¹) := by
  have := isCompact_iff_compactSpace.1 cG.isCompact
  have kc := fun e => c.comp (Continuous.prodMk_right e)
  have r : (α.comp G.subtype).range = G.map α := by rw [MonoidHom.range_comp, G.range_subtype]
  obtain ⟨S, s1, s2, s3, s4⟩ := ng p Y G (α.comp G.subtype) (V.comap G.subtype continuous_subtype_val) (c.comp (continuous_subtype_val.prodMap continuous_id)) (r ▸ i) (r ▸ z) (fun e => h e e.2) x x1 fun e m => v e m e.2
  rw [r] at s4
  replace s4 := fun e => s4 (α e) (Subgroup.le_normalizer_map α ⟨e, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) (kc e)
  obtain ⟨k, g, k0, -, -, t⟩ := exists_graphOfGroups_edges_roots s1 s2 s3 fun q a m => let ⟨e, _, u⟩ := i ⟨q, rfl⟩; (show α e a = q * a * q⁻¹ from DFunLike.congr_fun u a) ▸ s4 e a m
  obtain ⟨y, my, a, aS, ay⟩ : ∃ y, tbR S y := ⟨g.c ⟨0, k0⟩, (t _).2 ⟨⟨0, k0⟩, 1, by simp⟩⟩
  obtain ⟨H, cl, hH⟩ := mk_H c y (O := ⊤) isClosed_univ fun _ _ _ => trivial
  choose f q f2 using fun e => (t (α e y)).1 ⟨as_max _ (kc e) my, _, s4 e a aS, mk_mp (α e).toMonoidHom (kc e) (self_mem_cyc₆ _) ay⟩
  have : Finite (E ⧸ H) := .of_injective (fun s => f s.out) fun s s' w => by
    rw [← s.out_eq', ← s'.out_eq']
    have := mem_cyc_conj_iff₅.1 ((f2 s'.out).le (self_mem_cyc₆ _))
    rw [← show f s.out = f s'.out from w] at this
    exact QuotientGroup.eq.2 ((hH _).2 ⟨α s.out⁻¹ (q s'.out * (q s.out)⁻¹), trivial, by
      simpa [mul_assoc] using mk_mp (α s.out⁻¹).toMonoidHom (kc _) (y := y) (by simpa using self_mem_cyc₆ y) ((f2 s.out).ge ((mem_cyc_conj_iff₅ (z := q s.out * ((q s'.out)⁻¹ * α s'.out y * q s'.out) * (q s.out)⁻¹)).2 (by simpa [mul_assoc] using this)))⟩)
  have := H.finiteIndex_of_finite_quotient
  exact ⟨y, my.1, ⟨H, H.isOpen_of_isClosed_of_finiteIndex cl⟩, fun e m => ((hH e).1 m).imp fun _ u => mem_cyc_conj_iff₅.2 u.2⟩
end ProPGrothendieck.SO.W
