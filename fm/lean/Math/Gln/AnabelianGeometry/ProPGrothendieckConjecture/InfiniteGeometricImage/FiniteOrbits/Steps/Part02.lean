import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.LineClasses

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology MulAut Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {α : E →* MulAut Y.Q} (c : Continuous fun z : E × Y.Q => α z.1 z.2)
include c
theorem fo_range_iff {y} (m : MaxCyc y) : N.HasFiniteLineOrbit α.range y ↔ HasFiniteCyclicOrbit α y := by
  classical
  have ce := fun e => c.comp (Continuous.prodMk_right e)
  obtain ⟨H, a, b⟩ := k_H c y
  refine ⟨fun ⟨T, h⟩ => a.2 ?_, fun h => ?_⟩
  · choose t t1 t2 using fun e => h _ ⟨e, rfl⟩
    have := Finite.of_injective (fun z : E ⧸ H => (⟨_, t1 z.out⟩ : T)) fun z z' o => by
      obtain ⟨q, w⟩ := conjCyc_map (α z.out⁻¹).toMonoidHom (ce _) (conjCyc_trans (conjCyc_symm₂ (t2 z.out)) ((show t z'.out = t z.out from (congrArg Subtype.val o).symm) ▸ t2 z'.out))
      exact z.out_eq'.symm.trans ((QuotientGroup.eq.2 ((b _).2 ⟨q, by simpa using w.le (self_mem_cyc₆ _)⟩)).trans z'.out_eq')
    exact H.index_ne_zero_of_finite
  have := Subgroup.fintypeOfIndexNeZero (a.1 h)
  refine ⟨Finset.univ.image fun z : E ⧸ H => α z.out y, ?_⟩
  rintro _ ⟨e, rfl⟩
  obtain ⟨q, w⟩ := (b _).1 (QuotientGroup.eq.1 (e : E ⧸ H).out_eq')
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (e : E ⧸ H)), by
    simpa using conjCyc_map (α (e : E ⧸ H).out).toMonoidHom (ce _) ⟨q, cyc_eq_of_maxCyc_of_mem₃ (maxCyc_conj_of_maxCyc q m) (maxCyc_map_mulAut (ce _) m) (maxCyc_map_mulAut (ce _) m).1 w (self_mem_cyc₆ _)⟩⟩
theorem cn_range_iff {D} : N.IsVirtuallyInnerOn α.range D ↔ IsLocallyInnerOn α D := by
  obtain ⟨H, a, b⟩ := k_C c D
  refine ⟨fun ⟨P, _, i, h⟩ => a.2 (ne_zero_of_dvd_ne_zero (P.index_comap α ▸ i) (Subgroup.index_dvd_of_le fun e m => (b e).2 (h _ m))), fun h => ⟨H.map α, Subgroup.map_le_range _ _, ?_, ?_⟩⟩
  · exact Subgroup.index_comap _ α ▸ ne_zero_of_dvd_ne_zero (a.1 h) (Subgroup.index_dvd_of_le (Subgroup.le_comap_map α H))
  rintro _ ⟨e, m, rfl⟩
  exact (b e).1 m
end
theorem compactGroupGraph_of_finiteOrbitGraph (nt : FiniteOrbitGraph) : N.CompactGroupGraph := by
  rintro p _ Y _ ⟨i, E, _, _, _, _, κ, c, rfl⟩ inf ⟨y, m, f⟩
  let α := QuotientGroup.kerLift κ
  have c' : Continuous fun z : (E ⧸ κ.ker) × Y.Q => α z.1 z.2 := (QuotientGroup.isOpenQuotientMap_mk.prodMap .id).continuous_comp_iff.1 c
  have j : Function.Injective fun e y => α e y := DFunLike.coe_injective.comp (QuotientGroup.kerLift_injective κ)
  have cj : Continuous fun e y => α e y := continuous_pi fun y => c'.comp (.prodMk_left y)
  have := T2Space.of_injective_continuous j cj
  have : TotallyDisconnectedSpace (E ⧸ κ.ker) := ⟨isTotallyDisconnected_of_image cj.continuousOn j (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have : MeasureValuedCocycles.Pf (E ⧸ κ.ker) := {}
  have r : κ.range = α.range := Subgroup.ext fun k => ⟨fun ⟨e, o⟩ => ⟨(e : E ⧸ κ.ker), o⟩, fun ⟨e, o⟩ => let ⟨d, t⟩ := QuotientGroup.mk_surjective e; ⟨d, (congrArg α t).trans o⟩⟩
  rw [r] at i inf f ⊢
  obtain ⟨k, G, k0, gd, rg, g1, g2⟩ := nt p Y _ α c' i (fun o => let ⟨P, _, a, b⟩ := (cn_range_iff c').2 o; a (Subgroup.relIndex_eq_zero_of_le_left
    (fun k w => (b k w).imp fun f t => MulEquiv.ext fun d => (t d trivial).symm) inf)) ⟨y, m.1, (fo_range_iff c' m).1 f⟩
  refine ⟨k, G, k0, gd, rg, g1, fun y m => (fo_range_iff c' m).trans ((g2 y).trans ⟨?_, ?_⟩)⟩
  · rintro ⟨f, ⟨e, w⟩ | ⟨v, w⟩⟩
    exacts [.inl ⟨e, f⁻¹, cyc_eq_of_maxCyc_of_mem₃ (maxCyc_conj_of_maxCyc _ (gd.2.1.1 e).1) m m.1 (mem_cyc_conj_iff₅.2 (by simpa using w)) (self_mem_cyc₆ _)⟩, .inr ⟨v, f, (cn_range_iff c').2 w.1, w.2⟩]
  rintro (⟨e, t, w⟩ | ⟨v, f, w⟩)
  exacts [⟨t⁻¹, .inl ⟨e, by simpa using mem_cyc_conj_iff₅.1 (w.le (self_mem_cyc₆ _))⟩⟩, ⟨f, .inr ⟨v, (cn_range_iff c').1 w.1, w.2⟩⟩]
end ProPGrothendieck.SO.FiniteOrbits₃
