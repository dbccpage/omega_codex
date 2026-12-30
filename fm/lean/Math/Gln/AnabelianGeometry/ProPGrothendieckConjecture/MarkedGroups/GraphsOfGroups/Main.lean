import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.GroupAtPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.CompleteCurves

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
theorem st_of (nr : ProPGrothendieck.MarkedSurfaceGroups.GraphNormalFormSameField) (sr : ProPGrothendieck.MarkedSurfaceGroups.SR) (ln : ProPGrothendieck.MarkedSurfaceGroups.LocalMarkedGraph) (ag : ProPGrothendieck.MarkedSurfaceGroups.EdgePreservingMapsActOnGraph) (vs : ProPGrothendieck.MarkedSurfaceGroups.VerticesAreCurves) (hdo : ProPGrothendieck.MarkedSurfaceGroups.ClosedProPCriterion) : ProPGrothendieck.MarkedSurfaceGroups.ST := by
  intro p _ K _ _ _ hp Ω Q E _ _ _ F _ S R _ _ _ _ _ _ _ _ _ _ j π h1 h2 c1 c2 c3 c4 c5 c6 g n a b y ty ix kp w
  have : T2Space Q := .of_injective_continuous c2 c1
  have hP : ProP p Q := fun U o _ => ix ⟨U, o⟩
  obtain ⟨Y, Z, W, π', κ, ρ, u, wg, gv⟩ := nr p K hp Ω Q E F S R j π h1 h2 c1 c2 c3 c4 c5 c6
  have := localConverse_totallyDisconnectedSpace u
  have hκ := u.2.2.2.2.2.2.1
  have kc : ∀ e, Continuous (κ e) := fun e => (c1.isClosedEmbedding c2).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  simp only [← hκ, Subgroup.mem_map_iff_mem c2] at kp
  refine or_iff_not_imp_left.2 fun nc => ?_
  have h0 : n = 0 → ∃ z, MaxCyc z ∧ HasFiniteOrbitUnder κ Set.univ z := fun n0 => by_contra fun o => by
    have sf := (ty.resolve_right fun m => by have := m.1; omega).2
    obtain ⟨m1, m2, -⟩ := NodalSurfaceGroup.malnormal_main p Q g _ _ hP (surfaceSystem_top_of_isProPSurfaceGroup sf)
    refine nc ⟨n0, (hdo p K hp Ω Q E F S R j π h1 h2 c1 c2 c3 c4 c5 c6 g a b sf ix).2 ⟨w, fun x hx => (forall_openSubgroup_conj_notMem_iff_not_finiteOrbit c2 hκ x).2 fun ⟨U, hU⟩ => ?_⟩⟩
    obtain ⟨c, hc, m⟩ := m1 x hx
    refine o ⟨c, hc, U, fun e he t => (hU e he t).imp fun q hq => ?_⟩
    have a1 : κ e x ∈ Cyc (q * c * q⁻¹) := cyc_le_cyc_of_mem₄ (map_mem_cyc_map₄ (MulAut.conj q) (continuous_mulAut_conj₅ _) m) hq
    exact m2 _ (κ e c) _ (maxCyc_conj q hc) (by simpa using hx) a1 ((conj_eq_self_of_mem_cyc (map_mem_cyc_map₄ (κ e) (kc e) m)).symm ▸ a1)
  obtain ⟨x, U, A, eA, wA, mp, h2, fo⟩ := sr p Y Z W Q E j π' κ ρ u g n a b y ⟨hP, ty⟩ kp (wg w)
  have cr := (continuous_constants_restriction u).comp u.2.2.2.1
  have : CompactSpace A := isCompact_iff_compactSpace.1 (eA ▸ (isClosed_decompositionSubgroup₃ u x).inter (U.isClosed.preimage cr) : IsClosed (A : Set E)).isCompact
  have r1 : ∀ q, ρ (π' (j q)) = 1 := fun q => (congrArg ρ (proj_comp_incl_eq_one u q)).trans (map_one ρ)
  have jA : ∀ q, j q ∈ A := fun q => eA.ge ⟨incl_mem_decompositionSubgroup u x q, show ρ _ ∈ U from r1 q ▸ one_mem U⟩
  have fA : ∀ z, MaxCyc z → (HasFiniteOrbitUnder (κ.comp A.subtype) Set.univ z ↔ HasFiniteOrbitUnder κ Set.univ z) := fun z m => (Fo_subtype_iff κ A z).trans ⟨fo z m, fun ⟨V, f⟩ => ⟨V, fun e i _ => f e i trivial⟩⟩
  obtain ⟨k, G, gd, ed, vx⟩ := ln p Q A (j.codRestrict A jA) (κ.comp A.subtype) ((ρ.comp π').comp A.subtype) hp (c1.subtype_mk _) (fun _ _ e => c2 (congrArg Subtype.val e))
    (cr.comp continuous_subtype_val) (by
      rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.coe_map, eA]
      exact sr_img u x (U.isOpen.preimage cr)) (MonoidHom.ext r1) (fun e q => Subtype.ext (hκ e q)) (fun e => exists_action_eq_conj_of_restrict_eq_one u x e (eA.le e.2).1) g n a b y ⟨hP, ty⟩
    ((Wg_subtype_iff κ (ρ ∘ π') A).2 wA) mp fun n0 => ⟨fun e => h2 n0 e e.2, (h0 n0).imp fun z o => ⟨o.1, (fA z o.1).2 o.2⟩⟩
  replace ed : ∀ z, MaxCyc z → z ∉ CuspedSurfaceGroupWeights.Cusp y → (HasFiniteOrbitUnder κ Set.univ z ↔ ∃ i, ConjCyc (G.c i) z) := fun z m c => (fA z m).symm.trans (ed z m c)
  have pe : ∀ e i, ∃ l, ConjCyc (G.c l) (κ e (G.c i)) := fun e i => by
    obtain ⟨m, c⟩ := gd.2.1.1 i
    obtain ⟨V, f⟩ := (ed _ m c).2 ⟨i, conjCyc_refl _⟩
    refine (ed _ (maxCyc_map_mulEquiv (κ e) (kc e) (by simpa using kc e⁻¹) m) fun ⟨l, t, o⟩ => ?_).1 ⟨V.comap (MulAut.conj e⁻¹).toMonoidHom (continuous_mulAut_conj₅ _), fun s hs _ => ?_⟩
    · obtain ⟨q, hq⟩ := kp e⁻¹ l
      have := cyc_le_cyc_of_mem₄ (map_mem_cyc_map₄ (MulAut.conj (κ e⁻¹ t)) (continuous_mulAut_conj₅ _) hq) (by simpa using map_mem_cyc_map₄ (κ e⁻¹) (kc _) o : G.c i ∈ _)
      exact c ⟨l, κ e⁻¹ t * q, by simpa [mul_assoc] using this⟩
    · obtain ⟨q, hq⟩ := f _ hs trivial
      exact ⟨κ e q, by simpa using map_mem_cyc_map₄ (κ e) (kc e) hq⟩
  obtain ⟨rg, na⟩ := ag p Q g n k a b y G hp ⟨hP, ty⟩ gd
  have nb := fun e => na (κ e) (kc e) (fun c => (kp e c).imp fun q h => procyclic_action_eq_of_maxCyc kc (CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p hp hP (ty.resolve_left fun o => (c.cast o.1).elim0) c) h)
    fun i => ⟨pe e i, map_inv κ e ▸ pe e⁻¹ i⟩
  refine ⟨k, G, gd, fun z m c => Iff.trans ?_ (ed z m c), fun e c h => ?_, fun v => ?_⟩
  · simp only [HasFiniteOrbitUnder, ← hκ, Subgroup.mem_map_iff_mem c2, Set.mem_univ, forall_const]
  · obtain rfl : c = κ e := MulEquiv.ext fun q => c2 ((h q).trans (hκ e q).symm)
    exact nb e
  · obtain ⟨k₀, fd, cm⟩ := vx v
    refine gv _ _ (vs p Y Z W Q E j π' κ ρ u g n k y G x U v k₀ gd rg nb fd ?_)
    convert cm using 3
    exact ⟨fun ⟨e, m, h⟩ => ⟨⟨e, eA.ge m⟩, h⟩, fun ⟨e, h⟩ => ⟨e, eA.le e.2, h⟩⟩
end ProPGrothendieck.MarkedSurfaceGroups
