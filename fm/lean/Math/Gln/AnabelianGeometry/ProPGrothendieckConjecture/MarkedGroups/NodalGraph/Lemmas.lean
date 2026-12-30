import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NormaliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.FiniteOrbitCyclicClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ConjugatorNearOne

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {N : Subgroup Q}
  {g n : ℕ} {a b : Fin g → Q} {x : Fin n → Q}
omit [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem commute_map_iff_commutator_mem_pResidual {G : Type} [Group G] [TopologicalSpace G] {q : N →* G} (h : ProfiniteSurfaceGroupLocal.Up p N q) (u v : N) : q v * q u = q u * q v ↔ v.1 * u * v.1⁻¹ * u.1⁻¹ ∈ Op p N := by
  refine .trans ?_ (maxProPQuotient_eq_one_iff_mem_pResidual h (v * u * v⁻¹ * u⁻¹))
  simp [mul_inv_eq_iff_eq_mul]
theorem exists_maxCyclic_containing_level_centralizer (h : IsHyperbolicProfinitePresentation a b x) (o : IsOpen (N : Set Q)) {u : Q} (m : u ∈ N) (k : u ∉ Op p N) : ∃ C, Mx p N C ∧ ∀ v ∈ N, v * u * v⁻¹ * u⁻¹ ∈ Op p N → v ∈ C := by
  obtain ⟨G, _, _, _, _, _, _, q, g₁, n₁, a₁, b₁, y, cb, tb, hq, pp, -⟩ := exists_maxProPQuotient_hyperbolic_type p h o
  have k' := mt (maxProPQuotient_eq_one_iff_mem_pResidual hq ⟨u, m⟩).1 k
  obtain ⟨z, hz⟩ := exists_commute_iff_mem_procyclic pp k'
  have z0 := (hz _).1 rfl
  exact ⟨_, ⟨G, _, _, ‹_›, ‹_›, q, z, hq, ⟨fun e => k' (procyclic_le_of_isClosed₃ (D := ⊥) (by simp) e z0), fun c l => ProPGrothendieck.SurfaceActionWeightCriterion.cyc_le_cyc_of_mem₄ ((hz c).1 (commute_of_mem_cyc₂ (self_mem_procyclic₃ c) (l z0)))⟩, rfl⟩,
    fun v s t => ⟨⟨v, s⟩, (hz _).1 ((commute_map_iff_commutator_mem_pResidual hq _ _).2 t), rfl⟩⟩
theorem maxCyclic_level_eq_of_mem (h : IsHyperbolicProfinitePresentation a b x) (o : IsOpen (N : Set Q)) {u : Q} (m : u ∈ N) (k : u ∉ Op p N) {C D : Subgroup Q} (c : Mx p N C) (d : Mx p N D) (c' : u ∈ C) (d' : u ∈ D) : C = D := by
  obtain ⟨B, b1, b2⟩ := exists_maxCyclic_containing_level_centralizer h o m k
  have : ∀ C, Mx p N C → u ∈ C → C = B := fun C c c' => maxCyclic_level_eq_of_le o c b1 (by
    obtain ⟨G, _, _, _, _, q, z, hq, -, rfl⟩ := c
    obtain ⟨u, s, rfl⟩ := c'
    rintro _ ⟨v, t, rfl⟩
    exact b2 _ v.2 ((commute_map_iff_commutator_mem_pResidual hq _ _).1 (commute_of_mem_cyc₂ t s)))
  exact (this C c c').trans (this D d d').symm
variable [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {j : Q →* E} {κ : E →* MulAut Q}
theorem exists_maxCyclic_classFixed_of_finiteOrbit (jc : Continuous j) (ji : Function.Injective j) (kj : ∀ e x, j (κ e x) = e * j x * e⁻¹) (h : IsHyperbolicProfinitePresentation a b x) (r : IsOpenCharacteristicSubgroup N) {y : Q} (fo : HasFiniteOrbitUnder κ Set.univ y) (k : ¬ Cyc y ⊓ N ≤ Op p N) :
    ∃ C, Mx p N C ∧ ClassFixedByOpenPart κ Set.univ N C ∧ Cyc y ⊓ N ≤ C := by
  obtain ⟨u, ⟨u1, u2⟩, u3⟩ := SetLike.not_le_iff_exists.1 k
  obtain ⟨C, c1, c2⟩ := exists_maxCyclic_containing_level_centralizer h r.1 u2 u3
  have le : Cyc y ⊓ N ≤ C := fun v m => c2 v m.2 (by rw [commute_of_mem_cyc₂ m.1 u1]; simp)
  obtain ⟨O, o1, o2⟩ := (jc.isClosedEmbedding ji).isInducing.isOpen_iff.1 r.1
  obtain ⟨R, hR⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o1 (map_one j ▸ o2.ge N.one_mem)
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_subset_of_mem_nhds₂ (eventually_exists_conjugator_mem_level jc ji kj (N := N) R.toOpenSubgroup (fun d m => o2.le (hR m)) fo)
  refine ⟨C, c1, ⟨U.toOpenSubgroup, fun e m _ => ?_⟩, le⟩
  obtain ⟨d, d1, d2⟩ := hU m
  have kc : ∀ e, Continuous (κ e) := fun e => (continuous_action_uncurry₂ jc ji kj).comp (Continuous.prodMk_right e)
  have kc' : Continuous (κ e).symm := by simpa using kc e⁻¹
  have w := r.2 _ (kc e) u u2
  refine ⟨d, d1, maxCyclic_level_eq_of_mem h r.1 w (fun t => u3 (by simpa using map_mem_pResidual (κ e).symm.toMonoidHom kc' (r.2 _ kc') t))
    (Mx_map_mulAut r c1 _ (ProPGrothendieck.SurfaceActionWeightCriterion.continuous_mulAut_conj₅ d) (ProPGrothendieck.SurfaceActionWeightCriterion.continuous_mulAut_conj₅ d⁻¹ |>.congr (by simp))) (Mx_map_mulAut r c1 _ (kc e) kc') (mem_conjSubgroup_iff₁₂.2 (le ⟨d2 u u1, N.mul_mem (N.mul_mem (N.inv_mem d1) w) d1⟩)) ⟨u, le ⟨u1, u2⟩, rfl⟩⟩
end
theorem pn_of (na : ProPGrothendieck.MarkedSurfaceGroups.ProfiniteNormalFormSameField) (sl : ProPGrothendieck.MarkedSurfaceGroups.SL) (lg : ProPGrothendieck.MarkedSurfaceGroups.LocalGraphExists) (pa : ProPGrothendieck.MarkedSurfaceGroups.TracePreservingMapsActOnGraph) (va : ProPGrothendieck.MarkedSurfaceGroups.VerticesAreCurves₂) (sg : ProPGrothendieck.MarkedSurfaceGroups.ProPElementInTraceAtAllLevels) (vp : ProPGrothendieck.MarkedSurfaceGroups.ProfiniteCurveActionConsequence) (pw : ProPGrothendieck.MarkedSurfaceGroups.ProfiniteGroupCurveLaw) : ProPGrothendieck.MarkedSurfaceGroups.ProfiniteWeightsCurveOrGraph := by
  intro p _ K _ _ _ p2 Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π₀ h1 h2 c1 c2 c3 c4 c5 c6 g n a b x gn pr m₀ w₀
  have : T2Space Q := .of_injective_continuous c2 c1
  by_cases np : NoFiniteProPOrbitOffMarks p x j
  · exact .inl ((pw p K p2 Ω Q E F A R j π₀ h1 h2 c1 c2 c3 c4 c5 c6 g n a b x gn pr m₀).2 ⟨w₀, np⟩)
  obtain ⟨Y, Z, W, π, κ, ρ, u, n1, n2, n3⟩ := na p K p2 Ω Q E F A R j π₀ h1 h2 c1 c2 c3 c4 c5 c6
  have ma : ActsOnMarksAsRootsOfUnity x j ((ρ ∘ π) ·) := n2 n x m₀
  have P : IsHyperbolicProfinitePresentation a b x := ⟨gn, pr⟩
  obtain ⟨t, w0, w1, gl⟩ := sl p Y Z W Q E j π κ ρ u g n a b x P ma (n1 w₀)
  have := localConverse_totallyDisconnectedSpace u
  obtain ⟨k, G, g1, g2, g3, h, g4⟩ := (apply_pointGroup_of_AA u t lg g n a b x P (Ma_codRestrict (BxS W π t) (incl_mem_decompositionSubgroup u t) ma) ((Wg_subtype_iff κ (ρ ∘ π) (BxS W π t)).2 w0) fun o => (weightOne_comp_subtype_iff κ (ρ ∘ π) (BxS W π t)).2 (w1 o)).resolve_left
    fun fc => np (local_converse_at_point u t vp P ma ((Fc_subtype_iff κ (ρ ∘ π) (BxS W π t) _ _).1 fc)).2.2
  have kj := u.2.2.2.2.2.2.1
  have hκ := continuous_action_uncurry₂ c1 c2 kj
  have ck : ∀ e, Continuous (κ e) := fun e => hκ.comp (Continuous.prodMk_right e)
  have ck' : ∀ e, Continuous (κ e).symm := fun e => by simpa using ck e⁻¹
  have s := fun z => sg p Q _ g n a b x (Sum.elim G.c x) z p2 P
  have nd := fun N i f r => (h N _ r).2 ⟨i, f, rfl⟩
  have lo : ∀ N C, ClassFixedByOpenPart κ Set.univ N C → ClassFixedByOpenPart (κ.comp (BxS W π t).subtype) Set.univ N C := fun N C ⟨U, hU⟩ => (classFixedByOpenPart_comp_subtype_iff κ (BxS W π t) _ _).2 ⟨U, fun d l _ => hU d l trivial⟩
  obtain ⟨r1, r2, r3⟩ := pa p Q g n k a b x G p2 P g1 g2 g3
  have pf : ∀ e, PermutesFlagsUpToConj G (κ e) := fun e => r3 κ.range (by
    rintro _ ⟨e, rfl⟩
    refine ⟨ck e, fun c => (exists_map_mark_mem_cyc_conj ma c2 kj e c).imp fun _ m => mem_conjSubgroup_iff₁₂.2 (mem_procyclic_conj_iff₄.1 m), fun N i r => ?_⟩
    obtain ⟨m1, m2, m3⟩ := nd N i 1 r
    refine (h N _ r).1 ⟨Mx_map_mulAut r m1 _ (ck e) (ck' e), fun i f q => ?_, lo _ _ (classFixedByOpenPart_map r e (ck e) (gl N _ r m1 ((classFixedByOpenPart_comp_subtype_iff κ (BxS W π t) _ _).1 m3)))⟩
    obtain ⟨d, v⟩ := exists_map_mark_mem_cyc_conj ma c2 kj e⁻¹ i
    refine m2 i _ (maxCyclic_level_eq_of_le r.1 m1 ((s 1).1 _ _ _ r) (le_trans (fun z l => ?_) (Tc_map_le r _ (ck _) v f)))
    exact ⟨κ e z, q.le ⟨z, l, rfl⟩, by simp⟩) _ ⟨e, rfl⟩
  refine .inr ⟨k, G, g1, g2, g3, fun y _ y2 py => .trans (b := HasFiniteOrbitUnder κ Set.univ y) ?_ ⟨fun fo => ?_, fun ⟨i, f, m⟩ => finite_orbit_of_finite_cyclic_classes hκ G.y py fun e => ?_⟩,
    fun e c q => (show κ e = c from MulEquiv.ext fun z => c2 ((kj e z).trans (q z).symm)) ▸ pf e, fun v => ?_⟩
  · simp only [HasFiniteOrbitUnder, ← kj, Subgroup.mem_map_iff_mem c2, Set.mem_univ, forall_const]
  · obtain ⟨i | i, f, m⟩ := ((s y).2 (fun N i f r => i.rec (fun i => (nd N i f r).1) fun i => (s y).1 N i f r) py).2 fun N r => by
      by_cases l : Cyc y ⊓ N ≤ Op p N
      · exact ⟨.inl 0, 1, l.trans le_sup_right⟩
      obtain ⟨C, a1, a2, a3⟩ := exists_maxCyclic_classFixed_of_finiteOrbit c1 c2 kj P r fo l
      by_cases! q : ∀ i f, C ≠ CyclicTraceOnLevel p N f (x i)
      · obtain ⟨i, f, rfl⟩ := (h N C r).1 ⟨a1, q, lo _ _ a2⟩
        exact ⟨.inl i, f, a3⟩
      · obtain ⟨i, f, rfl⟩ := q
        exact ⟨.inr i, f, a3⟩
    · exact ⟨i, f, m⟩
    · exact (y2 ⟨i, f, mem_procyclic_conj_iff₄.2 (mem_conjSubgroup_iff₁₂.1 m)⟩).elim
  · obtain ⟨l, d, -, o⟩ := pf e (.inl (i, true))
    exact ⟨l, κ e f * d, mem_conjSubgroup_iff₁₂.2 (by simpa [mul_assoc] using (o _).1 (mem_conjSubgroup_iff₁₂.1 m))⟩
  · obtain ⟨k₀, f, cm⟩ := g4 v
    refine n3 _ _ (va p Y Z W Q E j π κ ρ u n _ G t v k₀ (g1.1 v).1 r1 (r2 v) pf f ?_)
    convert cm using 3
    exact ⟨fun ⟨e, m, o⟩ => ⟨⟨e, m⟩, o⟩, fun ⟨e, o⟩ => ⟨e, e.2, o⟩⟩
end ProPGrothendieck.MarkedSurfaceGroups
