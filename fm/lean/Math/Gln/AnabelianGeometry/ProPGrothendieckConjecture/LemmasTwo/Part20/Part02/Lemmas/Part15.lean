import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
section
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups GraphFlag)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : ℕ} {G : CuspidalGraphOfGroups Y.Q k 0} {x : Fin 0 → Y.Q}
theorem mem_cusp_of_conj_mem_flag_group (st : G.Str p x) (b : GraphFlag k 0) {g z : Y.Q} (hg : g ∈ G.D (G.vx b)) (hz : z ∈ G.D (G.vx b)) (m : g * z * g⁻¹ ∈ Cyc (G.y b)) : (⟨z, hz⟩ : G.D (G.vx b)) ∈ Cusp (G.z (G.vx b)) := by
  have : CompactSpace (G.D (G.vx b)) := isCompact_iff_compactSpace.1 (st.1 _).1.isCompact
  obtain ⟨d, hd, e⟩ := (st.1 (G.vx b)).2.2 ((G.ev (G.vx b)).symm ⟨b, rfl⟩)
  rw [Equiv.apply_symm_apply] at e
  have m1 := conj_mem_cyc_conj₂ d m
  rw [← e] at m1
  obtain ⟨h, m2⟩ := mem_cyc_subtype_of_compact m1
  refine ⟨(G.ev (G.vx b)).symm ⟨b, rfl⟩, (⟨d * g, mul_mem hd hg⟩ : G.D (G.vx b))⁻¹, ?_⟩
  have m3 := conj_mem_cyc_conj₂ (⟨d * g, mul_mem hd hg⟩ : G.D (G.vx b))⁻¹ m2
  convert m3 using 1
  ext
  simp [mul_assoc]
theorem edge_element_eq_one_or_mem_cusp (st : G.Str p x) (rg : G.Rig) (v) {z : Y.Q} (hz : z ∈ G.D v) (e : inConjugateEdgeGroup G z) : z = 1 ∨ (⟨z, hz⟩ : G.D v) ∈ Cusp (G.z v) := by
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨i, g, m⟩ := e
  have n' : g * z * g⁻¹ ≠ 1 := fun o => n (by simpa using o)
  obtain ⟨rfl, hg⟩ | ⟨rfl, hg⟩ := rg.2.1 i v g _ n' m (by simpa [mul_assoc] using hz)
  · exact mem_cusp_of_conj_mem_flag_group st (Sum.inl (i, true)) hg hz m
  · have m1 := conj_mem_cyc_conj₂ (G.t i)⁻¹ m
    have e1 : (G.t i)⁻¹ * G.c i * (G.t i)⁻¹⁻¹ = (G.y (Sum.inl (i, false)))⁻¹ := by
      have : G.c i = (G.t i * G.y (Sum.inl (i, false)) * (G.t i)⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right (st.2.1 i)
      rw [this]
      group
    rw [e1, cyc_inv_eq_cyc] at m1
    refine mem_cusp_of_conj_mem_flag_group st (Sum.inl (i, false)) hg hz ?_
    convert m1 using 1
    group
theorem exists_commutator_not_mem_at_vertex (dl : DPl) (st : G.Str p x) (rg : G.Rig) (v) : ∃ W : OpenSubgroup Y.Q, ∀ O ≤ W, ∃ U : OpenSubgroup Y.Q, (∀ z ∈ O, z ∈ G.D v → inConjugateEdgeGroup G z → z ∈ U) ∧
    (∀ a ∈ O, a ∈ G.D v → ∀ z ∈ O, z ∈ G.D v → z ∈ U → a * z * a⁻¹ ∈ U) ∧ ∃ a ∈ O, ∃ b ∈ O, a ∈ G.D v ∧ b ∈ G.D v ∧ a * b * a⁻¹ * b⁻¹ ∉ U := by
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 (st.1 v).1.isCompact
  obtain ⟨N, hN⟩ := dl p (G.D v) _ _ (G.α v) (G.β v) (G.z v) Y.odd (st.1 v).2.1 (proP_subgroup_of_index_pow Y.pro _)
  obtain ⟨W, hW⟩ := exists_openSubgroup_cutting_out _ N
  refine ⟨W, fun O hO => ?_⟩
  obtain ⟨M, m1, m2, a, ha, b, hb, nab⟩ := hN (O.comap (G.D v).subtype continuous_subtype_val) fun z hz => (hW z).1 (hO hz)
  obtain ⟨U, hU⟩ := exists_openSubgroup_cutting_out _ M
  refine ⟨U, fun z zO zD e => ?_, fun a aO aD z zO zD zU => ?_, a, ha, b, hb, a.2, b.2, fun o => nab ((hU _).1 o)⟩
  · obtain rfl | c := edge_element_eq_one_or_mem_cusp st rg v zD e
    · exact U.one_mem
    · exact (hU ⟨z, zD⟩).2 (m1 _ zO c)
  · exact (hU (⟨a, aD⟩ * ⟨z, zD⟩ * ⟨a, aD⟩⁻¹)).2 (m2 _ aO _ zO ((hU ⟨z, zD⟩).1 zU))
end
theorem marked_group_row_of_levels (dl : DPl) : DPq := by
  intro p _ Y k G _ gd rg
  choose W hW using exists_commutator_not_mem_at_vertex dl gd.1 rg
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ⋂ v, (W v : Set Y.Q)) (isOpen_iInter_of_finite fun v => (W v).isOpen') (Set.mem_iInter.2 fun v => (W v).one_mem)
  refine ⟨H.toOpenSubgroup, fun O hO A hA => ?_⟩
  obtain ⟨v, g, rfl⟩ := hA
  have cg : ∀ g : Y.Q, Continuous (MulAut.conj g).toMonoidHom := fun g => (continuous_const.mul continuous_id).mul continuous_const
  have key : ∀ z, g⁻¹ * (g * z * g⁻¹) * g⁻¹⁻¹ = z := fun z => by group
  obtain ⟨U, u1, u2, a, aO, b, bO, aD, bD, nab⟩ := hW v (O.comap _ (cg g)) fun z hz => Set.mem_iInter.1 (hH (by
    have := H.isNormal'.conj_mem _ (hO hz) g⁻¹
    exact (key z) ▸ this)) v
  refine ⟨U.comap _ (cg g⁻¹), ?_, ?_, g * a * g⁻¹, ⟨aO, a, aD, rfl⟩, g * b * g⁻¹, ⟨bO, b, bD, rfl⟩, fun o => nab ?_⟩
  · rintro _ ⟨zO, z, zD, rfl⟩ ⟨i, f, m⟩
    change g⁻¹ * (g * z * g⁻¹) * g⁻¹⁻¹ ∈ U
    rw [key]
    refine u1 z zO zD ⟨i, f * g, ?_⟩
    convert m using 1
    change _ = f * (g * z * g⁻¹) * f⁻¹
    group
  · rintro _ ⟨aO, a, aD, rfl⟩ _ ⟨zO, z, zD, rfl⟩ zU
    change g⁻¹ * (g * z * g⁻¹) * g⁻¹⁻¹ ∈ U at zU
    rw [key] at zU
    change g⁻¹ * (g * a * g⁻¹ * (g * z * g⁻¹) * (g * a * g⁻¹)⁻¹) * g⁻¹⁻¹ ∈ U
    have : g⁻¹ * (g * a * g⁻¹ * (g * z * g⁻¹) * (g * a * g⁻¹)⁻¹) * g⁻¹⁻¹ = a * z * a⁻¹ := by group
    rw [this]
    exact u2 a aO aD z zO zD zU
  · change g⁻¹ * (g * a * g⁻¹ * (g * b * g⁻¹) * (g * a * g⁻¹)⁻¹ * (g * b * g⁻¹)⁻¹) * g⁻¹⁻¹ ∈ U at o
    have : g⁻¹ * (g * a * g⁻¹ * (g * b * g⁻¹) * (g * a * g⁻¹)⁻¹ * (g * b * g⁻¹)⁻¹) * g⁻¹⁻¹ = a * b * a⁻¹ * b⁻¹ := by group
    rwa [this] at o
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
