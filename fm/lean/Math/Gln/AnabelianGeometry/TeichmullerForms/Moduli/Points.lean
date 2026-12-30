import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Points.Components
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.CompactLevel
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Henselization
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.IntegralClosure
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.GenericCurve
open Transfer Points

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N : OpenNormalSubgroup P}
  {w w' : Point 𝒳.K} {z z' : Point 𝒳.F} {X Y : MarkedCurve g P}

theorem exists_liesOver (z : Point 𝒳.F) (_hg : 2 ≤ g) : ∃ w, 𝒳.LiesOver w z := by
  obtain ⟨w, rfl⟩ := Point.comap_surjective 𝒳.val z
  exact ⟨w, fun _ => .rfl⟩

variable (w) in
theorem exists_liesUnder : ∃ z, 𝒳.LiesOver w z := ⟨w.comap 𝒳.val, fun _ => .rfl⟩

private theorem eq_comap_val (h : 𝒳.LiesOver w z) : z = w.comap 𝒳.val := Point.ext (SetLike.ext h)

theorem LiesOver.value (h : 𝒳.LiesOver w z) (f : 𝒳.F) : w (𝒳.val f) = z f := by
  rw [eq_comap_val h, Point.value_comap]

variable (𝒳 N) in
private theorem image_levelField : (𝒳.levelField N).map 𝒳.val = 𝒳.moduliField N :=
  IntermediateField.map_comap_eq_self ((le_iSup 𝒳.moduliField N).trans 𝒳.fieldRange_val.ge)

theorem LocalModel.HasCentre.mem_ring_of_mem_moduliField {M : 𝒳.LocalModel N} {u} (h : M.HasCentre w u)
    (h' : M.HasCentre w' u) {f : 𝒳.K} (hf : f ∈ w.stalk ⊤ M.system) (hN : f ∈ 𝒳.moduliField N) : f ∈ w'.ring := by
  have : Algebra.Smooth Qbar M.embed.range := .of_equiv (AlgEquiv.ofInjective _ M.injective)
  have := Prym.isIntegrallyClosed_of_smooth Qbar M.embed.range
  have hs : M.system ⊆ M.embed.range := Set.insert_subset (one_mem _) (Set.range_comp_subset_range _ _)
  have ht : IsLinearSystem (.adjoin Qbar M.embed.range) M.system :=
    { M.isLinearSystem_system with subset := hs.trans (IntermediateField.subset_adjoin _ _) }
  have hc {w} (h : M.HasCentre w u) : w.InChart M.system 1 := ⟨.inl rfl, fun s hs' => by
    obtain ⟨a, rfl⟩ := hs hs'
    exact (div_one (M.embed a)).symm ▸ (h a).1⟩
  refine (Point.sameCentre_iff_stalk_subset ht).1 ⟨1, hc h, hc h', fun b hb => ?_⟩
    (Point.mem_stalk_of_mem ht hf (𝒳.moduliField_le N M.chart.isStable.pos _ _ M.presentation hN))
  obtain ⟨a, rfl⟩ : b ∈ M.embed.range := mem_of_isIntegral hb.1 <|
    Integral.of_le (mem_chart.1 hb).2 (Algebra.adjoin_le (by simpa using hs))
  exact (h a).2.trans (h' a).2.symm

variable (hg : 2 ≤ g)
include hg

theorem mem_interior_iff_specialization (h : 𝒳.LiesOver w z) :
    z ∈ 𝒳.interior ↔ ∃ X, Nonempty (𝒳.Specialization w X) := by
  refine ⟨fun ⟨N, M, w', t, h', ht, hb⟩ => ?_, fun H => ?_⟩
  · have := 𝒳.isGalois_over_moduliField N hg
    obtain ⟨σ, hσ⟩ := exists_conjugate (𝒳.moduliField N) (w := w') (w' := w) fun a ha => by
      obtain ⟨f, -, rfl⟩ := (image_levelField 𝒳 N).ge ha
      exact (h'.value f).trans (h.value f).symm
    exact (LocalModel.exists_specialization_iff hg (M := M.conjugate (mapsTo_restrictScalars hg σ)) (t := t)
      fun a => (hσ _ (ht a).1).imp_right (·.trans (ht a).2)).2 hb
  · obtain ⟨M, hM⟩ := 𝒳.exists_localModel (baseLevel P) w hg
    exact ⟨_, M, w, _, h, hM, (LocalModel.exists_specialization_iff hg hM).1 H⟩

theorem mem_interior_iff (h : 𝒳.LiesOver w z) {M : 𝒳.LocalModel N} {t} (ht : M.HasCentre w t) :
    z ∈ 𝒳.interior ↔ t M.boundary ≠ 0 :=
  (mem_interior_iff_specialization hg h).trans (LocalModel.exists_specialization_iff hg ht)

theorem IsCompactLevel.mapsTo_iff {Z t N'} (hZ : 𝒳.IsCompactLevel N Z t) (hN : N' ≤ N)
    (hZ' : Z ≤ 𝒳.levelField N') (h : 𝒳.LiesOver w z) (h' : 𝒳.LiesOver w' z') (r : 𝒳.Specialization w X)
    (r' : 𝒳.Specialization w' Y) : (X.toProCurve.level N').MapsTo (.id _) (Y.toProCurve.level N') ↔
      Point.SameCentre (𝒳.levelField N') t z z' := by
  obtain ⟨M₀, hM₀⟩ := 𝒳.exists_localModel N w hg
  obtain ⟨M, _, hM, hK⟩ := LocalModel.exists_isKummer hg hN hM₀
  have hs := (hM₀.stalk_eq_of_isKummer hM hK).trans (hZ.stalk_system hg hM₀)
  have ht := hZ.isLinearSystem.mono hZ'
  have hT := image_levelField 𝒳 N' ▸ Zariski.isLinearSystem_image 𝒳.val ht
  rw [eq_comap_val h, eq_comap_val h', Zariski.sameCentre_comap _ ht, image_levelField]
  refine ⟨fun H => (Point.sameCentre_iff_stalk_subset hT).2 fun f hf => ?_, fun H => ?_⟩
  · obtain ⟨σ, hσ, hw⟩ := r.exists_mapsTo hg r' H hM
    rw [← (𝒳.mapsTo_iff_fixes N' hg σ).1 hσ f (Point.mem_of_mem_stalk hf)]
    exact hM.mem_ring_of_mem_moduliField (w' := w'.comap σ.toAlgHom)
      (fun a => (hw a).imp_right (Point.value_comap _ _ _).trans) (hs.ge (Point.stalk_mono le_top hf))
      (Point.mem_of_mem_stalk hf)
  · have := 𝒳.isGalois_over_moduliField N' hg
    obtain ⟨σ, hσ⟩ := H.symm.exists_map hT
    replace hσ : Point.SameCentre ⊤ (𝒳.val '' t) w (w'.comap (σ.symm.restrictScalars Qbar).toAlgHom) := hσ.symm
    refine (r.mapsTo_iff_presentation hg hM).2 (r'.exists_presentation hg
      (M := M.conjugate (mapsTo_restrictScalars hg σ.symm)) (t := M.centre) fun a => ?_).2.nonempty
    have ha := hs.le (hM.embed_mem_stalk a)
    exact ⟨(Point.sameCentre_iff_stalk_subset hZ.isLinearSystem_top).1 hσ ha,
      ((hσ.value_eq hZ.isLinearSystem_top ha).trans (Point.value_comap _ _ _)).symm.trans (hM a).2⟩

variable [Rigidity.RiemannExistence] (hP : IsProSurfaceGroup p g P) {Z : IntermediateField Qbar 𝒳.F} {t : Set 𝒳.F}
include hP

theorem IsCompactLevel.isomorphic_iff (hZ : 𝒳.IsCompactLevel N Z t) (h : 𝒳.LiesOver w z)
    (h' : 𝒳.LiesOver w' z') (r : 𝒳.Specialization w X) (r' : 𝒳.Specialization w' Y) :
    X.Isomorphic Y ↔ Point.SameCentre ⊤ t z z' := by
  obtain ⟨S, hS⟩ := hZ.fg
  obtain ⟨N₀, h₀⟩ := 𝒳.exists_subset_levelField S
  have hle (N') : Z ≤ 𝒳.levelField (N' ⊓ N ⊓ N₀) :=
    hS ▸ IntermediateField.adjoin_le_iff.2 fun _ hf => 𝒳.moduliField_antitone inf_le_right (h₀ hf)
  have hN (N') : N' ⊓ N ⊓ N₀ ≤ N' := inf_le_of_left_le inf_le_left
  have H (N') := hZ.mapsTo_iff hg (inf_le_of_left_le inf_le_right) (hle N') h h' r r'
  refine (MarkedCurve.toProCurve_induces.symm.trans (ProCurve.induces_refl_iff hP hg)).trans
    ⟨fun hX => (Point.sameCentre_iff_stalk_subset (hZ.isLinearSystem.mono le_top)).2 fun f hf => ?_,
      fun hz N' => ProCurve.mapsTo_of_le (hN N') ((H N').2 (hz.mono le_top))⟩
  obtain ⟨N', hf'⟩ := 𝒳.exists_subset_levelField {f}
  have ht := hZ.isLinearSystem.mono (hle N')
  exact (Point.sameCentre_iff_stalk_subset ht).1 ((H N').1 (hX _))
    (Point.mem_stalk_of_mem ht hf (𝒳.moduliField_antitone (hN N') (hf' (Finset.mem_singleton_self f))))

omit [Fact p.Prime] in
theorem IsCompactLevel.exists_induces_iff {N'} (hZ : 𝒳.IsCompactLevel N Z t) (hN : N' ≤ N)
    (hZ' : Z ≤ 𝒳.levelField N') (h : 𝒳.LiesOver w z) (h' : 𝒳.LiesOver w' z') (r : 𝒳.Specialization w X)
    (r' : 𝒳.Specialization w' Y) : (∃ e α, X.Induces Y e α (.refl Qbar) ∧ ∀ γ, γ⁻¹ * α γ ∈ N') ↔
      Point.SameCentre (𝒳.levelField N') t z z' := by
  refine .trans ?_ ((ProCurve.mapsTo_iff (σ := .refl Qbar) hP).symm.trans (hZ.mapsTo_iff hg hN hZ' h h' r r'))
  simp only [MarkedCurve.toProCurve_induces, ← exists_and_right]
  exact exists_comm

variable (𝒳) in
theorem exists_finset_equivalent (hZ : 𝒳.IsCompactLevel N Z t) : ∃ S : Finset 𝒳.F, (S : Set 𝒳.F) ⊆ Z ∧
    ∀ X₀ : Subfield 𝒳.F, (S : Set 𝒳.F) ⊆ X₀ → ∀ w w' z z' X Y, 𝒳.LiesOver w z → 𝒳.LiesOver w' z' →
      𝒳.Specialization w X → 𝒳.Specialization w' Y → Point.Equivalent X₀ ⊤ t z z' → X.Equivalent Y := by
  obtain ⟨S, hS, hα⟩ := 𝒳.exists_finset_induces N hg hP
  refine ⟨(S.finite_toSet.union hZ.isLinearSystem.finite).toFinset, ?_⟩
  simp only [Set.Finite.coe_toFinset, Set.union_subset_iff]
  refine ⟨⟨hS.trans hZ.le, hZ.isLinearSystem.subset⟩, fun X₀ h₀ w w' z z' X Y h h' r r' ⟨s, hs⟩ => ⟨s, fun τ hτ => ?_⟩⟩
  obtain ⟨σ, hσ, hz, hz'⟩ := hs τ hτ
  obtain ⟨ρ, hρ⟩ := 𝒳.exists_extension hg σ.toRingEquiv
  obtain ⟨α, hα, -⟩ := hα ρ fun f hf => (hρ f).trans (congrArg _ (σ.commutes ⟨f, h₀.1 hf⟩))
  have H {w z X} (h : 𝒳.LiesOver w z) (r : 𝒳.Specialization w X) (hz : z.IsFixedBy ⊤ t σ) : ∃ e, X.Induces X e α τ := by
    obtain ⟨X', e, he⟩ := X.exists_twist α τ
    obtain ⟨r'⟩ := r.nonempty_of_induces (v := w.map ρ) hα (fun c => by simpa [hσ] using hρ (algebraMap Qbar _ c))
      (by simp) he
    have h' : 𝒳.LiesOver (w.map ρ) (z.map σ.toRingEquiv) := σ.toRingEquiv.surjective.forall.2 fun f => by
      simpa only [← hρ, Point.mem_map, RingEquiv.symm_apply_apply] using h f
    obtain ⟨e', he'⟩ := (hZ.isomorphic_iff hg hP h' h r' r).2 <| (Point.isFixedBy_iff (σ := σ.toRingEquiv)
      (hZ.isLinearSystem.mono le_top) (fun f hf => σ.commutes ⟨f, h₀.2 hf⟩) fun _ => .rfl).1 hz
    exact ⟨_, he.trans he'⟩
  exact ⟨α, exists_and_exists_comm.1 ⟨H h r hz, H h' r' hz'⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli.GenericCurve
