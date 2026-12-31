import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Rank

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GM Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem mem_cyc_iff_coe_mem_cyc₂ {V : Subgroup F} (a b : V) : a ∈ Cyc b ↔ (a : F) ∈ Cyc (b : F) := by
  have h1 : a ∈ Cyc b ↔ a ∈ closure ((Subgroup.zpowers b : Subgroup V) : Set V) := Iff.rfl
  have h2 : (a : F) ∈ Cyc (b : F) ↔ (a : F) ∈ closure ((Subgroup.zpowers (b : F) : Subgroup F) : Set F) := Iff.rfl
  have h3 : (Subtype.val : V → F) '' ((Subgroup.zpowers b : Subgroup V) : Set V) =
      ((Subgroup.zpowers (b : F) : Subgroup F) : Set F) := by
    ext z
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k, rfl⟩, rfl⟩
  rw [h1, h2, ← h3]
  exact closure_subtype

theorem cyc_map_eq_cyc_conj_of_maximal (φ : F ≃* F) (hφ : Continuous φ) (hψ : Continuous φ.symm) {c c0 t : F} (hc : c ∈ Cyc c0)
    (hm : ∀ a : F, c ∈ Cyc a → Cyc a ≤ Cyc c0) (h : Cyc (φ c) = Cyc (t * c * t⁻¹)) :
    Cyc (φ c0) = Cyc (t * c0 * t⁻¹) := by
  have h1 : t * c * t⁻¹ ∈ Cyc (φ c0) := by
    have : φ c ∈ Cyc (φ c0) := (CoordinateOnTheLine.mem_cyc_map_iff_symm_mem_cyc φ hφ hψ _ _).2 (by simpa using hc)
    exact CoordinateOnTheLine.cyc_le_cyc_of_mem₃ this (h ▸ CoordinateOnTheLine.self_mem_cyc₅ _)
  have h2 : φ c ∈ Cyc (t * c0 * t⁻¹) :=
    CoordinateOnTheLine.cyc_le_cyc_of_mem₃ (cyc_conj_mem t hc) (h ▸ CoordinateOnTheLine.self_mem_cyc₅ _)
  apply le_antisymm
  · have h3 : c ∈ Cyc (t⁻¹ * φ c0 * t) := by simpa [mul_assoc] using cyc_conj_mem t⁻¹ h1
    exact CoordinateOnTheLine.cyc_le_cyc_of_mem₃ ((CoordinateOnTheLine.mem_cyc_conj_iff₃ _ _ _).2 (hm _ h3 (CoordinateOnTheLine.self_mem_cyc₅ _)))
  · have h3 : c ∈ Cyc (φ.symm (t * c0 * t⁻¹)) :=
      (CoordinateOnTheLine.mem_cyc_map_iff_symm_mem_cyc φ.symm hψ (by simpa using hφ) _ _).2 (by simpa using h2)
    exact CoordinateOnTheLine.cyc_le_cyc_of_mem₃ ((CoordinateOnTheLine.mem_cyc_map_iff_symm_mem_cyc φ hφ hψ _ _).2 (hm _ h3 (CoordinateOnTheLine.self_mem_cyc₅ _)))

theorem freeSys_top_of_freeSys {V : Subgroup F} {h : ℕ} {a : Fin h → V} (ha : FreeSys p V h a) :
    FreeSys p (⊤ : Subgroup V) h fun i => ⟨a i, Subgroup.mem_top _⟩ := by
  intro P _ _ hP v
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := ha P hP v
  refine ⟨t.comp (⊤ : Subgroup V).subtype, ⟨t1.comp_continuous continuous_subtype_val, t2⟩, fun s hs => ?_⟩
  have hc : Continuous (Subgroup.topEquiv (G := V)).symm := continuous_id.subtype_mk _
  rw [← t3 (s.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom) ⟨hs.1.comp_continuous hc, hs.2⟩]
  rfl
end

theorem euler_char_le_index_mul_of_markSys (X : Ctx p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) {g m : ℕ} {α β : Fin g → V}
    {y : Fin (m + 1) → V} (hM : MarkSys p α β y) :
    2 * (g : ℤ) - 2 + (m + 1 : ℕ) ≤ V.index * (2 * (X.g : ℤ) - 2 + X.n) := by
  obtain ⟨H0, F, ρ, g0, n, α0, β0, x, hyp, w01, good⟩ := X
  obtain ⟨m0, rfl⟩ : ∃ m0, n = m0 + 1 := ⟨n - 1, by have := hyp.2.1.1; omega⟩
  obtain ⟨k, a, ha, hk⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p hyp.1.2.2.1 _ (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.iso0_free p hyp.2.1) V hV
  have h1 := CurveSurfaceGroup.as_rank_eq (freeSys_top_of_freeSys ha) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.iso0_free p hM)
  subst h1
  have h2 : ((g + g + m + V.index : ℕ) : ℤ) = ((1 + V.index * (g0 + g0 + m0) : ℕ) : ℤ) := by rw [hk]
  change _ ≤ (V.index : ℤ) * (2 * (g0 : ℤ) - 2 + (m0 + 1 : ℕ))
  push_cast at h2 ⊢
  linarith

theorem exists_open_normal_stable_le {X : Ctx p} (A : Arith X) (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) :
    ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V.Normal ∧ V ≤ N ∧ ∀ σ : A.G1, ∀ v ∈ V, A.ρ1 σ v ∈ V := by
  obtain ⟨N0, h0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hN N.one_mem
  have : CompactSpace A.G1 := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ A.G1_open).isCompact
  let V : Subgroup X.F := ⨅ σ : A.G1, N0.toSubgroup.comap (A.ρ1 σ).toMonoidHom
  have hV : ∀ v, v ∈ V ↔ ∀ σ : A.G1, A.ρ1 σ v ∈ N0.toSubgroup := fun v => Subgroup.mem_iInf
  refine ⟨V, isOpen_iff_mem_nhds.2 fun v hv => ?_, ⟨fun v hv t => (hV _).2 fun σ => ?_⟩,
    fun v hv => h0 (show v ∈ N0.toSubgroup by simpa only [map_one, MulAut.one_apply] using (hV v).1 hv 1),
    fun σ v hv => (hV _).2 fun τ => ?_⟩
  · have := (isCompact_univ (X := A.G1)).eventually_forall_of_forall_eventually (x₀ := v)
      (P := fun (w : X.F) (σ : A.G1) => A.ρ1 σ w ∈ N0.toSubgroup) fun σ _ =>
        (A.cont.comp continuous_swap).continuousAt.preimage_mem_nhds (N0.isOpen'.mem_nhds ((hV v).1 hv σ))
    exact this.mono fun w hw => (hV w).2 fun σ => hw σ trivial
  · rw [map_mul, map_mul, map_inv]
    exact N0.isNormal'.conj_mem _ ((hV v).1 hv σ) _
  · rw [← MulAut.mul_apply, ← map_mul]
    exact (hV v).1 hv _

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup
