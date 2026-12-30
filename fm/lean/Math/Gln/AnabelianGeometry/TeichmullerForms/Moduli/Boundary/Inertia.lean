import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary.Equations
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Statement
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Inertia

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Transfer Zariski Boundary GenericCurve

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N N' : OpenNormalSubgroup P}
  {X X' : IntermediateField Qbar 𝒳.F} {t t' : Set 𝒳.F} {z : Point 𝒳.F} {w : Point 𝒳.K} {M : 𝒳.LocalModel N}

namespace Boundary

theorem centre_node (l) : M.centre (M.coordinate (M.node l)) = 0 := by
  rw [M.coordinate_node, ← AlgHom.comp_apply, M.centre_restrict, M.chart.centre_parameter]

theorem mem_interior_iff_isEmpty (hg : 2 ≤ g) (h : M.HasCentre w M.centre) :
    w.comap 𝒳.val ∈ 𝒳.interior ↔ IsEmpty (Fin M.chart.nodes) := by
  simp only [comap_mem_interior hg h, Slice.boundary, map_prod, Finset.prod_ne_zero_iff, centre_node, isEmpty_iff]
  simp

theorem exists_rotation {M' : 𝒳.LocalModel N'} {u r} (h : M.HasCentre w M.centre) (h' : M'.HasCentre w u)
    (hr : M.IsKummer M' r) {ζ : Fin (3 * g - 3) → Qbar} (hζ : ∀ i, ζ i ^ r i = 1) : ∃ τ : 𝒳.K →ₐ[Qbar] 𝒳.K,
      (∀ i, τ (M'.embed (M'.coordinate i)) = ζ i • M'.embed (M'.coordinate i)) ∧
      Point.SameCentre ⊤ M'.system w (w.comap τ) := by
  let y i := ζ i • M'.embed (M'.coordinate i)
  have : Algebra.IsAlgebraic (Algebra.adjoin Qbar (Set.range y)) 𝒳.K :=
    M.isTranscendenceBasis.isAlgebraic_iff.2 fun i => by
      simpa [y, smul_pow, hζ, hr.pow_eq] using
        isAlgebraic_algebraMap (A := 𝒳.K) ((⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin Qbar (Set.range y)) ^ r i)
  refine exists_substitution M'.isTranscendenceBasis
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Qbar y M.isTranscendenceBasis.cardinalMk_eq_trdeg.le).1
    (fun _ => (h' _).1) (fun _ => w.smul_mem _ (h' _).1) fun i => ?_
  by_cases hi : i ∈ Set.range M.node
  · obtain ⟨l, rfl⟩ := hi
    have := (h _).2.trans (centre_node l)
    rw [← hr.pow_eq, w.value_pow] at this
    simp [y, eq_zero_of_pow_eq_zero this]
  · simp [y, show ζ i = 1 by simpa [hr.eq_one i hi] using hζ i]

end Boundary

namespace GenericCurve.IsCompactLevel
variable [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) (hX : 𝒳.IsCompactLevel N X t)
include hg hP hX

set_option linter.unusedSectionVars false in
theorem stalk_eq (hX' : 𝒳.IsCompactLevel N' X' t') (hN : N' ≤ N) (h : X ≤ X') (z : Point 𝒳.F) :
    z.stalk X' t' = z.stalk X' t := by
  obtain ⟨w, rfl⟩ := Point.comap_surjective 𝒳.val z
  ext f
  rw [mem_stalk_comap _ hX'.isLinearSystem, mem_stalk_comap _ (hX.isLinearSystem.mono h), hX.stalk_top_eq hg hX' hN]

theorem isOpen (hz : z ∈ 𝒳.interior) : ∃ s, z.InChart t s ∧ ∃ h ∈ chart X t s, z h ≠ 0 ∧
    ∀ z' : Point 𝒳.F, z'.InChart t s → z' h ≠ 0 → z' ∈ 𝒳.interior := by
  obtain ⟨s, hs⟩ := hX.isLinearSystem.exists_inChart z
  obtain ⟨w, rfl⟩ := Point.comap_surjective 𝒳.val z
  refine ⟨s, hs, ?_⟩
  simpa [(Point.comap_surjective 𝒳.val).forall] using
    exists_principal hX.isLinearSystem hs (eventually_mem_interior hg hX hP hz)

set_option linter.unusedSectionVars false in
theorem free (hz : z ∈ 𝒳.interior) (σ : 𝒳.F ≃ₐ[X] 𝒳.F) (h : z.IsFixedBy ⊤ t σ) : σ = 1 := by
  obtain ⟨w, rfl⟩ := Point.comap_surjective 𝒳.val z
  have ht := hX.isLinearSystem.mono le_top
  have hT := hX.isLinearSystem_top
  obtain ⟨τ, hτ, same⟩ : ∃ τ : 𝒳.K →ₐ[Qbar] 𝒳.K, (∀ f, τ (𝒳.val f) = 𝒳.val (σ.symm f)) ∧
      Point.SameCentre ⊤ (𝒳.val '' t) w (w.comap τ) := by
    obtain ⟨τ, hτ⟩ : ∃ τ : 𝒳.K →ₐ[Qbar] 𝒳.K, ∀ f, τ (𝒳.val f) = 𝒳.val (σ.symm f) := by
      obtain ⟨τ, hτ⟩ := 𝒳.exists_extension hg (σ.symm.restrictScalars Qbar).toRingEquiv
      exact ⟨⟨τ.toRingHom, fun c => 𝒳.val.commutes c ▸ (hτ _).trans
        (congrArg _ ((σ.symm.restrictScalars Qbar).commutes c))⟩, hτ⟩
    have := hX.isGalois_map hg
    have := isGalois_of_le (IntermediateField.map_mono 𝒳.val (le_top (a := X)))
    refine (exists_sameCentre_comap τ (isLinearSystem_image _ ht) ((sameCentre_comap _ ht).1 ?_)).imp fun τ' =>
      And.imp_left fun h f => (h _ ⟨f, trivial, rfl⟩).trans (hτ f)
    convert ((Point.isFixedBy_iff (σ := σ.toRingEquiv) ht (fun s hs => σ.commutes ⟨s, hX.isLinearSystem.subset hs⟩)
      fun _ => .rfl).1 h).symm using 1
    ext f
    exact iff_of_eq congr($(hτ f) ∈ w.ring)
  refine inv_eq_one.1 (AlgEquiv.ext fun f => 𝒳.val.injective ((hτ f).symm.trans ?_))
  obtain ⟨N', hf⟩ := 𝒳.exists_subset_levelField {f}
  obtain ⟨M, hM⟩ := 𝒳.exists_localModel N w hg
  obtain ⟨M', r, hM', hr⟩ := M.exists_isKummer hg (inf_le_left (b := N')) hM
  have := (mem_interior_iff_isEmpty hg hM).1 hz
  have refl : Point.SameCentre ⊤ (𝒳.val '' t) w (w.comap (.id _ _)) := .refl hT w
  have fix := (hX.apply_val_eq_iff hg hM same refl).1 fun f hf => (hτ f).trans (congrArg _ (σ.symm.commutes ⟨f, hf⟩))
  have fix := (M'.apply_embed_eq_iff hT (hX.stalk_system hg hM ▸ hM.stalk_eq_of_isKummer hM' hr ▸ hM'.embed_mem_stalk)
    same refl).2 fun i => by simpa [← hr.pow_eq, hr.eq_one i (by simp)] using fix i
  exact RingHom.eqOn_field_closure (f := τ.toRingHom) (g := .id _)
    (.union (Set.forall_mem_range.2 τ.commutes) (Set.forall_mem_range.2 fix))
    (𝒳.moduliField_le _ M'.chart.isStable.pos M'.cover M'.embed M'.presentation
      (𝒳.moduliField_antitone inf_le_right (hf (Finset.mem_singleton_self f))))

theorem ramified (h𝒳 : 𝒳.HasPrymLevels p) (hz : z ∉ 𝒳.interior) :
    {σ : 𝒳.F ≃ₐ[X] 𝒳.F | z.IsFixedBy ⊤ t σ}.Infinite := by
  intro fin
  obtain ⟨w, hw⟩ := Point.comap_surjective 𝒳.val z
  have hT := hX.isLinearSystem_top
  obtain ⟨M, hM⟩ := 𝒳.exists_localModel N w hg
  obtain ⟨l⟩ := not_isEmpty_iff.1 (mt (mem_interior_iff_isEmpty hg hM).2 (by subst hw; exact hz))
  obtain ⟨N₀, large⟩ := h𝒳.index (M.chart.index l * fin.toFinset.card + 1)
  obtain ⟨N', hN, B, hB⟩ := h𝒳.exists_periodMap (N ⊓ N₀)
  obtain ⟨hN, hN₀⟩ := le_inf_iff.1 hN
  obtain ⟨M', r, hM', hr⟩ := M.exists_isKummer hg hN hM
  have : NeZero (r (M.node l)) := ⟨hr.ne_zero _⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (r (M.node l))
  have root (j : ℕ) i : (if i = M.node l then ζ ^ j else 1) ^ r i = 1 := by
    split_ifs with h <;> simp [h, pow_right_comm ζ j, hζ.1]
  choose τ hτ same using fun j => exists_rotation hM hM' hr (root j)
  simp only [Point.sameCentre_iff_stalk_subset M'.isLinearSystem_system, hB.stalk_system hg hM'] at same
  have sameB j := (Point.sameCentre_iff_stalk_subset hB.isLinearSystem_top).2 (same j)
  have sameX j := (Point.sameCentre_iff_stalk_subset hT).2 (hX.stalk_top_eq hg hB hN w ▸ same j)
  have key j : ∃ σ : 𝒳.F ≃ₐ[X] 𝒳.F, ∀ f, 𝒳.val (σ f) = τ j (𝒳.val f) := by
    have fix := (hX.apply_val_eq_iff (τ' := .id _ _) hg hM (sameX j) (.refl hT w)).2 fun i => by
      simp only [← hr.pow_eq, map_pow, hτ, smul_pow, root, one_smul, AlgHom.id_apply]
    have := 𝒳.isGalois N hg hP hX.le
    let := 𝒳.val.toRingHom.toAlgebra
    let τ' : 𝒳.K →ₐ[X] 𝒳.K := ⟨(τ j).toRingHom, fun f => fix f f.2⟩
    exact ⟨τ'.restrictNormal' 𝒳.F, τ'.restrictNormal_commutes 𝒳.F⟩
  choose σ hσ using key
  obtain ⟨l', hl⟩ := hr.index_eq l
  refine (Nat.lt_of_mul_lt_mul_left (hl ▸ large N' hN₀ M' l')).not_ge
    (Finset.le_card_of_inj_on_range σ (fun j _ => fin.mem_toFinset.2 fun s hs f hf h0 => ?_) fun i hi j hj h => ?_)
  · subst hw
    have := (sameX j).value_eq hT ((mem_stalk_comap _ (hX.isLinearSystem.mono le_top)).1 (hs.mem_stalk hf)).2
    simpa [hσ, this] using h0
  · have := (hB.apply_val_eq_iff hg hM' (sameB i) (sameB j)).1 (fun f _ => by rw [← hσ, h, hσ]) (M.node l)
    rw [hτ, hτ, if_pos rfl, if_pos rfl] at this
    exact hζ.pow_inj hi hj (smul_left_injective _ (coordinate_ne_zero M' _) this)

end GenericCurve.IsCompactLevel
end MainClauses.AnabelianReciprocity.Forms.Moduli
