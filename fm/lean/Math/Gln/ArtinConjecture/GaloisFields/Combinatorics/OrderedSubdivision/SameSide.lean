import Gln.ArtinConjecture.GaloisFields.Combinatorics.OrderedSubdivision.Enumerations

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

noncomputable section
namespace ArtinGaloisProofs.FanOrdering
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem carrier {Ω : Set E} {𝒜 : Set (Finset E)} (hF : SetFan Ω 𝒜) (hΩ : OpenCone Ω) {n : ℕ}
    {A A' : Finset E} (hA : A ∈ 𝒜) (hA' : A' ∈ 𝒜) {u u' : Fin n → E} (h : Enum A u) (h' : Enum A' u')
    {i i' : Fin n} (he : psum u i = psum u' i') : InitialFace u i = InitialFace u' i' ∧ i.val = i'.val := by
  have hm : InitialFace u i ∈ 𝒜 := hF.down A hA _ (Fs_sub h i) (Fs_nonempty u i)
  have hm' : InitialFace u' i' ∈ 𝒜 := hF.down A' hA' _ (Fs_sub h' i') (Fs_nonempty u' i')
  have hq := hF.uniq hΩ hm hm' (pos_Fs u h.inj i) (by rw [he]; exact pos_Fs u' h'.inj i')
  refine ⟨hq, ?_⟩
  have := congrArg Finset.card hq
  rw [card_Fs u h.inj, card_Fs u' h'.inj] at this
  omega

theorem interior_span_union [FiniteDimensional ℝ E] {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E)
    (C : Finset (Finset E)) (hC : ∀ A ∈ C, A.card < n) :
    interior (⋃ A ∈ C, (Submodule.span ℝ (↑A : Set E) : Set E)) = ∅ := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a C ha ih =>
    rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty
      (Submodule.closed_of_finiteDimensional _) (ih fun A hA => hC A (Finset.mem_insert_of_mem hA))]
    by_contra hne
    have htop := Submodule.eq_top_of_nonempty_interior' _ (Set.nonempty_iff_ne_empty.2 hne)
    have h1 := finrank_span_finset_le_card (R := ℝ) a
    rw [Set.finrank, htop, finrank_top, Module.finrank_eq_card_basis b0, Fintype.card_fin] at h1
    exact absurd (hC a (Finset.mem_insert_self a C)) (not_lt.2 h1)

theorem generic [FiniteDimensional ℝ E] {Ω : Set E} {𝒜 : Set (Finset E)} (hF : SetFan Ω 𝒜)
    (hΩ : OpenCone Ω) {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E) {x : E} (hx : x ∈ Ω) {W : Set E}
    (hW : IsOpen W) (hxW : x ∈ closure W) : ∃ A ∈ 𝒜, A.card = n ∧ MemClosedCone A x ∧ ∃ z ∈ W, Pos A z := by
  obtain ⟨N, hN, hfin⟩ := hF.locfin x hx
  set C := hfin.toFinset
  have hC : ∀ A, A ∈ C ↔ A ∈ 𝒜 ∧ ∃ y ∈ N, MemClosedCone A y := fun A => by simp [C]
  set T := ⋃ A ∈ C.filter (fun A => A.card = n ∧ ¬ MemClosedCone A x), {y | MemClosedCone A y}
  set L := ⋃ A ∈ C.filter (fun A => A.card < n), (Submodule.span ℝ (↑A : Set E) : Set E)
  have hTc : IsClosed T := by
    refine isClosed_biUnion_finset fun A hA => ?_
    obtain ⟨hAC, hcard, -⟩ := Finset.mem_filter.1 hA
    have hA𝒜 := ((hC A).1 hAC).1
    obtain ⟨u, hu⟩ := exists_enum hcard
    have hn : 0 < n := hcard ▸ (hF.ne A hA𝒜).card_pos
    exact cl_closed b0 hu (hu.li (hF.li A hA𝒜)) hn
  have hxT : x ∉ T := by
    intro hxT'
    obtain ⟨A, hA, hAx⟩ := Set.mem_iUnion₂.1 hxT'
    exact (Finset.mem_filter.1 hA).2.2 hAx
  have hLi : interior L = ∅ := interior_span_union b0 _ (fun A hA => (Finset.mem_filter.1 hA).2)
  set O := interior N ∩ Ω ∩ Tᶜ
  have hO : IsOpen O := (isOpen_interior.inter hΩ.1).inter hTc.isOpen_compl
  have hxO : x ∈ O := ⟨⟨mem_interior_iff_mem_nhds.2 hN, hx⟩, hxT⟩
  have hOW : (O ∩ W).Nonempty := mem_closure_iff.1 hxW O hO hxO
  have hz : ∃ z ∈ O ∩ W, z ∉ L := by
    by_contra hcon
    push Not at hcon
    have hsub : O ∩ W ⊆ interior L := interior_maximal hcon (hO.inter hW)
    rw [hLi] at hsub
    obtain ⟨z, hz⟩ := hOW
    exact hsub hz
  obtain ⟨z, ⟨⟨⟨hzN, hzΩ⟩, hzT⟩, hzW⟩, hzL⟩ := hz
  obtain ⟨A, ⟨hA, hzA⟩, -⟩ := hF.cover z hzΩ
  have hAC : A ∈ C := (hC A).2 ⟨hA, z, interior_subset hzN, hzA.cl⟩
  have hle := card_le b0 (hF.li A hA)
  have hcard : A.card = n := by
    by_contra hne
    exact hzL (Set.mem_iUnion₂.2 ⟨A, Finset.mem_filter.2 ⟨hAC, lt_of_le_of_ne hle hne⟩, cl_span hzA.cl⟩)
  have hclx : MemClosedCone A x := by
    by_contra hnx
    exact hzT (Set.mem_iUnion₂.2 ⟨A, Finset.mem_filter.2 ⟨hAC, hcard, hnx⟩, hzA.cl⟩)
  exact ⟨A, hA, hcard, hclx, z, hzW, hzA⟩

theorem same_side {Ω : Set E} {𝒜 : Set (Finset E)} (hF : SetFan Ω 𝒜) (hΩ : OpenCone Ω)
    {B A1 A2 : Finset E} {v1 v2 : E} (hA1 : A1 ∈ 𝒜) (hA2 : A2 ∈ 𝒜)
    (h1 : A1 = insert v1 B) (h2 : A2 = insert v2 B) (hv1 : v1 ∉ B) (hv2 : v2 ∉ B)
    (hspan : v2 ∈ Submodule.span ℝ (↑A1 : Set E))
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ∀ v ∈ B, ℓ v = 0) (hsg : 0 < ℓ v1 * ℓ v2) : A1 = A2 := by
  obtain ⟨α, -, hα⟩ := Submodule.mem_span_finset.1 hspan
  have hℓv2 : ℓ v2 = α v1 * ℓ v1 := by
    rw [← hα, map_sum, h1, Finset.sum_insert hv1,
      Finset.sum_eq_zero (fun v hv => by rw [map_smul, hℓ v hv, smul_zero])]
    simp [smul_eq_mul]
  have hα1 : 0 < α v1 := by
    rw [hℓv2] at hsg
    nlinarith [mul_self_nonneg (ℓ v1)]
  set M := ∑ v ∈ A1, |α v|
  have hM : 0 ≤ M := Finset.sum_nonneg fun v _ => abs_nonneg _
  set ε : ℝ := 1 / (M + 1)
  have hε : 0 < ε := by positivity
  have hεM : ε * M < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
    linarith
  set y := ∑ v ∈ B, v + ε • v2
  have hy2 : Pos A2 y := by
    refine ⟨fun v => if v = v2 then ε else 1, fun v _ => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hε
      · exact one_pos
    · rw [show y = ∑ v ∈ B, v + ε • v2 from rfl, h2, Finset.sum_insert hv2]
      dsimp only
      rw [if_pos rfl, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun v hv => by rw [if_neg (show v ≠ v2 from fun e => hv2 (e ▸ hv)), one_smul]
  have hy1 : Pos A1 y := by
    refine ⟨fun v => (if v = v1 then 0 else 1) + ε * α v, fun v hv => ?_, ?_⟩
    · have hle : |α v| ≤ M := Finset.single_le_sum (f := fun v => |α v|) (fun v _ => abs_nonneg _) hv
      dsimp only
      split_ifs with hvv
      · rw [hvv, zero_add]
        exact mul_pos hε hα1
      · nlinarith [mul_le_mul_of_nonneg_left hle hε.le, mul_le_mul_of_nonneg_left (neg_abs_le (α v)) hε.le]
    · rw [show y = ∑ v ∈ B, v + ε • v2 from rfl]
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, one_smul, mul_smul]
      rw [← Finset.smul_sum, hα, h1, Finset.sum_insert hv1, if_pos rfl, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun v hv => by rw [if_neg (show v ≠ v1 from fun e => hv1 (e ▸ hv))]
  exact hF.uniq hΩ hA1 hA2 hy1 hy2

end ArtinGaloisProofs.FanOrdering
