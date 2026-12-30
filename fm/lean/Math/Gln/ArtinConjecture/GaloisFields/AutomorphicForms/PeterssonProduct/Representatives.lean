import Mathlib
set_option autoImplicit false
open MeasureTheory Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.PeriodUnfolding

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem exists_sec (T : Subgroup G) [Countable T] [DiscreteTopology T] :
    ∃ S : Set G, MeasurableSet S ∧ ∀ y, ∃! t : T, t.1 * y ∈ S := by
  obtain ⟨U, hUo, hU⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set T))
  have hU1 : (1 : G) ∈ U := by
    have h : (1 : T) ∈ (Subtype.val ⁻¹' U : Set T) := by rw [hU]; rfl
    exact h
  obtain ⟨V, hVo, hV1, hV⟩ := exists_open_nhds_one_split (hUo.mem_nhds hU1)
  let W : Set G := V ∩ V⁻¹
  have hWo : IsOpen W := hVo.inter hVo.inv
  have hW1 : (1 : G) ∈ W := ⟨hV1, by simpa using hV1⟩
  let d : ℕ → G := TopologicalSpace.denseSeq G
  let O : ℕ → Set G := fun n => {y | y * (d n)⁻¹ ∈ W}
  have hOo : ∀ n, IsOpen (O n) := fun n => hWo.preimage (continuous_mul_const _)
  have hcov : ∀ y, ∃ n, y ∈ O n := by
    intro y
    have ho : IsOpen {z : G | y * z⁻¹ ∈ W} := hWo.preimage (continuous_const.mul continuous_inv)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq G).exists_mem_open ho ⟨y, by simpa using hW1⟩
    exact ⟨n, hn⟩
  have hsep : ∀ (n : ℕ) (t : T) (y : G), y ∈ O n → t.1 * y ∈ O n → t = 1 := by
    intro n t y hy hty
    have h := hV _ hty.1 _ hy.2
    have h' : t.1 ∈ U := by
      convert h using 1
      group
    have h'' : t ∈ (Subtype.val ⁻¹' U : Set T) := h'
    rw [hU] at h''
    exact h''
  let Sn : ℕ → Set G := fun n => O n ∩ ⋂ m : Fin n, ⋂ t : T, ((fun y => t.1 * y) ⁻¹' O m)ᶜ
  refine ⟨⋃ n, Sn n, MeasurableSet.iUnion fun n => (hOo n).measurableSet.inter
    (MeasurableSet.iInter fun m => MeasurableSet.iInter fun t =>
      ((hOo m).preimage (continuous_const_mul _)).measurableSet.compl), fun y => ?_⟩
  have hex : ∃ n, ∃ t : T, t.1 * y ∈ O n := by
    obtain ⟨n, hn⟩ := hcov y; exact ⟨n, 1, by simpa using hn⟩
  obtain ⟨t₀, ht₀⟩ := Nat.find_spec hex
  refine ⟨t₀, Set.mem_iUnion.2 ⟨Nat.find hex, ht₀, Set.mem_iInter₂.2 fun m t ht => ?_⟩, ?_⟩
  · exact Nat.find_min hex m.2 ⟨t * t₀, by simpa [mul_assoc] using ht⟩
  · intro t ht
    obtain ⟨n, hn, hmin⟩ := Set.mem_iUnion.1 ht
    have hn' : Nat.find hex = n := by
      refine le_antisymm (Nat.find_min' hex ⟨t, hn⟩) (not_lt.1 fun hlt => ?_)
      refine Set.mem_iInter₂.1 hmin ⟨Nat.find hex, hlt⟩ (t₀ * t⁻¹) ?_
      simpa [mul_assoc] using ht₀
    rw [← hn'] at hn
    have h := hsep _ (t * t₀⁻¹) (t₀.1 * y) ht₀ (by simpa [mul_assoc] using hn)
    exact mul_inv_eq_one.1 h

omit [SecondCountableTopology G] [BorelSpace G] [IsTopologicalGroup G] [TopologicalSpace G] in
theorem fd_sec (Γ : Subgroup G) (S : Set G) (hS : MeasurableSet S) (h : ∀ y, ∃! t : Γ, t.1 * y ∈ S)
    (μ : Measure G) : IsFundamentalDomain Γ S μ :=
  IsFundamentalDomain.mk' hS.nullMeasurableSet h

theorem haar_sub [T2Space G] [LocallyCompactSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G)) (μ : Measure G)
    (h0 : μ ≠ 0) [IsFiniteMeasureOnCompacts μ] (hc : μ (H : Set G)ᶜ = 0)
    (hl : ∀ h ∈ H, μ.map (fun x => h * x) = μ ∧ μ.map (fun x => x * h) = μ) :
    ∃ ν : Measure H, ν.IsHaarMeasure ∧ ν.IsMulRightInvariant ∧ ν.map Subtype.val = μ := by
  have hme : MeasurableEmbedding (Subtype.val : H → G) := MeasurableEmbedding.subtype_coe hH.measurableSet
  have hlc : LocallyCompactSpace H := hH.locallyCompactSpace
  let ν : Measure H := μ.comap Subtype.val
  have hν : ν.map Subtype.val = μ := by
    rw [hme.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hc)
  have inj : ∀ ν₁ ν₂ : Measure H, ν₁.map Subtype.val = ν₂.map Subtype.val → ν₁ = ν₂ := by
    intro ν₁ ν₂ h
    rw [← hme.comap_map ν₁, h, hme.comap_map]
  have : ν.IsMulLeftInvariant := ⟨fun h => inj _ _ (by
    rw [Measure.map_map measurable_subtype_coe (measurable_const_mul h)]
    have e : (Subtype.val ∘ fun x : H => h * x) = (fun x : G => h.1 * x) ∘ Subtype.val := rfl
    rw [e, ← Measure.map_map (measurable_const_mul h.1) measurable_subtype_coe, hν, (hl h.1 h.2).1])⟩
  have : ν.IsMulRightInvariant := ⟨fun h => inj _ _ (by
    rw [Measure.map_map measurable_subtype_coe (measurable_mul_const h)]
    have e : (Subtype.val ∘ fun x : H => x * h) = (fun x : G => x * h.1) ∘ Subtype.val := rfl
    rw [e, ← Measure.map_map (measurable_mul_const h.1) measurable_subtype_coe, hν, (hl h.1 h.2).2])⟩
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [← hme.comap_map ν, hν, hme.comap_apply]
    exact (hK.image continuous_subtype_val).measure_lt_top⟩
  have : NeZero ν := ⟨fun h => h0 (by rw [← hν, h, Measure.map_zero])⟩
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  have : TopologicalSpace.MetrizableSpace H := TopologicalSpace.metrizableSpace_of_t3_secondCountable H
  have : ν.Regular := inferInstance
  refine ⟨ν, ?_, inferInstance, hν⟩
  exact { toIsFiniteMeasureOnCompacts := inferInstance, toIsMulLeftInvariant := inferInstance,
          toIsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_regular }

section alg
variable {M : Type*} [Group M]

theorem inv_mul_mul_inv_mul_of_central {z z' w w' : M} (h : ∀ y : M, z' * y = y * z') : z⁻¹ * z' * (w⁻¹ * w') = (w * z)⁻¹ * (w' * z') := by
  rw [mul_assoc, h]; group

theorem act_fix (h x b : M) : (h * x)⁻¹ * 1 * (h * b) = x⁻¹ * 1 * b := by group

theorem act_cen (z z' x b : M) (h1 : z⁻¹ * x⁻¹ = x⁻¹ * z⁻¹) (h2 : z' * x⁻¹ = x⁻¹ * z') :
    (z * x)⁻¹ * 1 * (z' * b) = z⁻¹ * z' * (x⁻¹ * 1 * b) := by
  simp only [mul_one, _root_.mul_inv_rev]
  rw [← h1]
  simp only [mul_assoc]
  rw [← mul_assoc x⁻¹ z', ← h2, mul_assoc]

theorem cancel_id (γ a y : M) : γ * a⁻¹ * (a * y) = γ * y := by group

theorem sec_sup (Γ₀ Z T : Subgroup M) [Z.Normal] (τ q : M → M) (S₀ S : Set M)
    (hS₀ : ∀ y, ∃! γ : Γ₀, γ.1 * y ∈ S₀) (hS : ∀ y, ∃! t : T, t.1 * y ∈ S)
    (hT : ∀ t, t ∈ T ↔ ∃ z ∈ Z, t = τ z)
    (h0 : ∀ h ∈ Γ₀, ∀ x, q (h * x) = q x) (hZ : ∀ z ∈ Z, ∀ x, q (z * x) = τ z * q x)
    (hker : ∀ z ∈ Z, τ z = 1 → z ∈ Γ₀) (y : M) : ∃! γ : ↥(Γ₀ ⊔ Z), γ.1 * y ∈ S₀ ∩ q ⁻¹' S := by
  obtain ⟨⟨t, htT⟩, ht, -⟩ := hS (q y)
  obtain ⟨z, hz, rfl⟩ := (hT t).1 htT
  obtain ⟨γ₀, hγ₀, -⟩ := hS₀ (z * y)
  have hy : γ₀.1 * z * y ∈ S₀ ∧ q (γ₀.1 * z * y) ∈ S := by
    refine ⟨by rw [mul_assoc]; exact hγ₀, ?_⟩
    rw [mul_assoc, h0 _ γ₀.2, hZ z hz]; exact ht
  have hm : γ₀.1 * z ∈ Γ₀ ⊔ Z := mul_mem (Subgroup.mem_sup_left γ₀.2) (Subgroup.mem_sup_right hz)
  refine ⟨⟨γ₀.1 * z, hm⟩, hy, ?_⟩
  rintro ⟨γ, hγ⟩ ⟨hγ1, hγ2⟩
  apply Subtype.ext
  show γ = γ₀.1 * z
  set w := γ₀.1 * z * y with hw
  set δ := γ * (γ₀.1 * z)⁻¹ with hδ
  have hδy : δ * w = γ * y := cancel_id γ (γ₀.1 * z) y
  obtain ⟨a, ha, c, hc, hac⟩ := Subgroup.mem_sup_of_normal_right.1 (mul_mem hγ (inv_mem hm) : δ ∈ Γ₀ ⊔ Z)
  have h2 : τ c * q w ∈ S := by
    rw [← hZ c hc, ← h0 a ha, ← mul_assoc, hac, hδy]; exact hγ2
  have e := (hS (q w)).unique (y₁ := ⟨τ c, (hT _).2 ⟨c, hc, rfl⟩⟩) (y₂ := 1) h2 (by simpa using hy.2)
  have hδ0 : δ ∈ Γ₀ := by
    have h := mul_mem ha (hker c hc (congrArg Subtype.val e))
    rw [hac] at h; exact h
  have e2 := (hS₀ w).unique (y₁ := ⟨δ, hδ0⟩) (y₂ := 1) (by show δ * w ∈ S₀; rw [hδy]; exact hγ1)
    (by simpa using hy.1)
  exact mul_inv_eq_one.1 (congrArg Subtype.val e2 : δ = 1)

end alg

end ArtinGaloisProofs.PeriodUnfolding
