import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

open Filter Topology

namespace ValuationSubring

variable {K ι : Type*} [Field K] {O : ValuationSubring K}

theorem valuation_eq_one_iff_mem_and_inv_mem (O : ValuationSubring K) {a : K} :
    O.valuation a = 1 ↔ a ≠ 0 ∧ a ∈ O ∧ a⁻¹ ∈ O := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ (O.valuation.pos_iff.mpr ha), and_iff_right ha, le_antisymm_iff]

theorem valuation_le_iff_div_mem (O : ValuationSubring K) {a b : K} (hb : b ≠ 0) :
    O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr hb)]

theorem exists_valuation_add_eq_one {y : K} (hy : y ∈ O) :
    ∃ ε : Fin 2, O.valuation (ε.1 + y) = 1 := by
  obtain lt | eq := ((O.valuation_le_one_iff y).2 hy).lt_or_eq
  · exact ⟨1, by simpa using O.valuation.map_one_add_of_lt lt⟩
  · exact ⟨0, by simpa using eq⟩

instance instTopologicalSpace_forMathlib : TopologicalSpace (ValuationSubring K) :=
  .generateFrom (Set.range fun c : K × Prop ↦ {O | c.1 ∈ O ↔ c.2})

theorem eventually_mem_iff (O : ValuationSubring K) (a : K) : ∀ᶠ O' in 𝓝 O, a ∈ O' ↔ a ∈ O :=
  IsOpen.eventually_mem (s := {O' | a ∈ O' ↔ a ∈ O})
    (TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_range_self (a, a ∈ O))) Iff.rfl

theorem eventually_mem {a : K} (ha : a ∈ O) : ∀ᶠ O' in 𝓝 O, a ∈ O' :=
  (O.eventually_mem_iff a).mono fun _ agree ↦ agree.2 ha

theorem eventually_valuation_le_iff (O : ValuationSubring K) (a b : K) :
    ∀ᶠ O' : ValuationSubring K in 𝓝 O,
      O'.valuation a ≤ O'.valuation b ↔ O.valuation a ≤ O.valuation b := by
  obtain rfl | hb := eq_or_ne b 0
  · simp
  · simpa only [valuation_le_iff_div_mem _ hb] using O.eventually_mem_iff (a / b)

theorem isClosed_setOf_subset (S : Set K) : IsClosed {O : ValuationSubring K | S ⊆ O} := by
  refine isClosed_iff_frequently.2 fun O near ↦ show S ⊆ O from fun a ha ↦ ?_
  obtain ⟨O', (subset : S ⊆ O'), agree⟩ := (near.and_eventually (O.eventually_mem_iff a)).exists
  exact agree.1 (subset ha)

instance instCompactSpace_forMathlib : CompactSpace (ValuationSubring K) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun U _ ↦ ?_⟩
  let limit : ValuationSubring K :=
    { carrier := {a | ∀ᶠ O : ValuationSubring K in U, a ∈ O}
      zero_mem' := .of_forall fun O ↦ O.zero_mem
      one_mem' := .of_forall fun O ↦ O.one_mem
      add_mem' ha hb := (ha.and hb).mono fun O h ↦ O.add_mem _ _ h.1 h.2
      mul_mem' ha hb := (ha.and hb).mono fun O h ↦ O.mul_mem _ _ h.1 h.2
      neg_mem' ha := ha.mono fun O ↦ O.neg_mem _
      mem_or_inv_mem' a := Ultrafilter.eventually_or.1 (.of_forall fun O ↦ O.mem_or_inv_mem a) }
  have agree (a : K) : ∀ᶠ O : ValuationSubring K in U, a ∈ O ↔ a ∈ limit := by
    by_cases mem : a ∈ limit
    · exact Eventually.mono mem fun _ h ↦ iff_of_true h mem
    · exact (Ultrafilter.eventually_not.2 mem).mono fun _ h ↦ iff_of_false h mem
  refine ⟨limit, Set.mem_univ _, TopologicalSpace.tendsto_nhds_generateFrom_iff (m := id).2 ?_⟩
  rintro _ ⟨⟨a, p⟩, rfl⟩ (iff_p : a ∈ limit ↔ p)
  exact (agree a).mono fun _ h ↦ h.trans iff_p

theorem exists_finite_subcover_of_forall_subset (S : Set K) {A : ι → Set K}
    (finite : ∀ i, (A i).Finite) (h : ∀ O : ValuationSubring K, S ⊆ O → ∃ i, A i ⊆ O) :
    ∃ s : Finset ι, ∀ O : ValuationSubring K, S ⊆ O → ∃ i ∈ s, A i ⊆ O := by
  have isOpen (i) : IsOpen {O : ValuationSubring K | A i ⊆ O} :=
    isOpen_iff_mem_nhds.2 fun _ subset ↦ (finite i).eventually_all.2 fun _ mem ↦
      eventually_mem (subset mem)
  obtain ⟨s, cover⟩ :=
    (isClosed_setOf_subset S).isCompact.elim_finite_subcover _ isOpen fun O
      hO ↦ by simpa using h O hO
  exact ⟨s, fun O hO ↦ by simpa using cover hO⟩

theorem exists_finset_forall_of_eventually (f : ι → K) {p : ValuationSubring K → Prop}
    (h : ∀ O : ValuationSubring K, (∀ i, f i ∈ O) → ∀ᶠ O' in 𝓝 O, p O') :
    ∃ s : Finset ι, ∀ O : ValuationSubring K, (∀ i ∈ s, f i ∈ O) → p O := by
  let V (s : Finset ι) := {O : ValuationSubring K | f '' s ⊆ O}
  have antitone : Antitone V := fun s t le O hO ↦ (Set.image_mono le).trans hO
  obtain ⟨s, subset⟩ := exists_subset_nhds_of_compactSpace (U := {O | p O}) antitone.directed_ge
    (fun s ↦ isClosed_setOf_subset _)
    (mem_nhdsSet_iff_forall.2 fun O hO ↦ h O fun i ↦ Set.mem_iInter.1 hO {i} (by simp))
  exact ⟨s, fun O mem ↦ subset (Set.image_subset_iff.2 mem)⟩

end ValuationSubring
