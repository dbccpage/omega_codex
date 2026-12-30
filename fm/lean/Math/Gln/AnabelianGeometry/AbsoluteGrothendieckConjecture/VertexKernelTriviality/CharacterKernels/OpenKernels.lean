import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.OpenSubgroupCharacterCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.CompactGroupQuotient
import Mathlib.GroupTheory.CosetCover

namespace AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open scoped Pointwise
noncomputable section

section
variable {F : Type} [Group F]

theorem le_normalizer_of_forall_conj_mem {M N : Subgroup F} (h : ∀ g ∈ N, ∀ m ∈ M, g * m * g⁻¹ ∈ M) :
    N ≤ Subgroup.normalizer (M : Set F) := fun g hg =>
  Subgroup.mem_normalizer_iff.2 fun m => ⟨h g hg m, fun hm => by
    have := h g⁻¹ (N.inv_mem hg) _ hm
    simpa [mul_assoc] using this⟩

theorem conj_mem_of_mem_normalizer {M : Subgroup F} {g m : F} (hg : g ∈ Subgroup.normalizer (M : Set F)) (hm : m ∈ M) :
    g * m * g⁻¹ ∈ M := (Subgroup.mem_normalizer_iff.1 hg m).1 hm

variable {V : Subgroup F} {C : Type} [Group C]

theorem mem_characterKernel_iff (ψ : V →* C) (f : F) : f ∈ QuotientKernel ψ ↔ ∃ h : f ∈ V, ψ ⟨f, h⟩ = 1 := by
  unfold QuotientKernel
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.2, hu⟩
  · rintro ⟨h, hu⟩
    exact ⟨⟨f, h⟩, hu, rfl⟩

theorem characterKernel_le₂ (ψ : V →* C) : QuotientKernel ψ ≤ V := fun f hf => ((mem_characterKernel_iff ψ f).1 hf).1

theorem conj_mem_characterKernel (ψ : V →* C) (g : F) (hg : g ∈ V) (m : F) (hm : m ∈ QuotientKernel ψ) : g * m * g⁻¹ ∈ QuotientKernel ψ := by
  obtain ⟨h, h1⟩ := (mem_characterKernel_iff ψ m).1 hm
  refine (mem_characterKernel_iff ψ _).2 ⟨V.mul_mem (V.mul_mem hg h) (V.inv_mem hg), ?_⟩
  have : (⟨g * m * g⁻¹, V.mul_mem (V.mul_mem hg h) (V.inv_mem hg)⟩ : V) = ⟨g, hg⟩ * ⟨m, h⟩ * (⟨g, hg⟩ : V)⁻¹ := rfl
  rw [this, map_mul, map_mul, map_inv, h1, mul_one, mul_inv_cancel]

theorem relIndex_characterKernel_dvd_card (ψ : V →* C) {A : Subgroup F} (hA : A ≤ V) : (QuotientKernel ψ).relIndex A ∣ Nat.card C := by
  have h : (QuotientKernel ψ).subgroupOf A = (ψ.comp (Subgroup.inclusion hA)).ker := by
    ext a
    rw [Subgroup.mem_subgroupOf, mem_characterKernel_iff, MonoidHom.mem_ker]
    exact ⟨fun h => h.2, fun h => ⟨hA a.2, h⟩⟩
  rw [Subgroup.relIndex, h, Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card _

theorem pow_relIndex_mem_of_normalizer {N N0 : Subgroup F} (h1 : N ≤ N0) (h2 : N0 ≤ Subgroup.normalizer (N : Set F)) {w : F} (hw : w ∈ N0) :
    w ^ N.relIndex N0 ∈ N := by
  have := (Subgroup.normal_subgroupOf_iff_le_normalizer h1).2 h2
  have h := Subgroup.pow_index_mem (N.subgroupOf N0) ⟨w, hw⟩
  rw [Subgroup.mem_subgroupOf] at h
  exact h

theorem exists_not_mem_of_large_index_cover {X : Type} [Group X] {ι : Type} (s : Finset ι) (H0 : Subgroup X) (H : ι → Subgroup X)
    (h0 : H0 ≠ ⊤) (h : ∀ i ∈ s, 2 * s.card < (H i).index) : ∃ x : X, x ∉ H0 ∧ ∀ i ∈ s, x ∉ H i := by
  classical
  by_contra hc
  push Not at hc
  have hcov : ⋃ o ∈ Finset.insertNone s, (1 : X) • ((o.elim H0 H : Subgroup X) : Set X) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    simp only [one_smul, Set.mem_iUnion]
    by_cases hx : x ∈ H0
    · exact ⟨none, by simp, hx⟩
    · obtain ⟨i, hi, hx⟩ := hc x hx
      exact ⟨some i, by simpa using hi, hx⟩
  have h1 := Subgroup.one_le_sum_inv_index_of_leftCoset_cover hcov
  rw [Finset.sum_insertNone] at h1
  simp only [Option.elim] at h1
  have h2 : ((H0.index : ℚ))⁻¹ ≤ 1 / 2 := by
    have h3 : H0.index ≠ 1 := fun e => h0 (Subgroup.index_eq_one.1 e)
    rcases Nat.eq_zero_or_pos H0.index with e | e
    · rw [e]; norm_num
    · have : (2 : ℚ) ≤ H0.index := by exact_mod_cast (by omega : 2 ≤ H0.index)
      rw [one_div]
      exact inv_anti₀ (by norm_num) this
  have h4 : ∑ i ∈ s, (((H i).index : ℚ))⁻¹ ≤ s.card • ((2 * s.card + 1 : ℚ))⁻¹ := by
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => inv_anti₀ (by positivity) ?_
    exact_mod_cast h i hi
  have h5 : s.card • ((2 * s.card + 1 : ℚ))⁻¹ < 1 / 2 := by
    rw [nsmul_eq_mul, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith
end

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem isOpen_ker_of_isLocallyConstant₂ {C : Type} [Group C] (ψ : F →* C) (h : IsLocallyConstant ψ) : IsOpen (ψ.ker : Set F) := by
  have : (ψ.ker : Set F) = ψ ⁻¹' {1} := by ext; simp
  rw [this]; exact h.isOpen_fiber 1

theorem isOpen_characterKernel {V : Subgroup F} (hV : IsOpen (V : Set F)) {C : Type} [Group C] (ψ : V →* C)
    (h : IsLocallyConstant ψ) : IsOpen (QuotientKernel ψ : Set F) := by
  unfold QuotientKernel
  rw [Subgroup.coe_map]
  exact hV.isOpenMap_subtype_val _ (isOpen_ker_of_isLocallyConstant₂ ψ h)

end
end AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels
