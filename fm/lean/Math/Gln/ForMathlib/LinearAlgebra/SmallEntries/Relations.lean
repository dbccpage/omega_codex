import Gln.ForMathlib.Compatibility02.Lemmas

open Set Submodule

variable {k A M ι : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup M] [Module k M]
  {n : ℕ} {U U' : Set k} {V V' : Set A} (b : Module.Basis ι k M) (Φ : M →ₗ[k] A) {x : M}

variable (n U V) in
structure HasSmallLinearRelations : Prop where
  zero_mem : 0 ∈ U
  exists_mul_mem : ∀ m ≤ n, ∀ v : Fin m → A, (∀ i, v i ∈ V) → LinearIndependent k v →
    ∀ c : Fin m → k, -∑ i, c i • v i ∈ V → ∃ q ∈ U, q ≠ 0 ∧ ∀ i, q * c i ∈ U

variable (k n V) in
def definingConstants : Set k :=
  {a | ∃ m ≤ n, ∃ (v : Fin m → A) (c : Fin m → k), (∀ i, v i ∈ V) ∧ LinearIndependent k v ∧
    -∑ i, c i • v i ∈ V ∧ a ∈ range c}

theorem mem_definingConstants_of_smul_mem (le : 1 ≤ n) {v : A} (hv : v ∈ V) (ne : v ≠ 0) {a : k}
    (mem : -(a • v) ∈ V) : a ∈ definingConstants k n V :=
  ⟨1, le, ![v], ![a], by simpa, by simpa, by simpa, 0, rfl⟩

namespace HasSmallLinearRelations

theorem of_definingConstants_subset (zero_mem : 0 ∈ U) (one_mem : 1 ∈ U)
    (subset : definingConstants k n V ⊆ U) :
    HasSmallLinearRelations n U V :=
  ⟨zero_mem, fun m hm v hv free c hc ↦
    ⟨1, one_mem, one_ne_zero, fun i ↦ subset ⟨m, hm, v, c, hv, free, hc, i, (one_mul _).symm⟩⟩⟩

variable (rel : HasSmallLinearRelations n U V)
include rel

theorem definingConstants_subset : definingConstants k n V ⊆ image2 (· / ·) U U := by
  rintro _ ⟨m, hm, v, c, hv, free, hc, i, rfl⟩
  obtain ⟨q, hq, ne, multiple⟩ := rel.exists_mul_mem m hm v hv free c hc
  exact ⟨q * c i, multiple i, q, hq, mul_div_cancel_left₀ _ ne⟩

theorem mono (hU : U ⊆ U') (hV : V' ⊆ V) : HasSmallLinearRelations n U' V' :=
  ⟨hU rel.zero_mem, fun m hm v hv free c hc ↦
    (rel.exists_mul_mem m hm v (hV <| hv ·) free c (hV hc)).imp
      fun _ ↦ .imp (@hU _) (.imp_right (hU <| · ·))⟩

theorem preimage (injective : Function.Injective Φ) : HasSmallLinearRelations n U (Φ ⁻¹' V) :=
  ⟨rel.zero_mem, fun m hm v hv free c hc ↦ rel.exists_mul_mem m hm (Φ ∘ v) hv
    (free.map' Φ (LinearMap.ker_eq_bot.2 injective)) c (by simpa using hc)⟩

theorem exists_common_denominator_repr (card : (b.repr x).support.card ≤ n)
    (small : ∀ i, b.repr x i ≠ 0 → Φ (b i) ∈ V) (free : LinearIndepOn k (Φ ∘ b) (b.repr x).support)
    (mem : -Φ x ∈ V) : ∃ q ∈ U, q ≠ 0 ∧ ∀ i, q * b.repr x i ∈ U := by
  let e := (b.repr x).support.equivFin.symm
  have expansion : ∑ l, b.repr x (e l) • Φ (b (e l)) = Φ x := by
    rw [e.sum_comp fun i ↦ b.repr x i • Φ (b i), Finset.sum_coe_sort _ fun i ↦ b.repr x i • Φ (b i)]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum]
      using congrArg Φ (b.linearCombination_repr x)
  obtain ⟨q, hq, ne, multiple⟩ := rel.exists_mul_mem _ card _
    (fun l ↦ small _ (Finsupp.mem_support_iff.1 (e l).2)) (free.comp e e.injective) _
    (expansion ▸ mem)
  refine ⟨q, hq, ne, fun i ↦ ?_⟩
  by_cases hi : i ∈ (b.repr x).support
  · simpa using multiple (e.symm ⟨i, hi⟩)
  · simpa [Finsupp.notMem_support_iff.1 hi] using rel.zero_mem

theorem mem_span_small_ker_of_map_eq_zero (card : (b.repr x).support.card ≤ n + 1)
    (small : ∀ i, b.repr x i ≠ 0 → Φ (b i) ∈ V) (zero : Φ x = 0) :
    x ∈ span k {y | (∀ i, b.repr y i ∈ U) ∧ (b.repr y).support ⊆ (b.repr x).support ∧ Φ y = 0} := by
  classical
  set I := (b.repr x).support
  set R := span k {y | (∀ i, b.repr y i ∈ U) ∧ (b.repr y).support ⊆ I ∧ Φ y = 0}
  obtain ⟨J, subset, -, spans, free⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty k (Φ ∘ b)) (empty_subset I)
  let N := span k (b '' J)
  have basis_mem (m) (hm : m ∈ I) : b m ∈ R ⊔ N := by
    by_cases chosen : m ∈ J
    · exact mem_sup_right (subset_span ⟨m, chosen, rfl⟩)
    obtain ⟨y, mem : y ∈ N, eq : Φ y = -Φ (b m)⟩ : -Φ (b m) ∈ N.map Φ := by
      rw [map_span, ← image_comp]
      exact neg_mem (spans ⟨m, hm, rfl⟩)
    have support : ↑(b.repr y).support ⊆ J := b.repr_support_subset_of_mem_span J mem
    have among : (b.repr y).support ⊆ I := support.trans subset
    have missing : m ∉ (b.repr y).support := mt (support ·) chosen
    obtain ⟨q, hq, ne, multiple⟩ := rel.exists_common_denominator_repr b Φ
      (card := by grw [Finset.subset_erase.2 ⟨among, missing⟩, Finset.card_erase_of_mem hm]; omega)
      (small := fun i hi ↦ small i (by simpa [I] using among (Finsupp.mem_support_iff.2 hi)))
      (free.mono support) (mem := by simpa [eq] using small m (Finsupp.mem_support_iff.1 hm))
    have coordinate (i) : b.repr (q • (b m + y)) i = if i = m then q else q * b.repr y i := by
      by_cases same : i = m <;> simp [same, Finsupp.notMem_support_iff.1 missing]
    have relation : q • (b m + y) ∈ R := subset_span ⟨by grind, fun i ↦ by grind, by simp [eq]⟩
    simpa using add_mem_sup ((smul_mem_iff _ ne).1 relation) (neg_mem mem)
  obtain ⟨r, hr, z, hz, rfl⟩ :=
    mem_sup.1 (span_le.2 (forall_mem_image.2 basis_mem) (b.mem_span_repr_support x))
  have le_ker : R ≤ Φ.ker := span_le.2 fun _ ⟨_, _, kernel⟩ ↦ kernel
  have z_zero : z = 0 := disjoint_def.1 (range_ker_disjoint free) z
    (by rwa [← image_eq_range]) ((add_mem_cancel_left (le_ker hr)).1 zero)
  rwa [z_zero, add_zero]

theorem mem_span [Fintype ι] {v : ι → A} (card : Fintype.card ι ≤ n + 1) (hv : ∀ i, v i ∈ V)
    {x : ι → k} (hx : ∑ i, x i • v i = 0) :
    x ∈ span k {c : ι → k | (∀ i, c i ∈ U) ∧ ∑ i, c i • v i = 0} :=
  span_mono (fun _ ↦ And.imp_right And.right) <|
    rel.mem_span_small_ker_of_map_eq_zero (Pi.basisFun k ι)
    (Fintype.linearCombination k v) ((Finset.card_le_univ _).trans card)
    (fun i _ ↦ by classical simpa using hv i) hx

end HasSmallLinearRelations
