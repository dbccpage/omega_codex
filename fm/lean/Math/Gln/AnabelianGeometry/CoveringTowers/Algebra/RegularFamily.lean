import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open RingTheory.Sequence

variable {R S M N ι κ : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {x : ι → R}

variable (M) in
def IsRegularFamily (x : ι → R) : Prop :=
  ∀ (s : Finset ι) (i : ι), i ∉ s → ∀ m : M,
    x i • m ∈ Ideal.span (x '' s) • (⊤ : Submodule R M) →
      m ∈ Ideal.span (x '' s) • (⊤ : Submodule R M)

theorem mem_span_image_smul_top {s : Finset ι} {m : M} :
    m ∈ Ideal.span (x '' s) • (⊤ : Submodule R M) ↔ ∃ a : ι → M, m = ∑ j ∈ s, x j • a j := by
  refine ⟨fun h => ?_, ?_⟩
  · refine Submodule.smul_induction_on h (fun r hr n _ => ?_) ?_
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' R).1 hr
      exact ⟨fun j => c j • n, by simp [Finset.sum_smul, smul_smul, mul_comm]⟩
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, by simp [Finset.sum_add_distrib]⟩
  · rintro ⟨a, rfl⟩
    exact sum_mem fun j hj => Submodule.smul_mem_smul (Ideal.subset_span ⟨j, hj, rfl⟩) trivial

theorem mem_span_range_smul_top [Fintype ι] {m : M} :
    m ∈ Ideal.span (Set.range x) • (⊤ : Submodule R M) ↔ ∃ a : ι → M, m = ∑ j, x j • a j := by
  rw [← mem_span_image_smul_top, Finset.coe_univ, Set.image_univ]

theorem ofList_map_eq_span [DecidableEq ι] (l : List ι) :
    Ideal.ofList (l.map x) = Ideal.span (x '' l.toFinset) :=
  congrArg Ideal.span (by ext; simp)

theorem isRegularFamily_iff_isWeaklyRegular :
    IsRegularFamily M x ↔ ∀ l : List ι, l.Nodup → IsWeaklyRegular M (l.map x) := by
  classical
  have key (l : List ι) (i : ι) : IsWeaklyRegular M ((l ++ [i]).map x) ↔
      IsWeaklyRegular M (l.map x) ∧ ∀ m : M,
        x i • m ∈ Ideal.span (x '' l.toFinset) • (⊤ : Submodule R M) →
          m ∈ Ideal.span (x '' l.toFinset) • (⊤ : Submodule R M) := by
    rw [List.map_append, isWeaklyRegular_append_iff, List.map_singleton,
      isWeaklyRegular_singleton_iff, isSMulRegular_quotient_iff_mem_of_smul_mem, ofList_map_eq_span]
  refine ⟨fun h l hl => ?_, fun h s i hi => ?_⟩
  · induction l using List.reverseRecOn with
    | nil => exact .nil R M
    | append_singleton l i ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.1 (List.nodup_append_comm.1 hl)
      exact (key l i).2 ⟨ih hl, h _ i (by simpa using hi)⟩
  · simpa using ((key s.toList i).1 (h _ (List.nodup_append_comm.1
      (List.nodup_cons.2 ⟨by simpa using hi, s.nodup_toList⟩)))).2

theorem isRegularFamily_self_iff : IsRegularFamily R x ↔ ∀ (s : Finset ι) (i : ι), i ∉ s →
    ∀ r : R, x i * r ∈ Ideal.span (x '' s) → r ∈ Ideal.span (x '' s) := by
  simp [IsRegularFamily]

theorem isRegularFamily_algebraMap_iff [Algebra R S] [Module S M] [IsScalarTower R S M] :
    IsRegularFamily M (fun i => algebraMap R S (x i)) ↔ IsRegularFamily M x := by
  simp only [isRegularFamily_iff_isWeaklyRegular,
    ← isWeaklyRegular_map_algebraMap_iff (R := R) S M, List.map_map, Function.comp_def]

namespace IsRegularFamily

theorem isSMulRegular (h : IsRegularFamily M x) (i : ι) : IsSMulRegular M (x i) :=
  .of_right_eq_zero_of_smul (by simpa using h ∅ i)

theorem exists_eq_sum (h : IsRegularFamily M x) {s : Finset ι} {i : ι} (hi : i ∉ s) {m : M}
    {a : ι → M} (hm : x i • m = ∑ j ∈ s, x j • a j) : ∃ b : ι → M, m = ∑ j ∈ s, x j • b j :=
  mem_span_image_smul_top.1 (h s i hi m (mem_span_image_smul_top.2 ⟨a, hm⟩))

theorem comp (h : IsRegularFamily M x) {f : κ → ι} (hf : Function.Injective f) :
    IsRegularFamily M (x ∘ f) := fun s i hi => by
  simpa only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.image_image, Function.comp_def] using
    h (s.map ⟨f, hf⟩) (f i) (by simpa [hf.eq_iff] using hi)

theorem of_linearEquiv (h : IsRegularFamily M x) (e : M ≃ₗ[R] N) : IsRegularFamily N x := by
  simpa only [isRegularFamily_iff_isWeaklyRegular, e.isWeaklyRegular_congr] using h

theorem pi (h : IsRegularFamily M x) (κ : Type*) : IsRegularFamily (κ → M) x := by
  intro s i hi m hm
  obtain ⟨a, ha⟩ := mem_span_image_smul_top.1 hm
  choose b hb using fun k => h.exists_eq_sum hi (m := m k) (a := fun j => a j k)
    (by simpa using congrFun ha k)
  exact mem_span_image_smul_top.2 ⟨fun j k => b k j, funext fun k => by simpa using hb k⟩

theorem mem_of_smul_mem_pow {P : Submodule R M} {a b : R} (ha : ∀ m, a • m ∈ P → m ∈ P)
    (hb : ∀ m, b • m ∈ Ideal.span {a} • ⊤ ⊔ P → m ∈ Ideal.span {a} • ⊤ ⊔ P) (k : ℕ) :
    ∀ m, b • m ∈ Ideal.span {a ^ k} • ⊤ ⊔ P → m ∈ Ideal.span {a ^ k} • ⊤ ⊔ P := by
  have key (c : R) (m : M) : m ∈ Ideal.span {c} • ⊤ ⊔ P ↔ ∃ u, m - c • u ∈ P := by
    simp [Submodule.mem_sup, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, ← eq_sub_iff_add_eq']
  simp only [key] at hb ⊢
  induction k with
  | zero => exact fun m _ => ⟨m, by simp⟩
  | succ k ih =>
    rintro m ⟨u, hu⟩
    obtain ⟨v, hv⟩ := hb m ⟨a ^ k • u, by convert hu using 1; module⟩
    obtain ⟨w, hw⟩ := ih v ⟨u, ha _ (by convert sub_mem hu (P.smul_mem b hv) using 1; module)⟩
    exact ⟨w, by convert add_mem hv (P.smul_mem a hw) using 1; module⟩

theorem pow (h : IsRegularFamily M x) (n : ι → ℕ) : IsRegularFamily M fun i => x i ^ n i := by
  classical
  have key (s t : Finset ι) (hst : Disjoint s t) (i : ι) (hs : i ∉ s) (ht : i ∉ t) : ∀ m : M,
      x i • m ∈ Ideal.span (x '' t) • ⊤ ⊔
        Ideal.span ((fun i => x i ^ n i) '' s) • (⊤ : Submodule R M) →
      m ∈ Ideal.span (x '' t) • ⊤ ⊔
        Ideal.span ((fun i => x i ^ n i) '' s) • (⊤ : Submodule R M) := by
    induction s using Finset.induction_on generalizing t i with
    | empty => simpa using h t i ht
    | insert j s hj ih =>
      rw [Finset.disjoint_insert_left] at hst
      rw [Finset.mem_insert, not_or] at hs
      have := ih (insert j t) (by simp [hj, hst.2]) i hs.2 (by simp [hs.1, ht])
      rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Submodule.sup_smul] at this ⊢
      rw [sup_assoc] at this
      rw [sup_left_comm]
      exact mem_of_smul_mem_pow (ih t hst.2 j hj hst.1) this _
  intro s i hi
  rw [← isSMulRegular_quotient_iff_mem_of_smul_mem]
  refine IsSMulRegular.pow _ ?_
  simpa [isSMulRegular_quotient_iff_mem_of_smul_mem] using key s ∅ (by simp) i hi (by simp)

variable (M) in
theorem of_flat [Module.Flat R M] (h : IsRegularFamily R x) : IsRegularFamily M x :=
  of_linearEquiv (isRegularFamily_iff_isWeaklyRegular.2 fun l hl =>
    (isRegularFamily_iff_isWeaklyRegular.1 h l hl).isWeaklyRegular_lTensor) (TensorProduct.rid R M)

variable (S) in
theorem algebraMap [Algebra R S] [Module.Flat R S] (h : IsRegularFamily R x) :
    IsRegularFamily S fun i => algebraMap R S (x i) :=
  isRegularFamily_algebraMap_iff.2 (h.of_flat S)

theorem of_surjective (h : IsRegularFamily M x) (t : Finset ι) (q : M →ₗ[R] N)
    (hq : Function.Surjective q) (hker : LinearMap.ker q = Ideal.span (x '' t) • ⊤) {f : κ → ι}
    (hf : Function.Injective f) (hft : ∀ k, f k ∉ t) : IsRegularFamily N (x ∘ f) := by
  classical
  intro s i hi n
  obtain ⟨m, rfl⟩ := hq n
  rw [← map_smul, ← Submodule.mem_comap, ← Submodule.mem_comap, ← LinearMap.range_eq_top.2 hq,
    ← Submodule.map_top, ← Submodule.map_smul'', Submodule.comap_map_eq, hker, ← Submodule.sup_smul,
    ← Ideal.span_union, Set.image_comp, ← Set.image_union, ← Finset.coe_image, ← Finset.coe_union]
  exact h _ (f i) (by simp [hf.eq_iff, hi, hft]) m

theorem isWeaklyRegular (h : IsRegularFamily M x) {l : List ι} (hl : l.Nodup) :
    IsWeaklyRegular M (l.map x) :=
  isRegularFamily_iff_isWeaklyRegular.1 h l hl

end IsRegularFamily

end MainClauses.AnabelianReciprocity.Tower
