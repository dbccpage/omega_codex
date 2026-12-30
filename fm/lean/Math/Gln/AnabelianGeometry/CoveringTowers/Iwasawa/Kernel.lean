import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Basic
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Definitions

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Iwasawa

open Function Set Topology

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {H H' : Type} [Group H] [TopologicalSpace H] [Group H']
  [TopologicalSpace H']

theorem mem_of_forall_proj_mem {S : Submodule ℤ_[p] (Iwasawa p H)} (hS : IsClosed (S : Set (Iwasawa p H)))
    {a : Iwasawa p H} (h : ∀ N, proj p N a ∈ S.map (proj p N).toLinearMap) : a ∈ S := by
  refine hS.closure_subset (mem_closure_iff_nhds.2 fun s hs => ?_)
  obtain ⟨N, hN⟩ := exists_fibre_subset hs
  obtain ⟨b, hb, hba⟩ := h N
  exact ⟨b, hN b hba, hb⟩

variable [IsTopologicalGroup H] [CompactSpace H]

theorem mem_range_map_iff (f : H →ₜ* H') (a : Iwasawa p H') :
    a ∈ range (map p f) ↔ ∀ (N : OpenNormalSubgroup H') (y : H' ⧸ N.toSubgroup),
      (proj p N a).coeff y ≠ 0 → ∃ x, (f x : H' ⧸ N.toSubgroup) = y := by
  constructor
  · rintro ⟨b, rfl⟩ N y
    contrapose!
    intro hy
    induction b using induction_on with
    | closed => exact isClosed_eq ((continuous_coeff N y).comp (continuous_map f)) continuous_const
    | of x => simp [hy x]
    | add a b ha hb => simp [ha, hb]
  · refine fun h => mem_of_forall_proj_mem (S := LinearMap.range (map p f).toLinearMap)
      (isCompact_range (continuous_map f)).isClosed fun N => ?_
    rw [← MonoidAlgebra.sum_coeff_single (proj p N a)]
    refine Submodule.sum_mem _ fun y hy => ?_
    obtain ⟨x, rfl⟩ := h N y (Finsupp.mem_support_iff.1 hy)
    exact ⟨_, ⟨(proj p N a).coeff (f x) • of p x, rfl⟩, by simp⟩

variable [IsTopologicalGroup H'] [CompactSpace H'] [TotallyDisconnectedSpace H']

omit [IsTopologicalGroup H] in
theorem proj_eq_zero_of_map_eq_zero {f : H →ₜ* H'} {N : OpenNormalSubgroup H}
    (hN : ∀ x, f x = 1 → x ∈ N) {a : Iwasawa p H} (ha : map p f a = 0) : proj p N a = 0 := by
  obtain ⟨N', hN'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (N.isOpen.isClosed_compl.isCompact.image (map_continuous f)).isClosed.isOpen_compl
    (fun ⟨x, hx, h⟩ => hx (hN x h))
  have hle : (preimage f N').toSubgroup ≤ N.toSubgroup :=
    fun x hx => by_contra fun h => hN' hx ⟨x, h, rfl⟩
  have hinj : Injective (QuotientGroup.map (preimage f N').toSubgroup N'.toSubgroup f.toMonoidHom le_rfl) :=
    (injective_iff_map_eq_one _).2 fun x => QuotientGroup.induction_on x fun x hx =>
      (QuotientGroup.eq_one_iff x).2 ((QuotientGroup.eq_one_iff (f x)).1 hx)
  have : proj p N' (map p f a) = proj p N' (map p f 0) := by rw [ha, map_zero (map p f)]
  rw [proj_map, proj_map] at this
  exact (proj_eq_of_le hle (MonoidAlgebra.mapDomain_injective hinj this)).trans (map_zero _)

omit [IsTopologicalGroup H] in
theorem map_injective {f : H →ₜ* H'} (hf : Injective f) : Injective (map p f) :=
  (injective_iff_map_eq_zero _).2 fun _ ha => ext fun N =>
    proj_eq_zero_of_map_eq_zero (fun _ hx => (map_eq_one_iff f hf).1 hx ▸ one_mem N) ha

omit [CompactSpace H] in
theorem mem_of_forall_proj_eq_zero (K : Subgroup H) [K.Normal] {S : Submodule ℤ_[p] (Iwasawa p H)}
    (hS : IsClosed (S : Set (Iwasawa p H))) (h : ∀ x, ∀ k ∈ K, of p x - of p (x * k) ∈ S)
    {a : Iwasawa p H} (ha : ∀ N : OpenNormalSubgroup H, K ≤ N.toSubgroup → proj p N a = 0) : a ∈ S := by
  refine mem_of_forall_proj_mem hS fun N => ?_
  let M : OpenNormalSubgroup H :=
    ⟨⟨K ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen⟩, Subgroup.sup_normal _ _⟩
  have hM : N.toSubgroup ≤ M.toSubgroup := le_sup_right
  let σ := MonoidAlgebra.mapDomainLinearMap ℤ_[p] ℤ_[p] fun y : H ⧸ M.toSubgroup =>
    (y.out : H ⧸ N.toSubgroup)
  suffices proj p N a - σ (proj p M a) ∈ S.map (proj p N).toLinearMap by
    rwa [ha M le_sup_left, map_zero, sub_zero] at this
  rw [← mapDomain_proj hM]
  induction proj p N a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b c hb hc => simpa only [map_add, add_sub_add_comm] using add_mem hb hc
  | single x c =>
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨⟨m, hm⟩, hx⟩ := QuotientGroup.mk_out_eq_mul M.toSubgroup x
    obtain ⟨k, hk, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hm
    have hπ : QuotientGroup.map N.toSubgroup M.toSubgroup (.id H) hM x = x := rfl
    exact ⟨_, S.smul_mem c (h x k hk), by simp [σ, hπ, hx, (QuotientGroup.eq_one_iff n).2 hn, smul_sub]⟩

theorem mem_of_map_eq_zero (f : H →ₜ* H') {S : Submodule ℤ_[p] (Iwasawa p H)}
    (hS : IsClosed (S : Set (Iwasawa p H))) (h : ∀ x y, f x = f y → of p x - of p y ∈ S)
    {a : Iwasawa p H} (ha : map p f a = 0) : a ∈ S :=
  mem_of_forall_proj_eq_zero f.toMonoidHom.ker hS (fun x k (hk : f k = 1) => h _ _ (by simp [hk]))
    fun _ hN => proj_eq_zero_of_map_eq_zero (fun _ hx => hN hx) ha

theorem mem_of_augmentation_eq_zero {S : Submodule ℤ_[p] (Iwasawa p H)}
    (hS : IsClosed (S : Set (Iwasawa p H))) (h : ∀ x, of p x - 1 ∈ S)
    {a : Iwasawa p H} (ha : augmentation p H a = 0) : a ∈ S := by
  suffices ∀ b : Iwasawa p H, b - augmentation p H b • 1 ∈ S by simpa [ha] using this a
  intro b
  induction b using induction_on with
  | closed => exact hS.preimage (f := fun b => b - augmentation p H b • 1) (by fun_prop)
  | of x => simpa using h x
  | add a b ha hb => simpa [add_smul, add_sub_add_comm] using S.add_mem ha hb

omit [CompactSpace H] in
theorem of_sub_one_mem_of_mem_closure {J : Ideal (Iwasawa p H)} (hJ : IsClosed (J : Set (Iwasawa p H)))
    {s : Set H} (hs : ∀ x ∈ s, of p x - 1 ∈ J) {x : H}
    (hx : x ∈ (Subgroup.closure s).topologicalClosure) : of p x - 1 ∈ J := by
  refine closure_minimal (t := (fun x => of p x - 1) ⁻¹' J) (fun y hy => ?_)
    (hJ.preimage (by fun_prop)) hx
  induction hy using Subgroup.closure_induction with
  | mem y hy => exact hs y hy
  | one => simp
  | mul y z _ _ hy hz => simpa [mul_sub] using J.add_mem (J.mul_mem_left (of p y) hz) hy
  | inv y _ hy => simpa [mul_sub, ← map_mul] using J.neg_mem (J.mul_mem_left (of p y⁻¹) hy)

omit [CompactSpace H] in
theorem of_sub_one_mem_of_mem_closure_right {S : Submodule ℤ_[p] (Iwasawa p H)}
    (hS : IsClosed (S : Set (Iwasawa p H))) (hmul : ∀ a ∈ S, ∀ y, a * of p y ∈ S) {s : Set H}
    (hs : ∀ x ∈ s, of p x - 1 ∈ S) {x : H} (hx : x ∈ (Subgroup.closure s).topologicalClosure) :
    of p x - 1 ∈ S := by
  refine closure_minimal (t := (fun x => of p x - 1) ⁻¹' S) (fun y hy => ?_)
    (hS.preimage (by fun_prop)) hx
  induction hy using Subgroup.closure_induction with
  | mem y hy => exact hs y hy
  | one => simp
  | mul y z _ _ hy hz => simpa [sub_mul] using S.add_mem (hmul _ hy z) hz
  | inv y _ hy => simpa [sub_mul, ← map_mul] using S.neg_mem (hmul _ hy y⁻¹)

private theorem isClosed_span_range [Finite ι] (a : ι → Iwasawa p H) :
    IsClosed (Ideal.span (range a) : Set (Iwasawa p H)) := by
  have := Fintype.ofFinite ι
  rw [show (Ideal.span (range a) : Set _) = range fun c : ι → Iwasawa p H => ∑ i, c i * a i from
    Set.ext fun _ => Submodule.mem_span_range_iff_exists_fun _]
  exact (isCompact_range (continuous_finsetSum _ fun i _ => (continuous_apply i).mul_const _)).isClosed

private theorem exists_right_ideal [Fintype ι] (x : ι → H) :
    ∃ S : Submodule ℤ_[p] (Iwasawa p H), IsClosed (S : Set (Iwasawa p H)) ∧
      (∀ y ∈ (Subgroup.closure (range x)).topologicalClosure, ∀ z, (of p y - 1) * of p z ∈ S) ∧
      ∀ a ∈ S, ∃ c : ι → Iwasawa p H, ∑ i, (of p (x i) - 1) * c i = a := by
  classical
  let L : (ι → Iwasawa p H) →ₗ[ℤ_[p]] Iwasawa p H :=
    { toFun c := ∑ i, (of p (x i) - 1) * c i
      map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' _ _ := by simp [Finset.smul_sum] }
  have hS : IsClosed (LinearMap.range L : Set (Iwasawa p H)) :=
    (isCompact_range (f := fun c : ι → _ => ∑ i, (of p (x i) - 1) * c i) (by fun_prop)).isClosed
  have hmul : ∀ a ∈ LinearMap.range L, ∀ y, a * of p y ∈ LinearMap.range L := by
    rintro _ ⟨c, rfl⟩ y
    exact ⟨fun i => c i * of p y, by simp [L, Finset.sum_mul, mul_assoc]⟩
  refine ⟨_, hS, fun y hy => hmul _ (of_sub_one_mem_of_mem_closure_right hS hmul ?_ hy), fun _ h => h⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨Pi.single i 1, by simp [L, Pi.single_apply]⟩

theorem ker_map_le (f : H →ₜ* H') {J : Ideal (Iwasawa p H)} (hJ : IsClosed (J : Set (Iwasawa p H)))
    (h : ∀ x, f x = 1 → of p x - 1 ∈ J) : RingHom.ker (map p f) ≤ J := by
  refine fun a ha => mem_of_map_eq_zero f (S := J.restrictScalars ℤ_[p]) hJ (fun x y hxy => ?_) ha
  simpa [mul_sub, ← map_mul] using J.mul_mem_left (of p y) (h (y⁻¹ * x) (by simp [hxy]))

theorem augmentationIdeal_le {J : Ideal (Iwasawa p H)} (hJ : IsClosed (J : Set (Iwasawa p H)))
    {s : Set H} (hs : TopologicallyGenerates s) (h : ∀ x ∈ s, of p x - 1 ∈ J) :
    augmentationIdeal p H ≤ J := fun _ ha =>
  mem_of_augmentation_eq_zero (S := J.restrictScalars ℤ_[p]) hJ
    (fun x => of_sub_one_mem_of_mem_closure hJ h (hs x)) ha

theorem augmentationIdeal_eq_span [Finite ι] {x : ι → H} (hx : TopologicallyGenerates (range x)) :
    augmentationIdeal p H = Ideal.span (range fun i => of p (x i) - 1) :=
  le_antisymm
    (augmentationIdeal_le (isClosed_span_range _) hx
      (forall_mem_range.2 fun i => Ideal.subset_span ⟨i, rfl⟩))
    (Ideal.span_le.2 (range_subset_iff.2 fun _ => of_sub_one_mem _))

theorem exists_sum_sub_one_mul [Fintype ι] {x : ι → H} (hx : TopologicallyGenerates (range x))
    {a : Iwasawa p H} (ha : augmentation p H a = 0) :
    ∃ c : ι → Iwasawa p H, ∑ i, (of p (x i) - 1) * c i = a := by
  obtain ⟨S, hS, hmem, hsum⟩ := exists_right_ideal (p := p) x
  exact hsum a (mem_of_augmentation_eq_zero hS (fun y => by simpa using hmem y (hx y) 1) ha)

end MainClauses.AnabelianReciprocity.Tower.Iwasawa
