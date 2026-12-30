import Mathlib

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Traces

variable (K : Type*) [Field K] {H H' M M' : Type*} [Group H] [Group H'] [AddCommGroup M] [Module K M]
  [AddCommGroup M'] [Module K M']

def Periodic {α : Type*} (N : Subgroup H) (f : H → α) : Prop := ∀ n ∈ N, ∀ x, f (n * x) = f x

def average (N : Subgroup H) (f : H → M) : M := (N.index : K)⁻¹ • ∑ᶠ q : H ⧸ N, f q.out

variable {K} {N : Subgroup H} {N' : Subgroup H'} {f : H → M}

theorem Periodic.eq {α : Type*} {f : H → α} [N.Normal] (hf : Periodic N f) {x y : H}
    (h : (x : H ⧸ N) = y) : f x = f y := by
  simpa using hf _ (QuotientGroup.eq_iff_div_mem.1 h) y

theorem Periodic.inv {α : Type*} {f : H → α} [N.Normal] (hf : Periodic N f) :
    Periodic N fun x => f x⁻¹ := fun n hn x => hf.eq (by simp [hn])

theorem Periodic.mul {α : Type*} [Mul α] {f f' : H → α} (hf : Periodic N f) (hf' : Periodic N f') :
    Periodic N fun x => f x * f' x := fun n hn x => congrArg₂ _ (hf n hn x) (hf' n hn x)

theorem periodic_of_le_ker {A : Type*} [Monoid A] {χ : H →* A} (h : N ≤ χ.ker) : Periodic N χ :=
  fun n hn x => by rw [map_mul, h hn, one_mul]

theorem average_mul_left [N.Normal] (hf : Periodic N f) (a : H) :
    average K N (fun x => f (a * x)) = average K N f := by
  unfold average
  congr 1
  exact finsum_eq_of_bijective _ (Group.mulLeft_bijective (a : H ⧸ N)) fun _ => hf.eq (by simp)

theorem average_mul_right [N.Normal] (hf : Periodic N f) (a : H) :
    average K N (fun x => f (x * a)) = average K N f := by
  unfold average
  congr 1
  exact finsum_eq_of_bijective _ (Group.mulRight_bijective (a : H ⧸ N)) fun _ => hf.eq (by simp)

variable [N.FiniteIndex] [N'.FiniteIndex]

theorem map_average (L : M →ₗ[K] M') (f : H → M) :
    L (average K N f) = average K N fun x => L (f x) := by
  have := Fintype.ofFinite (H ⧸ N)
  simp [average, finsum_eq_sum_of_fintype]

theorem mul_average {A : Type*} [Ring A] [Algebra K A] (a : A) (f : H → A) :
    a * average K N f = average K N fun x => a * f x := map_average (.mulLeft K a) f

theorem average_mul {A : Type*} [Ring A] [Algebra K A] (f : H → A) (a : A) :
    average K N f * a = average K N fun x => f x * a := map_average (.mulRight K a) f

theorem smul_average (c : K) (f : H → M) : c • average K N f = average K N fun x => c • f x :=
  map_average (LinearMap.lsmul K M c) f

theorem average_sub (f f' : H → M) :
    average K N (fun x => f x - f' x) = average K N f - average K N f' := by
  have := Fintype.ofFinite (H ⧸ N)
  simp [average, finsum_eq_sum_of_fintype, smul_sub]

theorem average_sum {ι : Type*} (s : Finset ι) (f : ι → H → M) :
    average K N (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, average K N (f i) := by
  have := Fintype.ofFinite (H ⧸ N)
  simp only [average, finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm, Finset.smul_sum]

theorem average_comm (f : H → H' → M) :
    average K N (fun x => average K N' (f x)) = average K N' fun y => average K N (f · y) := by
  have := Fintype.ofFinite (H ⧸ N)
  rw [average, finsum_eq_sum_of_fintype, ← average_sum, smul_average]
  simp only [average, finsum_eq_sum_of_fintype]

variable [CharZero K]

@[simp]
theorem average_const (m : M) : average K N (fun _ => m) = m := by
  have := Fintype.ofFinite (H ⧸ N)
  simp [average, finsum_eq_sum_of_fintype, Subgroup.index, ← Nat.cast_smul_eq_nsmul K]

theorem average_comp [N.Normal] [N'.Normal] (φ : H →* H') (hφ : Function.Surjective φ) {f : H' → M}
    (hf : Periodic N fun x => f (φ x)) (hf' : Periodic N' f) :
    average K N (fun x => f (φ x)) = average K N' f := by
  have h (y : H') : average K N (fun x => f (y * φ x)) = average K N fun x => f (φ x) := by
    obtain ⟨y, rfl⟩ := hφ y
    simpa using average_mul_left (K := K) hf y
  simpa only [h, average_mul_right hf', average_const] using
    average_comm (K := K) (N := N') (N' := N) fun y x => f (y * φ x)

open Classical in
theorem average_character [N.Normal] {χ : H →* K} (h : N ≤ χ.ker) :
    average K N (fun x => χ x⁻¹) = if χ = 1 then 1 else 0 := by
  split_ifs with hχ
  · simp [hχ]
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hχ
  refine eq_zero_of_mul_eq_self_left (b := χ a) ha ?_
  rw [mul_average, ← average_mul_right (periodic_of_le_ker h).inv a⁻¹]
  simp

omit [N.FiniteIndex] in
theorem average_comp_inclusion [N.Normal] {U U₀ : Subgroup H} [(N.subgroupOf U₀).FiniteIndex]
    (hN : N ≤ U) (h : U ≤ U₀) {f : U₀ → M} (hf : Periodic (N.subgroupOf U₀) f)
    (h₀ : ∀ x : U₀, x.1 ∉ U → f x = 0) :
    average K (N.subgroupOf U) (fun x => f (Subgroup.inclusion h x)) =
      (U.relIndex U₀ : K) • average K (N.subgroupOf U₀) f := by
  have hi := Subgroup.relIndex_mul_relIndex N U U₀ hN h
  have hi₀ := mul_ne_zero_iff.1 (hi.trans_ne (Subgroup.FiniteIndex.index_ne_zero (H := N.subgroupOf U₀)))
  have := Subgroup.fintypeOfIndexNeZero hi₀.1
  have := Fintype.ofFinite (U₀ ⧸ N.subgroupOf U₀)
  simp only [average, finsum_eq_sum_of_fintype, smul_smul]
  congr 1
  · change (N.relIndex U : K)⁻¹ = _ * (N.relIndex U₀ : K)⁻¹
    simp [← hi, hi₀.2]
  let j := Subgroup.quotientSubgroupOfEmbeddingOfLE N h
  refine Fintype.sum_of_injective j j.injective _ _ (fun q hq => h₀ _ fun hx => hq ?_) fun q => hf.eq ?_
  · exact ⟨((⟨_, hx⟩ : U) : U ⧸ N.subgroupOf U), q.out_eq⟩
  · exact (congrArg j q.out_eq).trans (j q).out_eq.symm

end Traces

end MainClauses.AnabelianReciprocity.Tower
