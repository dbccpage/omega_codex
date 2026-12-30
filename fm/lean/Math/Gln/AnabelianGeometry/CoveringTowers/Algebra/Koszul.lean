import Gln.AnabelianGeometry.CoveringTowers.Algebra.RegularFamily

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open RingTheory.Sequence Pointwise

variable {R M N ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {x : ι → R} {I J : Ideal R} {n : ℕ}

variable (I M n) in
def HasDepthGE : Prop :=
  ∃ l : List R, n ≤ l.length ∧ (∀ r ∈ l, r ∈ I.radical) ∧ IsWeaklyRegular M l

theorem IsRegularFamily.hasDepthGE_of_mem_radical [Fintype ι] (h : IsRegularFamily M x)
    (hI : ∀ i, x i ∈ I.radical) (hn : n ≤ Fintype.card ι) : HasDepthGE M I n :=
  ⟨Finset.univ.toList.map x, by simpa, by simpa, h.isWeaklyRegular (Finset.nodup_toList _)⟩

theorem IsRegularFamily.hasDepthGE_of_mem [Fintype ι] (h : IsRegularFamily M x) (hI : ∀ i, x i ∈ I)
    (hn : n ≤ Fintype.card ι) : HasDepthGE M I n :=
  h.hasDepthGE_of_mem_radical (fun i => I.le_radical (hI i)) hn

theorem IsRegularFamily.hasDepthGE [Fintype ι] (h : IsRegularFamily M x) (hn : n ≤ Fintype.card ι) :
    HasDepthGE M (Ideal.span (Set.range x)) n :=
  h.hasDepthGE_of_mem (fun i => Ideal.subset_span ⟨i, rfl⟩) hn

namespace HasDepthGE

theorem of_le {m : ℕ} (h : HasDepthGE M I n) (hm : m ≤ n) : HasDepthGE M I m :=
  h.imp fun _ hl => ⟨hm.trans hl.1, hl.2⟩

theorem of_le_radical (h : HasDepthGE M I n) (hJ : I ≤ J.radical) : HasDepthGE M J n :=
  h.imp fun _ hl => ⟨hl.1, fun r hr => Ideal.radical_le_radical_iff.2 hJ (hl.2.1 r hr), hl.2.2⟩

theorem mono (h : HasDepthGE M I n) (hJ : I ≤ J) : HasDepthGE M J n :=
  h.of_le_radical (hJ.trans J.le_radical)

theorem pow (h : HasDepthGE M (Ideal.span (Set.range x)) n) (e : ι → ℕ) :
    HasDepthGE M (Ideal.span (Set.range fun i => x i ^ e i)) n :=
  h.of_le_radical <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun i =>
    ⟨e i, Ideal.subset_span ⟨i, rfl⟩⟩

theorem of_linearEquiv (h : HasDepthGE M I n) (e : M ≃ₗ[R] N) : HasDepthGE N I n := by
  obtain ⟨l, hn, hI, hl⟩ := h
  exact ⟨l, hn, hI, (e.isWeaklyRegular_congr l).1 hl⟩

variable (M) in
theorem of_flat [Module.Flat R M] (h : HasDepthGE R I n) : HasDepthGE M I n := by
  obtain ⟨l, hn, hI, hl⟩ := h
  exact of_linearEquiv ⟨l, hn, hI, hl.isWeaklyRegular_lTensor⟩ (TensorProduct.rid R M)

theorem exists_isSMulRegular (h : HasDepthGE M I (n + 1)) :
    ∃ r ∈ I.radical, IsSMulRegular M r ∧ HasDepthGE (QuotSMulTop r M) I n := by
  obtain ⟨_ | ⟨r, l⟩, hn, hI, hl⟩ := h
  · simp at hn
  rw [isWeaklyRegular_cons_iff] at hl
  exact ⟨r, hI r (by simp), hl.1, l, by simpa using hn, fun s hs => hI s (by simp [hs]), hl.2⟩

end HasDepthGE

namespace Koszul

structure IsAlternating₂ (a : ι → ι → M) : Prop where
  diag : ∀ i, a i i = 0
  swap : ∀ i j, a i j = -a j i

def IsAlternating (a : List ι → M) : Prop :=
  ∀ l l', IsAlternating₂ fun i j => a (l ++ i :: j :: l')

namespace IsAlternating

variable {a b : List ι → M}

theorem diag (h : IsAlternating a) (i : ι) (l : List ι) : a (i :: i :: l) = 0 := (h [] l).diag i

theorem swap (h : IsAlternating a) (i j : ι) (l : List ι) : a (i :: j :: l) = -a (j :: i :: l) :=
  (h [] l).swap i j

theorem cons (h : IsAlternating a) (i : ι) : IsAlternating fun l => a (i :: l) := fun l => h (i :: l)

theorem zero : IsAlternating fun _ : List ι => (0 : M) := fun _ _ => ⟨by simp, by simp⟩

theorem add (ha : IsAlternating a) (hb : IsAlternating b) : IsAlternating fun l => a l + b l := by
  refine fun l l' => ⟨fun i => ?_, fun i j => ?_⟩ <;> beta_reduce
  · rw [(ha l l').diag, (hb l l').diag, add_zero]
  · rw [(ha l l').swap, (hb l l').swap, neg_add]

theorem smul (h : IsAlternating a) (r : R) : IsAlternating fun l => r • a l := by
  refine fun l l' => ⟨fun i => ?_, fun i j => ?_⟩ <;> beta_reduce
  · rw [(h l l').diag, smul_zero]
  · rw [(h l l').swap, smul_neg]

theorem neg (h : IsAlternating a) : IsAlternating fun l => -a l := by
  simpa using h.smul (-1 : ℤ)

theorem sum {a : κ → List ι → M} (h : ∀ k, IsAlternating (a k)) (s : Finset κ) :
    IsAlternating fun l => ∑ k ∈ s, a k l := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons k s _ ih => simpa only [Finset.sum_cons] using (h k).add ih

theorem eq_of_insert [DecidableEq ι] (ha : IsAlternating a) (hb : IsAlternating b) {s : Finset ι}
    {t : ι} (h : ∀ l : List ι, (∀ i ∈ l, i ∈ s) → a l = b l ∧ a (t :: l) = b (t :: l)) (l : List ι)
    (hl : ∀ i ∈ l, i ∈ insert t s) : a l = b l := by
  induction l generalizing a b with
  | nil => exact (h [] (by simp)).1
  | cons i l ih =>
    rw [List.forall_mem_cons, Finset.mem_insert] at hl
    refine ih (ha.cons i) (hb.cons i) (fun l' hl' => ?_) hl.2
    obtain rfl | hi := hl.1
    · exact ⟨(h l' hl').2, by rw [ha.diag, hb.diag]⟩
    · have := h (i :: l') (List.forall_mem_cons.2 ⟨hi, hl'⟩)
      exact ⟨this.1, by rw [ha.swap, this.2, ← hb.swap]⟩

end IsAlternating

section Glue

variable [DecidableEq ι] {t : ι}

variable (t) in
def glue (a b : List ι → M) : List ι → M
  | [] => a []
  | i :: l => if i = t then if t ∈ l then 0 else b l
      else glue (fun l => a (i :: l)) (fun l => -b (i :: l)) l

theorem glue_of_notMem (a b : List ι → M) {l : List ι} (h : t ∉ l) : glue t a b l = a l := by
  induction l generalizing a b with
  | nil => rfl
  | cons i l ih =>
    rw [List.mem_cons, not_or] at h
    simp [glue, Ne.symm h.1, ih _ _ h.2]

theorem glue_zero (l : List ι) : glue t (fun _ => (0 : M)) (fun _ => 0) l = 0 := by
  induction l <;> simp [glue, *]

theorem glue_neg (a b : List ι → M) (l : List ι) :
    glue t (fun l => -a l) (fun l => -b l) l = -glue t a b l := by
  induction l generalizing a b with
  | nil => rfl
  | cons i l ih =>
    simp only [glue]
    split_ifs
    exacts [neg_zero.symm, rfl, ih _ _]

theorem isAlternating_glue {a b : List ι → M} (ha : IsAlternating a) (hb : IsAlternating b) :
    IsAlternating (glue t a b) := by
  intro l l'
  induction l generalizing a b with
  | nil =>
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · by_cases hi : i = t <;> simp [glue, hi, ha.diag, hb.diag, glue_zero]
    · by_cases hi : i = t <;> by_cases hj : j = t
      · simp [glue, hi, hj]
      · simp [glue, hi, hj, Ne.symm hj, neg_ite]
      · simp [glue, hi, hj, Ne.symm hi, neg_ite]
      · simp [glue, hi, hj, ha.swap i j, hb.swap i j, glue_neg]
  | cons k l ih =>
    by_cases hk : k = t
    · refine ⟨fun i => by simp [glue, hk, (hb l l').diag], fun i j => ?_⟩
      simp [glue, hk, neg_ite, (hb l l').swap i j, or_left_comm]
    · simpa [glue, hk] using ih (ha.cons k) (hb.cons k).neg

end Glue

theorem exists_boundary_of_finset (h : IsRegularFamily M x) (s : Finset ι) {a : List ι → M}
    (ha : IsAlternating a) (h₀ : ∃ c : ι → M, a [] = ∑ j ∈ s, x j • c j)
    (hd : ∀ l : List ι, (∀ i ∈ l, i ∈ s) → ∑ j ∈ s, x j • a (j :: l) = 0) (m : M) :
    ∃ b : List ι → M, IsAlternating b ∧ b [] = m ∧
      ∀ l : List ι, (∀ i ∈ l, i ∈ s) → a l = ∑ j ∈ s, x j • b (j :: l) := by
  classical
  induction s using Finset.induction generalizing a m with
  | empty =>
    refine ⟨fun l => if l = [] then m else 0, fun _ _ => ⟨by simp, by simp⟩, rfl, ?_⟩
    rintro (_ | ⟨i, l⟩) hl
    · simpa using h₀
    · simpa using hl i
  | insert t s ht ih =>
    simp only [Finset.sum_insert ht] at h₀ hd
    obtain ⟨c, hc⟩ := h₀
    obtain ⟨b₁, hb₁, hm₁, h₁⟩ := ih (ha.cons t)
      (h.exists_eq_sum ht (a := fun j => -a [j])
        (by simpa [eq_neg_iff_add_eq_zero] using hd [] (by simp)))
      (fun l hl => by simpa [ha.diag, ha.swap t] using hd (t :: l) (by grind)) (-c t)
    obtain ⟨b₂, hb₂, hm₂, h₂⟩ := ih (ha.add (hb₁.smul (x t))) ⟨c, by simp [hc, hm₁]⟩
      (fun l hl => by
        rw [← hd l (by grind), h₁ l hl, add_comm, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by module) m
    have hb := isAlternating_glue (t := t) hb₂ hb₁.neg
    refine ⟨_, hb, hm₂, ha.eq_of_insert (.sum (fun j => (hb.cons j).smul (x j)) _) fun l hl => ?_⟩
    have htl : t ∉ l := fun e => ht (hl t e)
    simp only [Finset.sum_insert ht]
    constructor
    · rw [Finset.sum_congr rfl fun j hj => by rw [glue_of_notMem _ _ (l := j :: l) (by grind)],
        ← h₂ l hl]
      simp [glue, htl]
    · rw [hb.diag, smul_zero, zero_add, h₁ l hl]
      exact Finset.sum_congr rfl fun j hj => by simp [glue, htl, ne_of_mem_of_not_mem hj ht]

section Chain

variable [Fintype ι]

theorem exists_boundary (h : IsRegularFamily M x) (a : List ι → M) (h₀ : a [] = 0)
    (ha : IsAlternating a) (hd : ∀ l, ∑ j, x j • a (j :: l) = 0) :
    ∃ b : List ι → M, IsAlternating b ∧ ∀ l, a l = ∑ j, x j • b (j :: l) := by
  obtain ⟨b, hb, -, e⟩ := exists_boundary_of_finset h .univ ha ⟨0, by simpa⟩ (fun l _ => hd l) 0
  exact ⟨b, hb, fun l => e l (by simp)⟩

theorem chain_one (h : IsRegularFamily M x) {a : ι → M} (hd : ∑ i, x i • a i = 0) :
    ∃ b : ι → ι → M, IsAlternating₂ b ∧ ∀ j, a j = ∑ i, x i • b i j := by
  obtain ⟨b, hb, e⟩ := exists_boundary h (fun | [i] => a i | _ => 0) rfl
    (by rintro (_ | ⟨_, _ | _⟩) _ <;> exact ⟨by simp, by simp⟩) (by rintro (_ | _) <;> simp [hd])
  exact ⟨fun i j => b [i, j], hb [] [], fun j => e [j]⟩

theorem mem_span_of_sum_eq_zero (h : IsRegularFamily R x) {a : ι → R} (hd : ∑ i, x i * a i = 0)
    (j : ι) : a j ∈ Ideal.span (Set.range x) := by
  obtain ⟨b, -, e⟩ := chain_one h hd
  exact e j ▸ Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

end Chain

variable (x) in
def coboundary (a : List ι → M) : List ι → M
  | [] => 0
  | i :: l => x i • a l - coboundary (fun l => a (i :: l)) l

theorem coboundary_sub (a b : List ι → M) (l : List ι) :
    coboundary x (fun l => a l - b l) l = coboundary x a l - coboundary x b l := by
  induction l generalizing a b with
  | nil => simp [coboundary]
  | cons i l ih => simp only [coboundary, ih]; module

theorem coboundary_map (f : M →ₗ[R] N) (a : List ι → M) (l : List ι) :
    coboundary x (fun l => f (a l)) l = f (coboundary x a l) := by
  induction l generalizing a <;> simp [coboundary, *]

theorem coboundary_smul (r : R) (a : List ι → M) (l : List ι) :
    coboundary x (fun l => r • a l) l = r • coboundary x a l :=
  coboundary_map (LinearMap.lsmul R M r) a l

theorem coboundary_coboundary (a : List ι → M) (l : List ι) :
    coboundary x (coboundary x a) l = 0 := by
  induction l generalizing a <;> simp [coboundary, coboundary_sub, coboundary_smul, *]

theorem coboundary_congr {a b : List ι → M} {l : List ι}
    (h : ∀ l' : List ι, l'.length + 1 = l.length → a l' = b l') :
    coboundary x a l = coboundary x b l := by
  induction l generalizing a b with
  | nil => rfl
  | cons i l ih => rw [coboundary, coboundary, h l rfl, ih fun l' hl' => h (i :: l') (by simpa)]

theorem exists_smul_eq_coboundary {a : List ι → M}
    (hd : ∀ l : List ι, l.length = n + 1 → coboundary x a l = 0) {r : R}
    (hr : r ∈ Ideal.span (Set.range x)) :
    ∃ b : List ι → M, ∀ l : List ι, l.length = n → r • a l = coboundary x b l := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨i, rfl⟩ := hr
    exact ⟨fun l => a (i :: l), fun l hl => sub_eq_zero.1 (hd (i :: l) (by simpa))⟩
  | zero => exact ⟨coboundary x a, by simp [coboundary_coboundary]⟩
  | add r s _ _ hr hs =>
    obtain ⟨⟨b, hb⟩, c, hc⟩ := hr, hs
    refine ⟨fun l => b l - (-1 : R) • c l, fun l hl => ?_⟩
    rw [coboundary_sub, coboundary_smul, ← hb l hl, ← hc l hl]
    module
  | smul s r _ hr =>
    obtain ⟨b, hb⟩ := hr
    exact ⟨fun l => s • b l, fun l hl => by rw [coboundary_smul, ← hb l hl, smul_assoc]⟩

theorem exists_coboundary (h : HasDepthGE M (Ideal.span (Set.range x)) (n + 1)) (a : List ι → M)
    (hd : ∀ l : List ι, l.length = n + 1 → coboundary x a l = 0) :
    ∃ b : List ι → M, ∀ l : List ι, l.length = n → a l = coboundary x b l := by
  induction n using Nat.strong_induction_on generalizing M with | _ n ih
  obtain ⟨r, ⟨k, hk⟩, hr, hq⟩ := h.exists_isSMulRegular
  obtain ⟨b, hb⟩ := exists_smul_eq_coboundary hd hk
  clear hk
  induction k generalizing b with
  | zero => exact ⟨b, by simpa using hb⟩
  | succ k ihk =>
    simp only [pow_succ', mul_smul] at hb
    obtain _ | n := n
    · refine ihk b fun l hl => hr ?_
      obtain rfl := List.length_eq_zero_iff.1 hl
      simpa [coboundary] using hb [] rfl
    let q := (r • ⊤ : Submodule R M).mkQ
    have hq0 (m : M) : q m = 0 ↔ ∃ m', r • m' = m := by
      simp [q, Submodule.mem_smul_pointwise_iff_exists]
    obtain ⟨c, hc⟩ := ih n n.lt_succ_self hq (fun l => q (b l)) fun l hl => by
      rw [coboundary_map, hq0]
      exact ⟨_, hb l hl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mkQ_surjective _).comp_left c
    have (l : List ι) (hl : l.length = n) : ∃ m, r • m = b l - coboundary x c l := by
      rw [← hq0, map_sub, ← coboundary_map, sub_eq_zero]
      exact hc l hl
    choose! b' hb' using this
    refine ihk b' fun l hl => hr ?_
    beta_reduce
    rw [← coboundary_smul, coboundary_congr fun l' hl' => hb' l' (by omega), coboundary_sub,
      coboundary_coboundary, sub_zero, hb l hl]

theorem cochain_zero (h : HasDepthGE M (Ideal.span (Set.range x)) 1) {m : M}
    (hd : ∀ i, x i • m = 0) : m = 0 := by
  obtain ⟨b, e⟩ := exists_coboundary h (fun _ => m) fun | [i], _ => by simp [coboundary, hd]
  exact e [] rfl

theorem cochain_one (h : HasDepthGE M (Ideal.span (Set.range x)) 2) {a : ι → M}
    (hd : ∀ i j, x i • a j = x j • a i) : ∃ m : M, ∀ i, a i = x i • m := by
  obtain ⟨b, e⟩ := exists_coboundary h (fun | [i] => a i | _ => 0)
    fun | [i, j], _ => by simp [coboundary, hd i j]
  exact ⟨b [], fun i => by simpa [coboundary] using e [i] rfl⟩

theorem cochain_two (h : HasDepthGE M (Ideal.span (Set.range x)) 3) {a : ι → ι → M}
    (hd : ∀ i j k, x i • a j k - x j • a i k + x k • a i j = 0) :
    ∃ b : ι → M, ∀ i j, a i j = x i • b j - x j • b i := by
  obtain ⟨b, e⟩ := exists_coboundary h (fun | [i, j] => a i j | _ => 0)
    fun | [i, j, k], _ => by simpa [coboundary, ← sub_add] using hd i j k
  exact ⟨fun i => b [i], fun i j => by simpa [coboundary] using e [i, j] rfl⟩

theorem cochain_three (h : HasDepthGE M (Ideal.span (Set.range x)) 4) {a : ι → ι → ι → M}
    (hd : ∀ i j k l, x i • a j k l - x j • a i k l + x k • a i j l - x l • a i j k = 0) :
    ∃ b : ι → ι → M, ∀ i j k, a i j k = x i • b j k - x j • b i k + x k • b i j := by
  obtain ⟨b, e⟩ := exists_coboundary h (fun | [i, j, k] => a i j k | _ => 0)
    fun | [i, j, k, l], _ => by simpa [coboundary, ← sub_add, ← sub_sub] using hd i j k l
  exact ⟨fun i j => b [i, j], fun i j k => by simpa [coboundary, ← sub_add] using e [i, j, k] rfl⟩

end Koszul

end MainClauses.AnabelianReciprocity.Tower
