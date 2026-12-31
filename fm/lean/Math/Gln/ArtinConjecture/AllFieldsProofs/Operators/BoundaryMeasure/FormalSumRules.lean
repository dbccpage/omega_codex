import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Filter Function IsLocalRing
namespace ArtinAllFieldsProofs.FiniteSubmoduleSum
open ArtinAllFields.EF.Op

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {ι κ M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M']

def Tends0 (B : Submodule Λ M) (x : ι → M) : Prop := ∀ n : ℕ, ∀ᶠ i in cofinite, x i ∈ maximalIdeal Λ ^ n • B

def SumIn (B : Submodule Λ M) (x : ι → M) (y : M) : Prop := ∀ n : ℕ, ∀ᶠ s in atTop, y - ∑ i ∈ s, x i ∈ maximalIdeal Λ ^ n • B

theorem pow_zero_smul (B : Submodule Λ M) : maximalIdeal Λ ^ 0 • B = B := by simp

theorem pow_smul_mono {B B' : Submodule Λ M} (le : B ≤ B') (n : ℕ) : maximalIdeal Λ ^ n • B ≤ maximalIdeal Λ ^ n • B' :=
  Submodule.smul_mono le_rfl le

theorem eq_of_sub_mem [IsNoetherianRing Λ] {B : Submodule Λ M} (hB : B.FG) {y y' : M}
    (h : ∀ n : ℕ, y - y' ∈ maximalIdeal Λ ^ n • B) : y = y' := by
  have : Module.Finite Λ B := Module.Finite.iff_fg.2 hB
  have m : y - y' ∈ B := pow_zero_smul B ▸ h 0
  have H : IsHausdorff (maximalIdeal Λ) B := inferInstance
  have z : (⟨y - y', m⟩ : B) = 0 := H.haus' _ fun n => SModEq.zero.2 ((Submodule.mem_smul_top_iff _ _ _).2 (h n))
  exact sub_eq_zero.1 (congrArg Subtype.val z)

namespace Tends0
variable {B B' : Submodule Λ M} {x x' : ι → M}

theorem mono (h : Tends0 B x) (le : B ≤ B') : Tends0 B' x := fun n => (h n).mono fun _ k => pow_smul_mono le n k

theorem smul (h : Tends0 B x) (r : ι → Λ) : Tends0 B (fun i => r i • x i) := fun n => (h n).mono fun i k => Submodule.smul_mem _ (r i) k

theorem add (h : Tends0 B x) (k : Tends0 B x') : Tends0 B (fun i => x i + x' i) :=
  fun n => ((h n).and (k n)).mono fun _ a => add_mem a.1 a.2

theorem map (h : Tends0 B x) (f : M →ₗ[Λ] M') : Tends0 (B.map f) (fun i => f (x i)) :=
  fun n => (h n).mono fun _ k => by
    rw [← Submodule.map_smul'']
    exact Submodule.mem_map_of_mem k

theorem comp (h : Tends0 B x) {e : κ → ι} (he : Injective e) : Tends0 B (fun j => x (e j)) :=
  fun n => he.tendsto_cofinite.eventually (h n)

theorem exists_mem (h : Tends0 B x) (hB : B.FG) (t : Finset M) :
    ∃ C : Submodule Λ M, C.FG ∧ B ≤ C ∧ (∀ i, x i ∈ C) ∧ ∀ y ∈ t, y ∈ C := by
  have f := eventually_cofinite.1 (h 0)
  refine ⟨B ⊔ Submodule.span Λ ↑(f.toFinset.image x ∪ t), hB.sup (Submodule.fg_span (Finset.finite_toSet _)), le_sup_left, fun i => ?_,
    fun y hy => Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _ hy)))⟩
  by_cases m : x i ∈ maximalIdeal Λ ^ 0 • B
  · exact Submodule.mem_sup_left (pow_zero_smul B ▸ m)
  · exact Submodule.mem_sup_right (Submodule.subset_span
      (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (f.mem_toFinset.2 m)))))

theorem exists_sumIn [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] (h : Tends0 B x) (hB : B.FG) : ∃ y, SumIn B x y := by
  have : Module.Finite Λ B := Module.Finite.iff_fg.2 hB
  have pc : IsPrecomplete (maximalIdeal Λ) B := AdicCompletion.of_surjective_iff.1 fun y => by
    obtain ⟨y, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite (maximalIdeal Λ) B y
    change _ ∈ LinearMap.range (AdicCompletion.of (maximalIdeal Λ) B)
    induction y with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul a b =>
      obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal Λ) Λ a
      exact ⟨a • b, rfl⟩
  let t : ℕ → Finset ι := fun n => (Finset.range (n + 1)).biUnion fun m => (eventually_cofinite.1 (h m)).toFinset
  have out : ∀ (n : ℕ) (i : ι), i ∉ t n → x i ∈ maximalIdeal Λ ^ n • B := fun n i hi => by
    by_contra c
    exact hi (Finset.mem_biUnion.2 ⟨n, Finset.self_mem_range_succ n, (eventually_cofinite.1 (h n)).mem_toFinset.2 c⟩)
  have mono : ∀ {m n : ℕ}, m ≤ n → t m ⊆ t n := fun l =>
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_subset_range.2 (Nat.add_le_add_right l 1))
  have diff : ∀ (n : ℕ) (s : Finset ι), t n ⊆ s → ∑ i ∈ s, x i - ∑ i ∈ t n, x i ∈ maximalIdeal Λ ^ n • B := fun n s hs => by
    rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
    exact sum_mem fun i hi => out n i (Finset.mem_sdiff.1 hi).2
  have w : ∀ n : ℕ, ∑ i ∈ t n, x i - ∑ i ∈ t 0, x i ∈ B := fun n => pow_zero_smul B ▸ diff 0 (t n) (mono (Nat.zero_le n))
  obtain ⟨L, hL⟩ := pc.prec (f := fun n => (⟨_, w n⟩ : B)) fun {m n} l => SModEq.sub_mem.2 <| (Submodule.mem_smul_top_iff _ _ _).2 <| by
    rw [Submodule.coe_sub, sub_sub_sub_cancel_right, ← neg_sub]
    exact neg_mem (diff m (t n) (mono l))
  refine ⟨∑ i ∈ t 0, x i + L.1, fun n => eventually_atTop.2 ⟨t n, fun s hs => ?_⟩⟩
  have a := (Submodule.mem_smul_top_iff _ _ _).1 (SModEq.sub_mem.1 (hL n))
  rw [Submodule.coe_sub] at a
  convert sub_mem (neg_mem a) (diff n s hs) using 1
  simp only
  abel

theorem exists_formalSum [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] (h : Tends0 B x) (hB : B.FG) : ∃ y, FSum Λ x y :=
  (h.exists_sumIn hB).imp fun _ k => ⟨B, hB, k⟩

end Tends0

namespace SumIn
variable {B B' : Submodule Λ M} {x x' : ι → M} {y y' : M}

theorem mono (h : SumIn B x y) (le : B ≤ B') : SumIn B' x y := fun n => (h n).mono fun _ k => pow_smul_mono le n k

theorem fsum (h : SumIn B x y) (hB : B.FG) : FSum Λ x y := ⟨B, hB, h⟩

theorem add (h : SumIn B x y) (k : SumIn B x' y') : SumIn B (fun i => x i + x' i) (y + y') :=
  fun n => ((h n).and (k n)).mono fun s a => by
    rw [Finset.sum_add_distrib, add_sub_add_comm]
    exact add_mem a.1 a.2

theorem tends0 (h : SumIn B x y) : Tends0 B x := fun n => by
  obtain ⟨s₀, hs⟩ := eventually_atTop.1 (h n)
  refine eventually_cofinite.2 (s₀.finite_toSet.subset fun i hi => ?_)
  by_contra c
  have c' : i ∉ s₀ := fun m => c (Finset.mem_coe.2 m)
  refine hi ?_
  have := sub_mem (hs s₀ le_rfl) (hs (insert i s₀) (Finset.subset_insert _ _))
  rw [Finset.sum_insert c'] at this
  convert this using 1
  abel

end SumIn

section rules
variable {x x' : ι → M} {y y' : M}

theorem formalSum_iff_exists_fg_sumIn : FSum Λ x y ↔ ∃ B : Submodule Λ M, B.FG ∧ SumIn B x y := Iff.rfl

theorem formalSum_unique₃ [IsNoetherianRing Λ] (h : FSum Λ x y) (h' : FSum Λ x y') : y = y' := by
  obtain ⟨B, hB, h⟩ := h
  obtain ⟨B', hB', h'⟩ := h'
  refine eq_of_sub_mem (hB.sup hB') fun n => ?_
  obtain ⟨s, a, b⟩ := ((h n).and (h' n)).exists
  have := sub_mem (pow_smul_mono (le_sup_left : B ≤ B ⊔ B') n a) (pow_smul_mono (le_sup_right : B' ≤ B ⊔ B') n b)
  rwa [sub_sub_sub_cancel_right] at this

theorem exists_fg_sumIn_mem_of_formalSum (h : FSum Λ x y) : ∃ B : Submodule Λ M, B.FG ∧ SumIn B x y ∧ y ∈ B ∧ ∀ i, x i ∈ B := by
  obtain ⟨B, hB, h⟩ := h
  obtain ⟨C, hC, le, mx, mt⟩ := (SumIn.tends0 h).exists_mem hB {y}
  exact ⟨C, hC, SumIn.mono h le, mt y (Finset.mem_singleton_self y), mx⟩

theorem sumIn_of_formalSum_of_tendsto_zero [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] {B : Submodule Λ M} (hB : B.FG)
    (t : Tends0 B x) (h : FSum Λ x y) : SumIn B x y := by
  obtain ⟨z, hz⟩ := t.exists_sumIn hB
  exact formalSum_unique₃ h ⟨B, hB, hz⟩ ▸ hz

theorem formalSum_congr₂ (h : FSum Λ x y) (e : ∀ i, x' i = x i) : FSum Λ x' y := (funext e : x' = x) ▸ h

theorem formalSum_of_finite_support (s : Finset ι) (h : ∀ i ∉ s, x i = 0) : FSum Λ x (∑ i ∈ s, x i) :=
  ⟨⊥, Submodule.fg_bot, fun n => eventually_atTop.2 ⟨s, fun t ht => by
    rw [Finset.sum_subset ht fun i _ hi => h i hi, sub_self]
    exact zero_mem _⟩⟩

theorem formalSum_zero₃ : FSum Λ (fun _ : ι => (0 : M)) 0 := by
  simpa using formalSum_of_finite_support (Λ := Λ) (x := fun _ : ι => (0 : M)) ∅ fun _ _ => rfl

theorem formalSum_add₃ (h : FSum Λ x y) (k : FSum Λ x' y') : FSum Λ (fun i => x i + x' i) (y + y') := by
  obtain ⟨B, hB, h⟩ := h
  obtain ⟨B', hB', k⟩ := k
  exact ((SumIn.mono h le_sup_left).add (SumIn.mono k le_sup_right)).fsum (hB.sup hB')

theorem formalSum_map_linear (h : FSum Λ x y) (f : M →ₗ[Λ] M') : FSum Λ (fun i => f (x i)) (f y) := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B.map f, hB.map f, fun n => (h n).mono fun s k => ?_⟩
  rw [← map_sum, ← map_sub, ← Submodule.map_smul'']
  exact Submodule.mem_map_of_mem k

theorem formalSum_smul (h : FSum Λ x y) (r : Λ) : FSum Λ (fun i => r • x i) (r • y) := formalSum_map_linear h (LinearMap.lsmul Λ M r)

theorem formalSum_neg₂ (h : FSum Λ x y) : FSum Λ (fun i => -x i) (-y) := formalSum_map_linear h (-LinearMap.id)

theorem formalSum_sub₂ (h : FSum Λ x y) (k : FSum Λ x' y') : FSum Λ (fun i => x i - x' i) (y - y') := by
  simpa only [sub_eq_add_neg] using formalSum_add₃ h (formalSum_neg₂ k)

theorem formalSum_finset_sum₃ (S : Finset κ) {x : κ → ι → M} {y : κ → M} (h : ∀ j ∈ S, FSum Λ (x j) (y j)) :
    FSum Λ (fun i => ∑ j ∈ S, x j i) (∑ j ∈ S, y j) := by
  induction S using Finset.induction_on with
  | empty => simpa using formalSum_zero₃ (Λ := Λ) (ι := ι) (M := M)
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact formalSum_add₃ (h a (Finset.mem_insert_self a T)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem formalSum_comp_injective (h : FSum Λ x y) {e : κ → ι} (he : Injective e) (h0 : ∀ i ∉ Set.range e, x i = 0) :
    FSum Λ (fun j => x (e j)) y := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun n => ?_⟩
  obtain ⟨s₀, hs⟩ := eventually_atTop.1 (h n)
  refine eventually_atTop.2 ⟨s₀.preimage e he.injOn, fun t ht => ?_⟩
  have le : s₀ ≤ t.image e ∪ s₀.filter (fun i => i ∉ Set.range e) := fun i hi => by
    by_cases m : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := m
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (ht (Finset.mem_preimage.2 hi)))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, m⟩)
  have := hs _ le
  rwa [← Finset.sum_subset Finset.subset_union_left (fun i hi hi' =>
    h0 i (Finset.mem_filter.1 ((Finset.mem_union.1 hi).resolve_left hi')).2), Finset.sum_image he.injOn] at this

theorem formalSum_comp_equiv (h : FSum Λ x y) (e : κ ≃ ι) : FSum Λ (fun j => x (e j)) y :=
  formalSum_comp_injective h e.injective fun i hi => absurd ⟨e.symm i, e.apply_symm_apply i⟩ hi

variable [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]

theorem exists_formalSum_row {x : ι × κ → M} (h : FSum Λ x y) (i : ι) : ∃ z, FSum Λ (fun j => x (i, j)) z := by
  obtain ⟨B, hB, h⟩ := h
  exact ((SumIn.tends0 h).comp (Prod.mk_right_injective i)).exists_formalSum hB

theorem formalSum_fubini {x : ι × κ → M} {z : ι → M} (h : FSum Λ x y) (hz : ∀ i, FSum Λ (fun j => x (i, j)) (z i)) : FSum Λ z y := by
  obtain ⟨B, hB, h⟩ := h
  have row : ∀ i, SumIn B (fun j => x (i, j)) (z i) := fun i =>
    sumIn_of_formalSum_of_tendsto_zero hB ((SumIn.tends0 h).comp (Prod.mk_right_injective i)) (hz i)
  refine ⟨B, hB, fun n => ?_⟩
  obtain ⟨s₀, hs⟩ := eventually_atTop.1 (h n)
  refine eventually_atTop.2 ⟨s₀.image Prod.fst, fun u hu => ?_⟩
  choose t ht ht' using fun i => ((row i n).and (eventually_ge_atTop (s₀.image Prod.snd))).exists
  have le : s₀ ≤ u.biUnion fun i => {i} ×ˢ t i := fun ij hij => Finset.mem_biUnion.2 ⟨ij.1, hu (Finset.mem_image_of_mem _ hij),
    Finset.mem_product.2 ⟨Finset.mem_singleton_self _, ht' ij.1 (Finset.mem_image_of_mem _ hij)⟩⟩
  have a := hs _ le
  rw [Finset.sum_biUnion fun i _ j _ ne => Finset.disjoint_left.2 fun ij hi hj =>
    ne ((Finset.mem_singleton.1 (Finset.mem_product.1 hi).1).symm.trans (Finset.mem_singleton.1 (Finset.mem_product.1 hj).1))] at a
  simp only [Finset.sum_product, Finset.sum_singleton] at a
  convert sub_mem a (sum_mem (t := u) fun i _ => ht i) using 1
  rw [Finset.sum_sub_distrib]
  abel

end rules

section products
variable {A : Type} [CommRing A] [Algebra Λ A]

theorem mul_mem_smul_left {I : Ideal Λ} {B B' : Submodule Λ A} {a b : A} (ha : a ∈ I • B) (hb : b ∈ B') : a * b ∈ I • (B * B') := by
  refine Submodule.smul_induction_on ha (fun r hr c hc => ?_) fun c d k l => ?_
  · rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (Submodule.mul_mem_mul hc hb)
  · rw [add_mul]
    exact add_mem k l

theorem mul_mem_smul_right {I : Ideal Λ} {B B' : Submodule Λ A} {a b : A} (ha : a ∈ B) (hb : b ∈ I • B') : a * b ∈ I • (B * B') := by
  rw [mul_comm a b, mul_comm B B']
  exact mul_mem_smul_left hb ha

theorem mul_sub_mul_mem {I : Ideal Λ} {B B' : Submodule Λ A} {a a' b b' : A} (h : a - a' ∈ I • B) (hb : b ∈ B') (ha : a' ∈ B)
    (k : b - b' ∈ I • B') : a * b - a' * b' ∈ I • (B * B') := by
  have := add_mem (mul_mem_smul_left h hb) (mul_mem_smul_right ha k)
  convert this using 1
  ring

theorem prod_fg {P : Type} (S : Finset P) {B : P → Submodule Λ A} (hB : ∀ v ∈ S, (B v).FG) : (∏ v ∈ S, B v).FG :=
  Finset.prod_induction B (fun C => C.FG) (fun _ _ h k => h.mul k) (by rw [Submodule.one_eq_span]; exact Submodule.fg_span (Set.finite_singleton _)) hB

theorem prod_mem_prod {P : Type} (S : Finset P) {B : P → Submodule Λ A} {a : P → A} (h : ∀ v ∈ S, a v ∈ B v) :
    ∏ v ∈ S, a v ∈ ∏ v ∈ S, B v := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one_mem_one
  | insert v T hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv]
    exact Submodule.mul_mem_mul (h v (Finset.mem_insert_self v T)) (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
where
  one_mem_one : (1 : A) ∈ (1 : Submodule Λ A) := Submodule.one_le.1 le_rfl

theorem prod_sub_prod_mem {P : Type} (S : Finset P) {I : Ideal Λ} {B : P → Submodule Λ A} {a b : P → A}
    (h : ∀ v ∈ S, a v - b v ∈ I • B v) (ha : ∀ v ∈ S, a v ∈ B v) (hb : ∀ v ∈ S, b v ∈ B v) :
    ∏ v ∈ S, a v - ∏ v ∈ S, b v ∈ I • ∏ v ∈ S, B v := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    simp only [Finset.prod_insert hv]
    refine mul_sub_mul_mem (h v (Finset.mem_insert_self v T)) (prod_mem_prod T fun w hw => ha w (Finset.mem_insert_of_mem hw))
      (hb v (Finset.mem_insert_self v T)) ?_
    exact ih (fun w hw => h w (Finset.mem_insert_of_mem hw)) (fun w hw => ha w (Finset.mem_insert_of_mem hw))
      fun w hw => hb w (Finset.mem_insert_of_mem hw)

theorem tends0_prod {P : Type} [Fintype P] {ι : P → Type} {J : Type} {e : J → ∀ v, ι v} (he : Injective e)
    {B : P → Submodule Λ A} {x : ∀ v, ι v → A} (h : ∀ v, Tends0 (B v) (x v)) (m : ∀ v i, x v i ∈ B v) :
    Tends0 (∏ v, B v) (fun j => ∏ v, x v (e j v)) := fun n => by
  refine eventually_cofinite.2 (((Set.Finite.pi' fun v => eventually_cofinite.1 (h v n)).preimage he.injOn).subset fun j hj => ?_)
  intro v
  by_contra c
  refine hj ?_
  change ¬¬ x v (e j v) ∈ _ at c
  rw [not_not] at c
  have := prod_sub_prod_mem Finset.univ (I := maximalIdeal Λ ^ n) (a := fun w => x w (e j w)) (b := update (fun w => x w (e j w)) v 0)
    (B := B) (fun w _ => ?_) (fun w _ => m w _) (fun w _ => ?_)
  · have z : ∏ w, update (fun w => x w (e j w)) v 0 w = 0 := Finset.prod_eq_zero (Finset.mem_univ v) (update_self ..)
    rwa [z, sub_zero] at this
  · rcases eq_or_ne w v with rfl | ne
    · rwa [update_self, sub_zero]
    · rw [update_of_ne ne, sub_self]
      exact zero_mem _
  · rcases eq_or_ne w v with rfl | ne
    · rw [update_self]
      exact zero_mem _
    · rw [update_of_ne ne]
      exact m w _

variable [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]

theorem formalSum_mul {x : ι → A} {x' : κ → A} {y y' : A} (h : FSum Λ x y) (k : FSum Λ x' y') :
    FSum Λ (fun ij : ι × κ => x ij.1 * x' ij.2) (y * y') := by
  obtain ⟨B, hB, h, hy, hx⟩ := exists_fg_sumIn_mem_of_formalSum h
  obtain ⟨B', hB', k, hy', hx'⟩ := exists_fg_sumIn_mem_of_formalSum k
  have t : Tends0 (B * B') fun ij : ι × κ => x ij.1 * x' ij.2 := fun n => by
    refine eventually_cofinite.2 (((eventually_cofinite.1 (h.tends0 n)).prod (eventually_cofinite.1 (k.tends0 n))).subset fun ij hij => ?_)
    exact Set.mem_prod.2 ⟨fun c => hij (mul_mem_smul_left c (hx' _)), fun c => hij (mul_mem_smul_right (hx _) c)⟩
  obtain ⟨z, hz⟩ := t.exists_sumIn (hB.mul hB')
  refine (eq_of_sub_mem (hB.mul hB') fun n => ?_ : z = y * y') ▸ hz.fsum (hB.mul hB')
  obtain ⟨w₀, hw⟩ := eventually_atTop.1 (hz n)
  obtain ⟨s, a, hs⟩ := ((h n).and (eventually_ge_atTop (w₀.image Prod.fst))).exists
  obtain ⟨u, b, hu⟩ := ((k n).and (eventually_ge_atTop (w₀.image Prod.snd))).exists
  have c := hw (s ×ˢ u) fun ij hij => Finset.mem_product.2 ⟨hs (Finset.mem_image_of_mem _ hij), hu (Finset.mem_image_of_mem _ hij)⟩
  rw [Finset.sum_product, ← Finset.sum_mul_sum] at c
  have d := mul_sub_mul_mem a hy' (sum_mem fun i _ => hx i) b
  convert sub_mem c d using 1
  abel

theorem formalSum_pi_prod {P : Type} [Fintype P] {ι : P → Type} {x : ∀ v, ι v → A} {y : P → A} (h : ∀ v, FSum Λ (x v) (y v)) :
    FSum Λ (fun i : ∀ v, ι v => ∏ v, x v (i v)) (∏ v, y v) := by
  choose B hB hs hy hx using fun v => exists_fg_sumIn_mem_of_formalSum (h v)
  have fg := prod_fg Finset.univ fun v _ => hB v
  obtain ⟨z, hz⟩ := (tends0_prod (J := ∀ v, ι v) (e := fun i => i) injective_id (fun v => (hs v).tends0) hx).exists_sumIn fg
  refine (eq_of_sub_mem fg fun n => ?_ : z = ∏ v, y v) ▸ hz.fsum fg
  obtain ⟨w₀, hw⟩ := eventually_atTop.1 (hz n)
  choose s a hs' using fun v => ((hs v n).and (eventually_ge_atTop (w₀.image fun i => i v))).exists
  have c := hw (Fintype.piFinset s) fun i hi => Fintype.mem_piFinset.2 fun v => hs' v (Finset.mem_image_of_mem _ hi)
  rw [← Finset.prod_univ_sum] at c
  have d := prod_sub_prod_mem Finset.univ (fun v _ => a v) (fun v _ => hy v) fun v _ => sum_mem fun i _ => hx v i
  convert sub_mem c d using 1
  abel

end products

section Bd
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra Λ A] [Algebra (Witt p) Λ] [Fact (7 ≤ p)] {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L]

theorem bd_witt (𝔟 : Bd Λ A L) (w : Witt p) (z : 𝔟.E.𝔸 𝔟.Λ₀) :
    𝔟.φ (algebraMap (Witt p) 𝔟.Λ₀ w • z) = algebraMap (Witt p) Λ w • 𝔟.φ z := by
  rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply 𝔟.Λ₀ (ArtinSoluble.Iwasawa 𝔟.Λ₀ 𝔟.G), 𝔟.φ_eq, 𝔟.φ₀_witt, ← Algebra.smul_def]

theorem bd_mem (𝔟 : Bd Λ A L) (n : ℕ) : ∃ e : ℕ, ∀ z : 𝔟.E.𝔸 𝔟.Λ₀,
    (∃ r, z - algebraMap _ _ (𝔟.E.T 𝔟.Λ₀ ^ n * r) ∈ 𝔟.E.𝕀 𝔟.Λ₀ ^ e) → 𝔟.φ z ∈ maximalIdeal Λ ^ n • Submodule.span Λ ({1} : Set A) := by
  obtain ⟨e, he⟩ := 𝔟.nil
  refine ⟨e, fun z ⟨r, hr⟩ => ?_⟩
  have q := RingHom.mem_ker.1 (he hr)
  rw [map_sub, sub_eq_zero, 𝔟.φ_eq, Algebra.algebraMap_eq_smul_one, map_mul, map_pow] at q
  rw [q]
  exact Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow 𝔟.small n)) (Submodule.mem_span_singleton_self 1)

theorem formalSum_map_of_wSum (𝔟 : Bd Λ A L) {x : ι → 𝔟.E.𝔸 𝔟.Λ₀} {y : 𝔟.E.𝔸 𝔟.Λ₀} (h : HasAdicSumModPowers x y) :
    FSum Λ (fun i => 𝔟.φ (x i)) (𝔟.φ y) := by
  refine ⟨Submodule.span Λ {1}, Submodule.fg_span (Set.finite_singleton _), fun n => ?_⟩
  obtain ⟨e, he⟩ := bd_mem 𝔟 n
  refine (h e n).mono fun s k => ?_
  rw [← map_sum, ← map_sub]
  exact he _ k

end Bd

end ArtinAllFieldsProofs.FiniteSubmoduleSum
