import Gln.GaussianModel.AllRanks.Variety.SystemProducts

noncomputable section

namespace Grand.Volume

open GaussianFoundations.Laurent QuaternionForms Variety Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {S T A B U V : Finset F} {Λ c : ℝ} {q x y : F} {Y Z : Submodule Kᵐᵒᵖ F}

scoped instance (priority := 90) instDecidableEq_gaussianModel : DecidableEq F := Classical.decEq F

def Sep (S T : Finset F) : Prop := ∀ s ∈ S, ∀ t ∈ T, s ⫫ t

theorem sep_iff : Sep S T ↔ ((↑) : S → F) ⫫ ((↑) : T → F) := by
  exact ⟨fun h => pi_apart.2 fun s => .symm (pi_apart.2 fun t => (h s s.2 t t.2).symm), fun h s m t n => ((h.apply ⟨s, m⟩).symm.apply ⟨t, n⟩).symm⟩

@[simp] theorem sep_union : Sep (S ∪ T) U ↔ Sep S U ∧ Sep T U := Finset.forall_mem_union

@[simp] theorem sep_union' : Sep U (S ∪ T) ↔ Sep U S ∧ Sep U T := by simp only [Sep, Finset.forall_mem_union, forall_and]

theorem copy_mul (g : 𝔖) (S T : Finset F) : g • (S * T) = g • S * g • T := Finset.image_mul (MulSemiringAction.toRingHom 𝔖 F g)

theorem copy_eq {g : 𝔖} (h : ∀ s ∈ S, g • s = s) : g • S = S := (Finset.image_congr h).trans Finset.image_id'

namespace Sep

@[symm] theorem symm (h : Sep S T) : Sep T S := fun t m s n => (h s n t m).symm

theorem mul (h : Sep S U) (k : Sep T U) : Sep (S * T) U := Finset.forall_mem_image₂.2 fun s m t n u l => (h s m u l).mul (k t n u l)

theorem copy (h : Sep S T) (g : 𝔖) : Sep (g • S) (g • T) := by simpa [Sep, Finset.mem_smul_finset] using h

theorem commute (h : Sep S T) : Commute S T := (Finset.image₂_congr fun s m t n => (h s m t n).commute).trans (Finset.image₂_swap ..)

theorem exists_copy (h : Sep S T) (U : Finset F) : ∃ g : 𝔖, (∀ s ∈ S, g • s = s) ∧ Sep (g • U) T :=
  ((sep_iff.1 h).exists_copy ((↑) : U → F)).imp fun _ h =>
    ⟨fun s m => congrFun h.1 ⟨s, m⟩, Finset.forall_mem_image.2 fun u m t n => ((h.2.apply ⟨u, m⟩).symm.apply ⟨t, n⟩).symm⟩

theorem exists_halves (h : Sep S T) : ∃ g : 𝔖, (∀ s ∈ S, g • s = ev s) ∧ ∀ t ∈ T, g • t = od t := by
  obtain ⟨a, p⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even S.countable_toSet
  obtain ⟨b, q⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd T.countable_toSet
  refine ((sep_iff.1 h).exists_glue (g := a) (h := b) (pi_apart.2 fun s => .symm (pi_apart.2 fun t => ?_))).imp fun g h =>
    ⟨fun s m => (congrFun h.1 ⟨s, m⟩).trans (p s m).symm, fun t m => (congrFun h.2 ⟨t, m⟩).trans (q t m).symm⟩
  rw [Pi.smul_apply, Pi.smul_apply, ← p s s.2, ← q t t.2]; exact (evenEmbedding_apart_oddEmbedding s.1 t.1).symm

theorem excess_tens (h : Sep S T) : excess K Λ (tens (S : Set F) T) ∅ = excess K Λ (↑(S * T) : Set F) ∅ := by
  obtain ⟨g, a, b⟩ := h.exists_halves
  rw [← excess_copy (K := K) g (↑(S * T) : Set F), Set.image_empty, tens_eq, Finset.coe_mul, ← Set.image2_mul, Set.image_image2]
  congr 1; exact Set.image2_congr fun s m t n => by rw [smul_mul', a s m, b t n]

end Sep

theorem exists_sep (U T : Finset F) : ∃ g : 𝔖, Sep (g • U) T := (Sep.exists_copy (S := ∅) (by simp [Sep]) U).imp fun _ h => h.2

theorem exists_exact (q y : F) : ∃ i, (∀ x, i ∣ x ↔ y ∣ x ∧ q * x = 0) ∧ ‖q * y‖ + ‖i‖ = ‖y‖ := by
  obtain ⟨w, e⟩ := OpField.regular (q * y)
  have h x : y * (1 - w * (q * y)) ∣ x ↔ y ∣ x ∧ q * x = 0 := by
    refine ⟨fun h => ⟨dvd_of_mul_right_dvd h, ?_⟩, ?_⟩
    · obtain ⟨x, rfl⟩ := h
      simp only [← mul_assoc q, mul_sub (q * y), ← mul_assoc _ w, e, mul_one, sub_self, zero_mul]
    · rintro ⟨⟨x, rfl⟩, z⟩; exact ⟨x, by simp [mul_assoc, sub_mul, z]⟩
  have := Rk.map_add_ker (DistribSMul.toLinearMap Fᵐᵒᵖ F q) (img y)
  rw [show (img y).map _ = img (q * y) from smul_img q y, show img y ⊓ _ = img (y * (1 - w * (q * y))) by ext; simp [mem_img, h]] at this
  exact ⟨_, h, by simpa [ENNReal.toReal_add] using congrArg ENNReal.toReal this⟩

theorem exists_cokernel (y : F) : ∃ q, (∀ x, q * x = 0 ↔ y ∣ x) ∧ ‖q‖ = 1 - ‖y‖ := by
  obtain ⟨w, e⟩ := OpField.regular y
  refine ⟨1 - y * w, fun x => ?_, by rw [rank_one_sub (by rw [← mul_assoc, e]), rank_mul_quasi e]⟩
  rw [sub_mul, one_mul, sub_eq_zero]
  exact ⟨fun h => ⟨_, h.trans (mul_assoc ..)⟩, by rintro ⟨x, rfl⟩; rw [← mul_assoc, e]⟩

theorem exists_cancel (h : ‖q * y‖ = ‖y‖) : ∃ a, a * (q * y) = y := by
  obtain ⟨i, k, r⟩ := exists_exact q y
  obtain ⟨w, e⟩ := OpField.regular (q * y)
  obtain rfl : i = 0 := by simpa [h] using r
  refine ⟨y * w, sub_eq_zero.1 (zero_dvd_iff.1 ((k _).2 ⟨by simp [mul_assoc], ?_⟩))⟩
  simp only [mul_sub, ← mul_assoc q, e, sub_self]

theorem exists_lattice (a b : F) : ∃ s i, ideal K s = ideal K a ⊔ ideal K b ∧ ideal K i = ideal K a ⊓ ideal K b ∧ ‖s‖ + ‖i‖ = ‖a‖ + ‖b‖ := by
  obtain ⟨q, c, -⟩ := exists_cokernel b
  obtain ⟨i, k, -⟩ := exists_exact q a
  obtain ⟨s, e⟩ := Bezout.exists_row a b
  have := Rk.sup_add_inf (X := img a) (Y := img b) bot_le
  rw [e, show img a ⊓ img b = img i by ext; simp [mem_img, k, c]] at this
  exact ⟨s, i, by ext x; simpa [Submodule.mem_sup, mem_img] using SetLike.ext_iff.1 e.symm x, by ext; simp [k, c],
    by simpa [ENNReal.toReal_add] using congrArg ENNReal.toReal this⟩

variable (K) in
abbrev sp (S : Finset F) : Submodule Kᵐᵒᵖ F := span Kᵐᵒᵖ (S : Set F)

theorem finsetSpan_le : sp K S ≤ Y ↔ ∀ s ∈ S, s ∈ Y := span_le

@[gcongr] theorem finsetSpan_mono (h : S ⊆ T) : sp K S ≤ sp K T := Submodule.span_mono h

theorem finsetSpan_union (S T : Finset F) : sp K (S ∪ T) = sp K S ⊔ sp K T := by simp [sp, Submodule.span_union]

theorem finsetSpan_smul (q : F) (S : Finset F) : sp K (q • S) = (sp K S).map (lmul K q) := by rw [Submodule.map_span, sp, Finset.coe_smul_finset]; rfl

theorem mul_mem_of_mem_finsetSpan (m : x ∈ sp K S) (h : Sep ({x} ∪ S) {y}) (l : ∀ s ∈ S, s * y ∈ Y) : x * y ∈ Y := by
  obtain ⟨c, e⟩ := Submodule.mem_span_finset'.1 m
  obtain ⟨g, f, a⟩ := h.exists_copy (Finset.univ.image fun s => emb K F (c s).unop)
  rw [← f x (by simp), ← e, Finset.smul_sum, Finset.sum_mul]
  refine sum_mem fun s _ => ?_
  rw [smul_eq, smul_mul', f s (by simp), (a _ (Finset.smul_mem_smul_finset (Finset.mem_image_of_mem _ (Finset.mem_univ s))) y (by simp)).commute.right_comm, ← map_smul]
  exact Y.smul_mem (op _) (l s s.2)

theorem hull_mul_le_of_sep (l : sp K S ≤ sp K T) (h : Sep S U) (k : Sep T U) : sp K (S * U) ≤ sp K (T * U) :=
  finsetSpan_le.2 <| Finset.forall_mem_image₂.2 fun s m u n => mul_mem_of_mem_finsetSpan (l (subset_span m)) (by simpa [Sep] using ⟨h s m u n, (k · · u n)⟩)
    fun _ m => subset_span (Finset.mul_mem_mul m n)

variable (K) in
def corank (S : Finset F) (Y : Submodule Kᵐᵒᵖ F) : ℝ := (Rk (sp K S) Y).toReal

@[simp] theorem Rk_finsetSpan_ne_top : Rk (sp K S) Y ≠ ∞ := Rk_ne_top ⟨S, rfl⟩ _

@[simp] theorem corank_nonneg : 0 ≤ corank K S Y := ENNReal.toReal_nonneg

theorem corank_mono (h : sp K S ≤ sp K T) (k : Z ≤ Y) : corank K S Y ≤ corank K T Z := ENNReal.toReal_mono Rk_finsetSpan_ne_top (Rk.mono h k)

theorem corank_add (h : sp K A ≤ sp K S) (Y) : corank K S Y = corank K A Y + corank K S (sp K A ⊔ Y) := by
  rw [corank, corank, corank, ← ENNReal.toReal_add Rk_finsetSpan_ne_top Rk_finsetSpan_ne_top, ← Rk.sup_left, sup_eq_right.2 h]

theorem corank_submodular (h : sp K U ≤ sp K A ⊔ sp K B) (k : sp K V ≤ sp K A ⊓ sp K B) (Y Z) :
    corank K U (Y ⊔ Z) + corank K V (Y ⊓ Z) ≤ corank K A Y + corank K B Z := by
  simp only [corank, ← ENNReal.toReal_add Rk_finsetSpan_ne_top Rk_finsetSpan_ne_top]
  refine ENNReal.toReal_mono (by simp) ?_
  have l {X C Y W : Submodule Kᵐᵒᵖ F} (h : C ≤ X) (k : C ⊔ Y ≤ W) : Rk C Y + Rk X W ≤ Rk X Y := by grw [← k, ← Rk.sup_left, sup_eq_right.2 h]
  grw [h, Rk.sup_left, inf_comm Y, Rk.inf_right, ← l (X := sp K A) (C := sp K V ⊓ Z) (Y := Y) (W := Y ⊔ Z) (by order) (by order),
    ← l (X := sp K B) (C := sp K V) (Y := Z) (W := sp K A ⊔ (Y ⊔ Z)) (by order) (by order)]
  exact le_of_eq (by ring)

variable (K) in
def tail (Λ : ℝ) (S : Finset F) : ℝ := excess K Λ (S : Set F) ∅

@[simp] theorem tail_nonneg : 0 ≤ tail K Λ S := excess_nonneg

@[simp] theorem tail_le_one : tail K Λ S ≤ 1 := excess_le_one

theorem tail_mono (h : sp K S ≤ sp K T) : tail K Λ S ≤ tail K Λ T := excess_le_of_span (span_le.1 h) (by simp)

@[simp] theorem tail_copy (g : 𝔖) (S : Finset F) : tail K Λ (g • S) = tail K Λ S := by simpa [tail] using excess_copy (K := K) (Λ := Λ) g (S : Set F) ∅

theorem tail_smul_le (q : F) (S : Finset F) : tail K Λ (q • S) ≤ tail K Λ S := by simpa [tail, ← Set.image_smul] using excess_lmul (K := K) (Λ := Λ) q S ∅

theorem tail_le_norm (h : ∀ s ∈ S, y ∣ s) : tail K Λ S ≤ ‖y‖ := excess_le_norm fun s m => Submodule.mem_sup_right (h s m)

@[simp] theorem tail_empty : tail K Λ (∅ : Finset F) = 0 := excess_eq_zero (by simp)

theorem tail_union_le (S T : Finset F) : tail K Λ (S ∪ T) ≤ tail K Λ S + tail K Λ T := by simp [tail, excess_union]

theorem tail_le (p : 0 < Λ) (S : Finset F) (y : F) : tail K Λ S ≤ corank K S (ideal K y) / Λ + ‖y‖ :=
  excess_le (div_nonneg corank_nonneg p.le) (by simp [mul_div_cancel₀ _ p.ne', corank])

theorem le_tail (p : 0 < Λ) (h : ∀ y : F, c ≤ corank K S (ideal K y) / Λ + ‖y‖) : c ≤ tail K Λ S :=
  le_excess fun y r z l => (h y).trans (add_le_add_left ((div_le_iff₀' p).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa using l))) _)

theorem exists_tail_lt (p : 0 < Λ) (h : tail K Λ S < c) : ∃ y : F, corank K S (ideal K y) / Λ + ‖y‖ < c := by contrapose! h; exact le_tail p h

theorem tail_submodular (p : 0 < Λ) (h : sp K U ≤ sp K A ⊔ sp K B) (k : sp K V ≤ sp K A ⊓ sp K B) : tail K Λ U + tail K Λ V ≤ tail K Λ A + tail K Λ B :=
  sub_le_iff_le_add.1 <| le_tail p fun a => sub_le_comm.1 <| le_tail p fun b => by
    obtain ⟨s, i, u, v, e⟩ := exists_lattice (K := K) a b
    have := corank_submodular h k (ideal K a) (ideal K b)
    rw [← u, ← v] at this
    linear_combination tail_le (K := K) p U s + tail_le (K := K) p V i + e + this / Λ

theorem corank_add_tail_le (p : 0 < Λ) (h : sp K A ≤ sp K S) (y : F) :
    corank K A (ideal K y) / Λ + tail K Λ S ≤ tail K Λ A + (corank K S (ideal K y) / Λ + ‖y‖) :=
  sub_le_iff_le_add.1 <| le_tail p fun a => by
    obtain ⟨s, i, u, -, e⟩ := exists_lattice (K := K) a y
    have := corank_submodular (U := S) le_sup_right (le_inf le_rfl h) (ideal K a) (ideal K y)
    grw [← u, ← corank_mono (T := A) le_rfl inf_le_right] at this
    linear_combination tail_le (K := K) p S s + e + this / Λ + norm_nonneg i

theorem tail_add_le (p : 0 < Λ) (h : sp K A ≤ sp K S) (z : ∀ a ∈ A, q * a = 0) : tail K Λ A + tail K Λ (q • S) ≤ tail K Λ S := le_tail p fun y => by
  obtain ⟨i, k, e⟩ := exists_exact q y
  have z : sp K A ≤ (lmul K q).ker := finsetSpan_le.2 z
  have a : corank K A (ideal K i) ≤ corank K A (ideal K y) :=
    (corank_mono (Z := sp K A ⊓ ideal K y) le_rfl fun x m => (k x).2 ⟨m.2, z m.1⟩).trans (by simp [corank])
  have b : corank K (q • S) (ideal K (q * y)) ≤ corank K S (sp K A ⊔ ideal K y) := by
    rw [corank, finsetSpan_smul, Rk.map_left]
    exact corank_mono le_rfl (sup_le (z.trans (LinearMap.ker_le_comap _)) fun x => mul_dvd_mul_left q)
  linear_combination tail_le (K := K) p A i + tail_le (K := K) p (q • S) (q * y) + e + (a + b - corank_add h (ideal K y)) / Λ

theorem tail_const_le (p : 0 < Λ) {e : K} (h : Sep S {emb K F e}) : tail K Λ (emb K F e • S) ≤ ‖e‖ * tail K Λ S := by
  obtain rfl | n := eq_or_ne e 0
  · exact (tail_le_norm (y := 0) (by simp [Finset.mem_smul_finset])).trans (by simp)
  refine (div_le_iff₀' (by simpa)).1 (le_tail p fun y => (div_le_iff₀' (by simpa)).2 ?_)
  rw [← Finset.singleton_mul, ← h.commute, tail, ← h.excess_tens, mul_add, ← (emb K F).rank_map e, ← norm_hom ev y]
  refine (excess_le (y := ev y * od (emb K F e)) (r := ‖e‖ * (corank K S (ideal K y) / Λ)) (by unfold corank; positivity) ?_).trans
    (by rw [(evenEmbedding_apart_oddEmbedding ..).rank_mul, norm_hom od]; simp [mul_comm])
  refine (Rk_tens_le (Y := ideal K y) (Z := ⊥) (r := ‖e‖) ?_ (by simp) ?_).trans ?_
  · rintro _ ⟨x, rfl⟩ v m
    exact Submodule.mem_sup_right ⟨ev x, by rw [Finset.mem_singleton.1 m, map_mul, (commute_evenEmbedding_oddEmbedding ..).right_comm]⟩
  · obtain ⟨w, r⟩ := OpField.regular e
    rw [Finset.coe_singleton, ← rank_quasi_mul r]
    exact Rk_span_le_norm (by simp [← map_mul, ← mul_assoc, r])
  · rw [mul_left_comm, mul_div_cancel₀ _ p.ne', ENNReal.ofReal_mul (by simp), corank, ENNReal.ofReal_toReal Rk_finsetSpan_ne_top]

theorem hull_const_smul_le {e : K} (h : Sep S {emb K F e}) : sp K (emb K F e • S) ≤ sp K S :=
  finsetSpan_le.2 <| Finset.forall_mem_image.2 fun s m => by
    rw [smul_eq_mul, ← (h s m _ (by simp)).commute]; exact Submodule.smul_mem _ (op e) (subset_span m)

theorem tail_add_smul_le (x y : F) (S : Finset F) : tail K Λ ((x + y) • S) ≤ tail K Λ (x • S) + tail K Λ (y • S) :=
  (tail_mono (by simp only [finsetSpan_union, finsetSpan_smul]; convert Submodule.map_add_le ..; ext; exact add_mul ..)).trans (tail_union_le ..)

theorem le_tail_smul [Serves K F] (p : 0 < Λ) (h : Sep {q} S) : ‖q‖ * tail K Λ S ≤ tail K Λ (q • S) := by
  obtain ⟨e, γ, i, r, l, a⟩ : ∃ e γ : K, e * e = e ∧ ‖e‖ = ‖q‖ ∧ ‖q * emb K F γ * emb K F e‖ = ‖q‖ ∧ Sep ({emb K F (1 - e)} ∪ {emb K F (γ * e)}) S := by
    obtain ⟨e, i, r⟩ := exists_idempotent K (norm_nonneg q) (rank_le_one q)
    obtain ⟨γ, l⟩ := exists_rank_mul_const (K := K) q (emb K F e)
    obtain ⟨g, f, a⟩ := h.exists_copy ({emb K F (1 - e)} ∪ {emb K F (γ * e)})
    rw [← rank_smul g, smul_mul', smul_mul', f q (by simp)] at l
    exact ⟨g • e, g • γ, by rw [← smul_mul', i], by simpa, by simpa [r] using l, by simpa [smul_sub, Finset.smul_finset_insert] using a⟩
  obtain ⟨w, c⟩ := exists_cancel (l.trans (by simp [r]))
  rw [sep_union] at a
  have := tail_add_smul_le (K := K) (Λ := Λ) (emb K F (1 - e)) (emb K F e) S
  have u : tail K Λ (emb K F e • S) ≤ tail K Λ (q • S) := by
    rw [← c, mul_assoc, ← map_mul, mul_smul, mul_smul]
    exact (tail_smul_le ..).trans (tail_mono (by rw [finsetSpan_smul, finsetSpan_smul q]; exact Submodule.map_mono (hull_const_smul_le a.2.symm)))
  grw [tail_const_le p a.1.symm, u, rank_one_sub i, r, ← map_add, sub_add_cancel, map_one, one_smul] at this
  linarith

end Grand.Volume
