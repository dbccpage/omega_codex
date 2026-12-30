import Gln.ForMathlib.Analysis.TensorPowerTrick
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Tensor.Hull

open Finset Filter Real
open scoped Pointwise

section Sumsets

variable {M : Type*} [AddCommMonoid M] {B U : Set M} {n : ℕ} {p : M}

theorem Set.Finite.nsmul (hB : B.Finite) (n : ℕ) : (n • B).Finite := by
  induction n <;> simp [succ_nsmul, Set.Finite.add, *]

theorem Set.exists_mem_add_of_mem_nsmul_union (hp : p ∈ n • (B ∪ U)) :
    ∃ k j, k + j = n ∧ p ∈ k • B + j • U := by
  classical
  obtain ⟨f, mem, rfl⟩ := Set.mem_nsmul_iff_sum.1 hp
  refine ⟨_, _, (card_filter_add_card_filter_not (f · ∈ B)).trans (card_fin n), ?_⟩
  rw [← sum_filter_add_sum_filter_not _ (f · ∈ B), ← sum_const, ← sum_const]
  exact Set.add_mem_add (Set.finsetSum_mem_finsetSum _ _ _ (by simp))
    (Set.finsetSum_mem_finsetSum _ _ _ fun l hl => (mem l).resolve_left (mem_filter.1 hl).2)

end Sumsets

namespace Tensor

open Classes

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] {V W : Type} {ε ε' x : ℝ} {m : ℕ}
  {a : Classes K V} {p q : Classes K V × ℝ} {B C C' U : Set (Classes K V × ℝ)}

variable (ε B C) in
def ProductsInHull : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ k ≤ N, ∀ p ∈ k • B, ImagesInHull N (ε * N) p (k • C)

namespace ProductsInHull

theorem singleton_iff : ProductsInHull ε {p} C ↔
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ N, ImagesInHull N (ε * N) (k • p) (k • C) := by
  simp only [ProductsInHull, Set.nsmul_singleton, Set.mem_singleton_iff, forall_eq]

theorem mono (h : ProductsInHull ε B C) (le : ε ≤ ε') (subset : C ⊆ C') : ProductsInHull ε' B C' :=
  Eventually.mono h fun _ hull k hk p hp =>
    (hull k hk p hp).mono le_rfl (by gcongr) (Set.nsmul_subset_nsmul_left subset)

theorem trans (h : ProductsInHull ε B C) (h' : ProductsInHull ε' C C') :
    ProductsInHull (ε + ε') B C' := by
  filter_upwards [h, h'] with N first second k hk p hp
  simpa only [add_mul] using (first k hk p hp).trans (second k hk)

theorem reposition {W' : Type} {f : V → W} {g : V → W'} {B C}
    (h : ProductsInHull ε {(.push f a, x)} B)
    (placed : ∀ k : ℕ, ∀ q ∈ k • B, ∃ r, r ∘ f = g ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ k • C) :
    ProductsInHull ε {(.push g a, x)} C := by
  simp only [singleton_iff, Prod.smul_mk, ← map_nsmul] at h ⊢
  exact h.mono fun N hull k hk => (hull k hk).reposition (placed k)

theorem of_nsmul (hm : 0 < m) (zero : 0 ∈ C) (h : ProductsInHull ε {m • p} (m • C)) (hε' : 0 < ε') :
    ProductsInHull (ε + ε') {p} C := by
  obtain ⟨d, dropped⟩ := (ImagesInHull.eventually_singleton_zero p).natCast_atTop.exists
  refine singleton_iff.2 ?_
  filter_upwards [singleton_iff.1 h, eventually_mul_log_add_le_mul 0 (m * d) hε']
    with N hull paid k hk
  have rounded : ImagesInHull N ((k % m : ℕ) * d) (k • p) {(k / m) • m • p} := by
    simpa [← mul_nsmul, ← add_nsmul, Nat.mod_add_div] using
      ImagesInHull.nsmul_add dropped (k % m) ((k / m) • m • p)
  have filled : (k / m) • m • C ⊆ k • C :=
    mul_nsmul C .. ▸ Set.nsmul_subset_nsmul le_rfl zero (k.mul_div_le m)
  have power := hull (k / m) ((k.div_le_self m).trans hk)
  refine (rounded.trans (forall_eq.2 power)).mono le_rfl ?_ filled
  grw [k.mod_lt hm]
  linarith

variable (h : ∀ ε > 0, ProductsInHull ε B C) (hU : U.Finite) (hε : 0 < ε)
include h hU hε

theorem eventually_add_right : ∀ᶠ N : ℕ in atTop, ∀ k ≤ N, ∀ p ∈ k • B, ∀ j ≤ N, ∀ u ∈ j • U,
    ImagesInHull N (ε * N) (p + u) (k • C + {u}) := by
  obtain ⟨m, mass⟩ := (hU.eventually_all.2
    fun u _ => u.1.eventually_mem_logMassBounds).natCast_atTop.exists
  have finer : ProductsInHull (ε / (m + 1)) B C := h _ (by positivity)
  filter_upwards [(tendsto_id.atTop_mul_const' m.succ_pos).eventually finer]
    with N hull k hk p hp j hj u hu
  have light : (u.1, j • (m : ℝ)) ∈ logMassBounds K V := by
    obtain ⟨f, mem, rfl⟩ := Set.mem_nsmul_iff_sum.1 hu
    simpa [← prod_mk_sum, Prod.fst_sum] using sum_mem fun l (_ : l ∈ univ) => mass _ (mem l)
  have precision : N + j • (m : ℝ) ≤ (N * (m + 1) : ℕ) := by
    grw [hj]
    simp [mul_add, add_comm]
  have loss : ε / (m + 1) * (N * (m + 1) : ℕ) = ε * N := by simp [field]
  have fine : ImagesInHull (N + j • (m : ℝ)) (ε * N) p (k • C) :=
    (hull k (hk.trans le_add_self) p hp).mono precision loss.le le_rfl
  simpa using fine.add_right light

theorem union_right : ProductsInHull ε (B ∪ U) (C ∪ U) := by
  filter_upwards [eventually_add_right h hU hε] with N hull n hn _ mem
  obtain ⟨k, j, rfl, p, hp, u, hu, rfl⟩ := Set.exists_mem_add_of_mem_nsmul_union mem
  refine (hull k (by omega) p hp j (by omega) u hu).mono le_rfl le_rfl ?_
  calc k • C + {u} ⊆ k • C + j • U := Set.add_subset_add_left (by simpa)
    _ ⊆ k • (C ∪ U) + j • (C ∪ U) := by gcongr <;> simp
    _ = _ := (add_nsmul ..).symm

end ProductsInHull

variable (B C) in
def IsApproximated : Prop := ∃ C' ⊆ C, C'.Finite ∧ ∀ ε > 0, ProductsInHull ε B C'

scoped notation:50 p:51 " ≼ " B:51 => IsApproximated {p} B

namespace IsApproximated

open ProductsInHull

theorem productsInHull (h : IsApproximated B C) (hε : 0 < ε) : ProductsInHull ε B C :=
  h.elim fun _ ⟨subset, _, hull⟩ => (hull ε hε).mono le_rfl subset

theorem of_forall (hB : B.Finite) (h : ∀ q ∈ B, q ≼ C) : IsApproximated B C := by
  induction B, hB using Set.Finite.induction_on with
  | empty =>
    refine ⟨∅, by simp, by simp, fun ε hε => .of_forall fun N k _ p mem => ?_⟩
    exact (ImagesInHull.of_le le_rfl le_rfl mem).mono le_rfl (by positivity) le_rfl
  | @insert q B _ hB ih =>
    obtain ⟨⟨C₀, subset, finite, new⟩, others⟩ := Set.forall_mem_insert.1 h
    obtain ⟨C₁, subset', finite', old⟩ := ih others
    refine ⟨C₁ ∪ C₀, Set.union_subset subset' subset, finite'.union finite, fun ε hε => ?_⟩
    have first : ProductsInHull (ε / 2) ({q} ∪ B) (B ∪ C₀) :=
      (union_right new hB (half_pos hε)).mono le_rfl (Set.union_comm ..).le
    have second : ProductsInHull (ε / 2) (B ∪ C₀) (C₁ ∪ C₀) := union_right old finite (half_pos hε)
    simpa using first.trans second

theorem trans (h : IsApproximated B C) (h' : ∀ q ∈ C, q ≼ C') :
    IsApproximated B C' := by
  obtain ⟨C₀, subset, finite, first⟩ := h
  obtain ⟨C₁, subset', finite', second⟩ := of_forall finite fun q hq => h' q (subset hq)
  exact ⟨C₁, subset', finite',
    fun ε hε => by simpa using (first _ (half_pos hε)).trans (second _ (half_pos hε))⟩

theorem of_polynomial (subset : C ⊆ B) (finite : C.Finite) (d : ℕ) (b : ℝ)
    (h : ∀ (k : ℕ) c, ImagesInHull c (d * log (k + 1) + b) (k • p) (k • C)) :
    IsApproximated {p} B := by
  refine ⟨C, subset, finite, fun ε hε => singleton_iff.2 ?_⟩
  filter_upwards [eventually_mul_log_add_le_mul d b hε] with N small k hk
  exact (h k N).mono le_rfl (by grw [hk, small]) le_rfl

theorem of_forall_imagesInHull (h : ∀ c, ImagesInHull c 0 p {q}) (mem : q ∈ B) :
    IsApproximated {p} B :=
  of_polynomial (C := {q}) (by simpa) (by simp) 0 0 fun k c => by
    simpa using ImagesInHull.nsmul_add h k 0

theorem scale {K : Type} [NormedDomain K] {a : Classes K V} {B t}
    (h : (a, x) ≼ B) (ht : 0 ≤ t) :
    (a, t * x) ≼ scaleLogBound K V t '' B := by
  obtain ⟨C, subset, finite, hull⟩ := h
  refine ⟨_, Set.image_mono subset, finite.image _, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (1 + t)
  refine .mono (singleton_iff.2 ?_) small.le le_rfl
  filter_upwards [singleton_iff.1 (hull δ hδ)] with N hull k hk
  have loss : 0 ≤ δ * N := by positivity
  have terms : δ * N ≤ (1 + t) * δ * N := by linear_combination t * loss
  have paid : t * (k • x + δ * N) ≤ k • (t * x) + (1 + t) * δ * N := by linear_combination loss
  rw [← Set.image_nsmul]
  exact (hull k hk).scale ht terms paid

theorem add_right (h : p ≼ B) (u) : p + u ≼ (· + u) '' B := by
  obtain ⟨C, subset, finite, hull⟩ := h
  refine ⟨_, Set.image_mono subset, finite.image _, fun ε hε => singleton_iff.2 ?_⟩
  filter_upwards [eventually_add_right hull (Set.finite_singleton u) hε] with N added k hk
  rw [← Set.add_singleton, nsmul_add, nsmul_add, Set.nsmul_singleton]
  exact added k hk _ (by simp) k hk _ (by simp)

theorem of_nsmul {U : AddSubmonoid (Classes K V × ℝ)} (hm : 0 < m) (h : m • p ≼ U) :
    p ≼ U := by
  obtain ⟨C, subset, finite, hull⟩ := h
  have filled : C ⊆ m • insert 0 C := by
    simpa using Set.nsmul_subset_nsmul (C.subset_insert 0) (Set.mem_insert ..) hm
  refine ⟨_, Set.insert_subset U.zero_mem subset, finite.insert 0, fun ε hε => ?_⟩
  simpa using ((hull _ (half_pos hε)).mono le_rfl filled).of_nsmul hm
    (Set.mem_insert ..) (half_pos hε)

theorem exists_finite (h : IsApproximated B C) : ∃ C' ⊆ C, C'.Finite ∧ IsApproximated B C' :=
  h.imp fun C' ⟨subset, finite, hull⟩ => ⟨subset, finite, C', le_rfl, finite, hull⟩

end IsApproximated

theorem rel_of_le (le : p.1 ≤ q.1) (le' : q.2 ≤ p.2) (mem : q ∈ B) : p ≼ B :=
  .of_forall_imagesInHull (fun _ => .of_le le le' rfl) mem

theorem rel_of_mem (hp : p ∈ B) : p ≼ B := rel_of_le le_rfl le_rfl hp

theorem trans_singleton (h : p ≼ {q}) (hq : q ≼ B) : p ≼ B := h.trans (by simpa)

theorem rel_mono (h : q ≼ B) (le : p.1 ≤ q.1) (le' : q.2 ≤ p.2) : p ≼ B :=
  trans_singleton (rel_of_le le le' rfl) h

theorem IsApproximated.add (hp : p ≼ B) (hq : q ≼ C) : p + q ≼ B + C := by
  refine (hp.add_right q).trans (Set.forall_mem_image.2 fun u hu => ?_)
  rw [add_comm, add_comm B]
  exact (hq.add_right u).trans
    (Set.forall_mem_image.2 fun v hv => rel_of_mem (Set.add_mem_add hv hu))

theorem rel_push {ρ : V → W} {C} (h : p ≼ B) (maps : ∀ q ∈ B, (.push ρ q.1, q.2) ∈ C) :
    (.push ρ p.1, p.2) ≼ C := by
  obtain ⟨B₀, subset, finite, hull⟩ := h
  let move := (Classes.push ρ (K := K)).prodMap (.id ℝ)
  have moved (k : ℕ) (q) (hq : q ∈ k • B₀) : move q ∈ k • move '' B₀ :=
    (Set.image_nsmul ..).le ⟨q, hq, rfl⟩
  exact ⟨move '' B₀, Set.image_subset_iff.2 (subset.trans maps), finite.image _, fun ε hε =>
    .reposition (f := id) (by simpa using hull ε hε) fun k q hq =>
      ⟨ρ, rfl, _, le_rfl, moved k q hq⟩⟩

def impliedBounds (U : AddSubmonoid (Classes K V × ℝ)) : AddSubmonoid (Classes K V × ℝ) where
  carrier := {p | p ≼ U}
  zero_mem' := rel_of_mem U.zero_mem
  add_mem' hp hq := (hp.add hq).trans (Set.forall_mem_image2.2 fun _ hu _ hv =>
    rel_of_mem (add_mem hu hv))

theorem le_impliedBounds {U : AddSubmonoid (Classes K V × ℝ)} : U ≤ impliedBounds U :=
  fun _ => rel_of_mem

end Tensor
