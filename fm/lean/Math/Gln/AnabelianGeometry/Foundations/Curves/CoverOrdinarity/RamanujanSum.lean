import Mathlib

noncomputable section
open Classical
namespace PadicSections.G.Mv

theorem eq_zero_of_sum_eigenvectors_eq_zero {Ω M ι : Type} [Field Ω] [AddCommGroup M] [Module Ω M] (f : M →ₗ[Ω] M)
    (μ : ι → Ω) : ∀ (S : Finset ι) (x : ι → M), Set.InjOn μ S → (∀ i ∈ S, f (x i) = μ i • x i) →
      ∑ i ∈ S, x i = 0 → ∀ i ∈ S, x i = 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _ _ _ i hi; simp at hi
  | insert a S ha ih =>
    intro x hinj hx hs
    have hinjS : Set.InjOn μ S := hinj.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
    have hxS : ∀ i ∈ S, f (x i) = μ i • x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha] at hs
    have h1 : ∑ i ∈ S, (μ i - μ a) • x i = 0 := by
      have e : ((f - μ a • LinearMap.id : M →ₗ[Ω] M)) (x a + ∑ i ∈ S, x i) = 0 := by rw [hs, map_zero]
      rw [map_add, map_sum] at e
      have e2 : ((f - μ a • LinearMap.id : M →ₗ[Ω] M)) (x a) = 0 := by
        simp [hx a (Finset.mem_insert_self a S)]
      rw [e2, zero_add] at e
      rw [← e]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hxS i hi, sub_smul]
    have h2 := ih (fun i => (μ i - μ a) • x i) (fun i hi j hj => hinjS hi hj) (fun i hi => by
      simp only [map_smul, hxS i hi]; rw [smul_comm]) h1
    have hS0 : ∀ i ∈ S, x i = 0 := by
      intro i hi
      have := h2 i hi
      have hne : μ i - μ a ≠ 0 := by
        intro h
        have := hinj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a S) (sub_eq_zero.mp h)
        exact ha (this ▸ hi)
      exact (smul_eq_zero.mp this).resolve_left hne
    have hxa : x a = 0 := by
      rw [Finset.sum_eq_zero hS0, add_zero] at hs; exact hs
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hxa
    · exact hS0 i hi

theorem geom_sum_root_of_unity {Ω : Type} [Field Ω] (w : Ω) (M : ℕ) (hw : w ^ M = 1) :
    ∑ b ∈ Finset.range M, w ^ b = if w = 1 then (M : Ω) else 0 := by
  split_ifs with h
  · simp [h]
  · rw [geom_sum_eq h, hw, sub_self, zero_div]

theorem ramanujan_sum_prime_pow₂ {Ω : Type} [Field Ω] (l : ℕ) [Fact l.Prime] (s : ℕ) (hs : 1 ≤ s) (z : Ω)
    (hz : z ^ (l ^ s) = 1) :
    ∑ a ∈ (Finset.range (l ^ s)).filter (fun a => ¬ l ∣ a), z ^ a =
      (if z = 1 then ((l ^ s : ℕ) : Ω) else 0) - (if z ^ l = 1 then ((l ^ (s - 1) : ℕ) : Ω) else 0) := by
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have hN : l ^ s = l * l ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (l ^ s)) (fun a => l ∣ a) (fun a => z ^ a)
  have hdiv : ∑ a ∈ (Finset.range (l ^ s)).filter (fun a => l ∣ a), z ^ a =
      ∑ b ∈ Finset.range (l ^ (s - 1)), (z ^ l) ^ b := by
    have hset : (Finset.range (l ^ s)).filter (fun a => l ∣ a) =
        (Finset.range (l ^ (s - 1))).map ⟨(l * ·), fun a b h => Nat.eq_of_mul_eq_mul_left hl h⟩ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨ha, b, rfl⟩
        exact ⟨b, by rw [hN] at ha; exact Nat.lt_of_mul_lt_mul_left ha, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨by rw [hN]; exact Nat.mul_lt_mul_of_pos_left hb hl, dvd_mul_right l b⟩
    rw [hset, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    show z ^ (l * b) = (z ^ l) ^ b
    rw [pow_mul]
  have hall := geom_sum_root_of_unity z (l ^ s) hz
  have hzl : (z ^ l) ^ (l ^ (s - 1)) = 1 := by rw [← pow_mul, ← hN, hz]
  have hpart := geom_sum_root_of_unity (z ^ l) (l ^ (s - 1)) hzl
  rw [hdiv, hpart, hall] at hsplit
  rw [← hsplit]
  ring

end PadicSections.G.Mv
