import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.OrbitSums
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

theorem exists_injOn_mem_of_infinite {R I : Type} [Nonempty I] (S : Finset R) (D : R → Set I)
    (hD : ∀ s ∈ S, (D s).Infinite) : ∃ i : R → I, Set.InjOn i S ∧ ∀ s ∈ S, i s ∈ D s := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary I, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨i, hi, hiD⟩ := ih (fun s hs => hD s (Finset.mem_insert_of_mem hs))
    obtain ⟨x, hxD, hx⟩ := (hD a (Finset.mem_insert_self a S)).exists_notMem_finset (S.image i)
    have hne : ∀ s ∈ S, s ≠ a := fun s hs h => ha (h ▸ hs)
    refine ⟨Function.update i a x, ?_, ?_⟩
    · intro s1 h1 s2 h2 he
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h1 h2
      rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
      · rfl
      · rw [Function.update_self, Function.update_of_ne (hne _ h2)] at he
        exact absurd (he ▸ Finset.mem_image_of_mem i h2) hx
      · rw [Function.update_self, Function.update_of_ne (hne _ h1)] at he
        exact absurd (he ▸ Finset.mem_image_of_mem i h1) hx
      · rw [Function.update_of_ne (hne _ h1), Function.update_of_ne (hne _ h2)] at he
        exact hi h1 h2 he
    · intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · rw [Function.update_self]; exact hxD
      · rw [Function.update_of_ne (hne _ hs)]; exact hiD s hs

theorem independence_holds : EigenvalueFamilyIndependence := by
  intro I J R Om _ _ _ la c r₀ hyp
  rcases isEmpty_or_nonempty I with hI | hI
  · have hall : ∀ r, {i | la r i ≠ la r₀ i}.Finite := fun r => Set.toFinite _
    have := hyp ∅ (fun i => isEmptyElim i)
    simp only [Finset.prod_empty, mul_one] at this
    rw [Finset.filter_true_of_mem (fun r _ => hall r)]
    exact this
  · set C := Finset.univ.filter fun r => {i | la r i ≠ la r₀ i}.Finite with hC
    set S := Finset.univ.filter fun r => ¬ {i | la r i ≠ la r₀ i}.Finite with hS
    let F : Set I := ⋃ r ∈ (C : Set R), {i | la r i ≠ la r₀ i}
    have hF : F.Finite := Set.Finite.biUnion C.finite_toSet
      (fun r hr => (Finset.mem_filter.1 (Finset.mem_coe.1 hr)).2)
    obtain ⟨i, hinj, hiD⟩ := exists_injOn_mem_of_infinite S (fun s => {x | la s x ≠ la r₀ x} \ F)
      (fun s hs => Set.Infinite.sdiff (Finset.mem_filter.1 hs).2 hF)
    have hj : ∀ s ∈ S, ∃ j : J, la s (i s) j ≠ la r₀ (i s) j :=
      fun s hs => Function.ne_iff.1 (hiD s hs).1
    choose! j hj using hj
    have hC0 : ∀ r ∈ C, ∀ s ∈ S, la r (i s) = la r₀ (i s) := by
      intro r hr s hs
      by_contra h
      exact (hiD s hs).2 (Set.mem_iUnion₂.2 ⟨r, Finset.mem_coe.2 hr, h⟩)
    let jf : I → J := fun x => if h : ∃ s ∈ S, i s = x then j h.choose else Classical.arbitrary J
    have hjf : ∀ s ∈ S, jf (i s) = j s := by
      intro s hs
      have h : ∃ s' ∈ S, i s' = i s := ⟨s, hs, rfl⟩
      simp only [jf, dif_pos h]
      rw [hinj (Finset.mem_coe.2 h.choose_spec.1) (Finset.mem_coe.2 hs) h.choose_spec.2]
    have key : ∑ r, c r * ∏ s ∈ S, (la r (i s) (j s) + -la s (i s) (j s)) = 0 := by
      simp_rw [Finset.prod_add, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun U hU => ?_
      have hUS : U ⊆ S := Finset.mem_powerset.1 hU
      have := hyp (U.image i) jf
      rw [Finset.sum_congr rfl fun r _ => by
        rw [Finset.prod_image (fun a ha b hb h => hinj (Finset.mem_coe.2 (hUS ha))
          (Finset.mem_coe.2 (hUS hb)) h)]] at this
      have e : ∀ r, ∏ s ∈ U, la r (i s) (jf (i s)) = ∏ s ∈ U, la r (i s) (j s) :=
        fun r => Finset.prod_congr rfl fun s hs => by rw [hjf s (hUS hs)]
      simp only [e] at this
      calc ∑ r, c r * ((∏ s ∈ U, la r (i s) (j s)) * ∏ s ∈ S \ U, -la s (i s) (j s))
          = (∑ r, c r * ∏ s ∈ U, la r (i s) (j s)) * ∏ s ∈ S \ U, -la s (i s) (j s) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by rw [this, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r => {i | la r i ≠ la r₀ i}.Finite)] at key
    rw [← hC, ← hS] at key
    have hSz : ∑ r ∈ S, c r * ∏ s ∈ S, (la r (i s) (j s) + -la s (i s) (j s)) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        rw [Finset.prod_eq_zero hr (by ring), mul_zero]
    have hCk : ∑ r ∈ C, c r * ∏ s ∈ S, (la r (i s) (j s) + -la s (i s) (j s))
        = (∑ r ∈ C, c r) * ∏ s ∈ S, (la r₀ (i s) (j s) + -la s (i s) (j s)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.prod_congr rfl fun s hs => by rw [hC0 r hr s hs]]
    rw [hSz, add_zero, hCk] at key
    have hk : ∏ s ∈ S, (la r₀ (i s) (j s) + -la s (i s) (j s)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun s hs => by
        rw [← sub_eq_add_neg]
        exact sub_ne_zero.2 (hj s hs).symm
    exact (mul_eq_zero.1 key).resolve_right hk
