import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace LaminarBallOrder

variable {I : Type}

def ball (v : I → I → ℤ) (t : ℤ) (i : I) : Set I := {j | j = i ∨ t ≤ v i j}

lemma mem_ball {v : I → I → ℤ} {t : ℤ} {i j : I} : j ∈ ball v t i ↔ j = i ∨ t ≤ v i j := Iff.rfl

lemma self_mem (v : I → I → ℤ) (t : ℤ) (i : I) : i ∈ ball v t i := Or.inl rfl

section
variable {v : I → I → ℤ} (hs : ∀ i j, v i j = v j i)
  (hu : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → min (v i j) (v j k) ≤ v i k)
include hs

lemma rel_symm {t : ℤ} {i j : I} (h : j ∈ ball v t i) : i ∈ ball v t j := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rwa [hs])

include hu

omit hs in
lemma rel_trans {t : ℤ} {i j k : I} (h1 : j ∈ ball v t i) (h2 : k ∈ ball v t j) :
    k ∈ ball v t i := by
  by_cases hij : i = j
  · subst hij; exact h2
  by_cases hjk : j = k
  · subst hjk; exact h1
  by_cases hik : i = k
  · exact Or.inl hik.symm
  have a1 : t ≤ v i j := h1.resolve_left (Ne.symm hij)
  have a2 : t ≤ v j k := h2.resolve_left (Ne.symm hjk)
  exact Or.inr (le_trans (le_min a1 a2) (hu i j k hij hjk hik))

lemma ball_eq {t : ℤ} {i j : I} (h : j ∈ ball v t i) : ball v t j = ball v t i := by
  ext k
  exact ⟨fun hk => rel_trans hu h hk, fun hk => rel_trans hu (rel_symm hs h) hk⟩

omit hs hu in
lemma ball_mono {t s : ℤ} (hts : t ≤ s) (i : I) : ball v s i ⊆ ball v t i := by
  rintro k (h | h)
  · exact Or.inl h
  · exact Or.inr (le_trans hts h)

lemma compatible_balls (t s : ℤ) (x y : I) : AreCompatibleSets (ball v t x) (ball v s y) := by
  by_cases h : ∃ z, z ∈ ball v t x ∧ z ∈ ball v s y
  · obtain ⟨z, hzx, hzy⟩ := h
    rw [← ball_eq hs hu hzx, ← ball_eq hs hu hzy]
    rcases le_total t s with hts | hst
    · exact Or.inr (Or.inl (ball_mono hts z))
    · exact Or.inl (ball_mono hst z)
  · push Not at h
    exact Or.inr (Or.inr (Set.disjoint_left.2 fun z hz hz' => h z hz hz'))
end

open Classical in
def lev [Fintype I] (v : I → I → ℤ) (t : ℤ) : List (Set I) := (Finset.univ.image (ball v t)).toList

open Classical in
def LL [Fintype I] (v : I → I → ℤ) (n M : ℤ) : List (Set I) := (Finset.Ioc n M).toList.flatMap (lev v)

lemma mem_ballList [Fintype I] {v : I → I → ℤ} {n M : ℤ} {A : Set I} :
    A ∈ LL v n M ↔ ∃ t, n < t ∧ t ≤ M ∧ ∃ x, ball v t x = A := by
  classical
  simp [LL, lev, List.mem_flatMap, Finset.mem_toList, Finset.mem_image, and_assoc]

lemma cnt_flatMap {α : Type} (l : List α) (g : α → List (Set I)) (m : Set I → ℤ) (i j : I) :
    cnt (l.flatMap g) m i j = (l.map fun x => cnt (g x) m i j).sum := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    simp [cnt, List.map_append, List.sum_append]

section
variable {v : I → I → ℤ} (hs : ∀ i j, v i j = v j i)
  (hu : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → min (v i j) (v j k) ≤ v i k)
include hs hu

lemma cnt_lev [Fintype I] {t : ℤ} {i j : I} (hij : i ≠ j) :
    cnt (lev v t) 1 i j = if t ≤ v i j then 1 else 0 := by
  classical
  unfold cnt lev
  rw [Finset.sum_map_toList]
  have key : ∀ B ∈ Finset.univ.image (ball v t), (i ∈ B ∧ j ∈ B ↔ B = ball v t i ∧ t ≤ v i j) := by
    intro B hB
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hB
    constructor
    · rintro ⟨hi, hj⟩
      have e := ball_eq hs hu hi
      refine ⟨e.symm, ?_⟩
      rw [← e] at hj
      exact hj.resolve_left (Ne.symm hij)
    · rintro ⟨e, h⟩
      rw [e]
      exact ⟨self_mem v t i, Or.inr h⟩
  rw [Finset.sum_congr rfl (g := fun B => if B = ball v t i ∧ t ≤ v i j then (1 : ℤ) else 0) ?_]
  · by_cases h : t ≤ v i j
    · simp [h, Finset.sum_ite_eq']
    · simp [h]
  · intro B hB
    have := key B hB
    simp only [Pi.one_apply]
    split_ifs <;> tauto

lemma count_ballList [Fintype I] {n M : ℤ} {i j : I} (hij : i ≠ j) :
    cnt (LL v n M) 1 i j = ∑ t ∈ Finset.Ioc n M, (if t ≤ v i j then (1 : ℤ) else 0) := by
  unfold LL
  rw [cnt_flatMap, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun t _ => cnt_lev hs hu hij
end

lemma sum_ind (n M w : ℤ) (h1 : n ≤ w) (h2 : w ≤ M) :
    ∑ t ∈ Finset.Ioc n M, (if t ≤ w then (1 : ℤ) else 0) = w - n := by
  rw [Finset.sum_boole]
  have e : (Finset.Ioc n M).filter (· ≤ w) = Finset.Ioc n w := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
  rw [e, Int.card_Ioc, Int.toNat_of_nonneg (by omega)]

end LaminarBallOrder

theorem LaminarBallOrder.main : WindingAndOrder.UltrametricHasLaminarList := by
  intro I _ v hs hu
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨n, hn⟩ := (Set.finite_range (fun p : I × I => v p.1 p.2)).bddBelow
  obtain ⟨M, hM⟩ := (Set.finite_range (fun p : I × I => v p.1 p.2)).bddAbove
  have hn' : ∀ i j, n ≤ v i j := fun i j => hn ⟨(i, j), rfl⟩
  have hM' : ∀ i j, v i j ≤ M := fun i j => hM ⟨(i, j), rfl⟩
  refine ⟨LaminarBallOrder.LL v n M, n, ?_, ?_, ?_⟩
  · intro A hA B hB
    obtain ⟨t, -, -, x, rfl⟩ := LaminarBallOrder.mem_ballList.1 hA
    obtain ⟨s, -, -, y, rfl⟩ := LaminarBallOrder.mem_ballList.1 hB
    exact LaminarBallOrder.compatible_balls hs hu t s x y
  · intro i j hij
    rw [LaminarBallOrder.count_ballList hs hu hij, LaminarBallOrder.sum_ind n M _ (hn' i j) (hM' i j)]
    ring
  · intro A hA hAu
    rw [LaminarBallOrder.mem_ballList]
    constructor
    · rintro ⟨t, -, -, x, rfl⟩ i hi j hj hij k hk
      have e := LaminarBallOrder.ball_eq hs hu hi
      rw [← e] at hj hk
      have hj' : t ≤ v i j := hj.resolve_left (Ne.symm hij)
      have hk' : ¬ t ≤ v i k := fun h => hk (Or.inr h)
      omega
    · intro hcl
      obtain ⟨a, ha, b, hb, hab⟩ := hA
      have : Nonempty {p : I × I // p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2} := ⟨⟨(a, b), ha, hb, hab⟩⟩
      obtain ⟨⟨⟨i', j'⟩, hi', hj', hne⟩, hmin⟩ :=
        Finite.exists_min (fun p : {p : I × I // p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2} => v p.1.1 p.1.2)
      obtain ⟨k, hk⟩ : ∃ k, k ∉ A := by
        by_contra h
        push Not at h
        exact hAu (Set.eq_univ_of_forall h)
      have hkt : v i' k < v i' j' := hcl i' hi' j' hj' hne k hk
      refine ⟨v i' j', lt_of_le_of_lt (hn' i' k) hkt, hM' _ _, i', ?_⟩
      ext x
      constructor
      · rintro (rfl | hx)
        · exact hi'
        · by_contra hxA
          have := hcl i' hi' j' hj' hne x hxA
          omega
      · intro hx
        by_cases hxi : x = i'
        · exact Or.inl hxi
        · exact Or.inr (hmin ⟨(i', x), hi', hx, Ne.symm hxi⟩)

end PadicSections.GrothendieckTeichmullerTheory
