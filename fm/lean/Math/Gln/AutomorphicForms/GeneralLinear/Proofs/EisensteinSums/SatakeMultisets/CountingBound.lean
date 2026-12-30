import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumsVandermonde

open Filter
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeCountingBound
open GeneralLinearForms.EisensteinSums

theorem cnt {X Y : Type} (D : X → Multiset Y) (y : Y) (t : Finset X) (ht : ∀ x, y ∈ D x → x ∈ t) (m : Multiset X) :
    (m.bind D).count y = ∑ x ∈ t, m.count x * (D x).count y := by
  rw [Multiset.count_bind, Finset.sum_multiset_map_count]
  simp only [smul_eq_mul]
  have h1 : ∑ x ∈ m.toFinset, m.count x * (D x).count y = ∑ x ∈ m.toFinset ∪ t, m.count x * (D x).count y := by
    apply Finset.sum_subset Finset.subset_union_left
    intro x _ hx
    rw [Multiset.count_eq_zero_of_notMem (fun h => hx (Multiset.mem_toFinset.2 h)), zero_mul]
  have h2 : ∑ x ∈ t, m.count x * (D x).count y = ∑ x ∈ m.toFinset ∪ t, m.count x * (D x).count y := by
    apply Finset.sum_subset Finset.subset_union_right
    intro x _ hx
    rw [Multiset.count_eq_zero_of_notMem (fun h => hx (ht x h)), mul_zero]
  rw [h1, h2]

theorem main : St_bd := by
  intro X Y D hfin
  refine ⟨?_, ?_⟩
  · intro 𝒰 Z B h y
    have hall : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ x ∈ (hfin y).toFinset, (Z j).count x = B.count x :=
      (Filter.eventually_all_finset _).2 fun x _ => h x
    refine hall.mono fun j hj => ?_
    have ht : ∀ x, y ∈ D x → x ∈ (hfin y).toFinset := fun x hx => (hfin y).mem_toFinset.2 hx
    show ((Z j).bind D).count y = (B.bind D).count y
    rw [cnt D y _ ht, cnt D y _ ht]
    exact Finset.sum_congr rfl fun x hx => by rw [hj x hx]
  · intro hD U
    let t : Finset X := U.toFinset.biUnion fun y => (hfin y).toFinset
    apply (Set.finite_Iic (Multiset.card U • t.val)).subset
    intro B hB
    have hB' : B.bind D = U := hB
    show B ≤ Multiset.card U • t.val
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ B
    · obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero (hD x)
      have hyU : y ∈ U := by rw [← hB']; exact Multiset.mem_bind.2 ⟨x, hx, hy⟩
      have hxt : x ∈ t := Finset.mem_biUnion.2 ⟨y, Multiset.mem_toFinset.2 hyU, (hfin y).mem_toFinset.2 hy⟩
      rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem t.nodup hxt, mul_one]
      refine (Multiset.count_le_card x B).trans ?_
      rw [← hB', Multiset.card_bind]
      have := Multiset.card_nsmul_le_sum (s := B.map (Multiset.card ∘ D)) (a := 1) (by
        intro n hn
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hn
        exact Multiset.card_pos.2 (hD z))
      simpa using this
    · rw [Multiset.count_eq_zero_of_notMem hx]; exact Nat.zero_le _

end GeneralLinearForms.Proofs₂.SatakeCountingBound
