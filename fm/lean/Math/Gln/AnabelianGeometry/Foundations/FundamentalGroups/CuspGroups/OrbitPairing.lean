import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.OrbitFibres

namespace PadicSections
namespace G

open MulAction

open Classical in
theorem sum_stabilizerInverseIndex_eq_sum_card_mul {G X : Type} [Group G] [MulAction G X] [Fintype X] {K : Subgroup G}
    (T : Finset (Subgroup G)) (hT : ∀ q : X, stabilizer G q ∈ T) :
    ∑ q : X, stabilizerInverseIndex K (stabilizer G q) =
      ∑ D ∈ T, ((Finset.univ.filter fun q : X => stabilizer G q = D).card : ℚ) * stabilizerInverseIndex K D := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := fun q => stabilizer G q)
    (fun q _ => hT q)]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.1 hq).2]), Finset.sum_const,
    nsmul_eq_mul]

open Classical in
theorem sum_stabilizerInverseIndex_eq_sum_orbits {G X : Type} [Group G] [MulAction G X] [Fintype X] {K : Subgroup G}
    (hKn : K.Normal) {n : ℕ} (c : X → Fin n) (hc : ∀ i, ∃ q, c q = i)
    (exists_place_above₆ : ∀ q q₁ : X, c q = c q₁ ↔ ∃ σ : G, σ • q = q₁) :
    ∑ q : X, stabilizerInverseIndex K (stabilizer G q) =
      ∑ i : Fin n, if stabilizer G (Classical.choose (hc i)) ≠ K then 1 else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := c)
    (fun q _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_fiber_stabilizerInverseIndex hKn c exists_place_above₆ i _ (Classical.choose_spec (hc i))

theorem orbitsMatchByStabilizers_holds : OrbitsMatchByStabilizers := by
  intro G _ K hKf hKn Q Q' _ _ _ _ n c c' hc hc' exists_place_above₆ hfib' hK hK' hcy hcy' hN i
  classical
  haveI := Fintype.ofFinite Q
  haveI := Fintype.ofFinite Q'
  have hE := card_stabilizer_eq_of_cyclic_counts K Q Q' hcy hcy' hN
  obtain ⟨q0, hq0⟩ := hc i
  by_cases h0 : stabilizer G q0 = K
  · have key : ∃ q1 : Q', stabilizer G q1 = K := by
      by_contra hno
      push Not at hno
      let T : Finset (Subgroup G) := Finset.univ.image (fun q : Q => stabilizer G q) ∪
        Finset.univ.image (fun q : Q' => stabilizer G q)
      have hTQ : ∀ q : Q, stabilizer G q ∈ T := fun q =>
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
      have hTQ' : ∀ q : Q', stabilizer G q ∈ T := fun q =>
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
      have hw : ∑ q : Q, stabilizerInverseIndex K (stabilizer G q) =
          ∑ q : Q', stabilizerInverseIndex K (stabilizer G q) := by
        rw [sum_stabilizerInverseIndex_eq_sum_card_mul T hTQ, sum_stabilizerInverseIndex_eq_sum_card_mul T hTQ']
        refine Finset.sum_congr rfl fun D hD => ?_
        by_cases hDK : D = K
        · simp [stabilizerInverseIndex, hDK]
        · have hKD : K ≤ D := by
            rcases Finset.mem_union.1 hD with h | h
            · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h; exact hK q
            · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h; exact hK' q
          rw [hE D hDK hKD]
      rw [sum_stabilizerInverseIndex_eq_sum_orbits hKn c hc exists_place_above₆, sum_stabilizerInverseIndex_eq_sum_orbits hKn c' hc' hfib'] at hw
      have h1 : (∑ j : Fin n, if stabilizer G (Classical.choose (hc' j)) ≠ K then (1 : ℚ) else 0) = n := by
        rw [Finset.sum_congr rfl (fun j _ => if_pos (hno _))]
        simp
      have h2 : (∑ j : Fin n, if stabilizer G (Classical.choose (hc j)) ≠ K then (1 : ℚ) else 0) < n := by
        have hi0 : stabilizer G (Classical.choose (hc i)) = K := by
          obtain ⟨σ, hσ⟩ := (exists_place_above₆ q0 (Classical.choose (hc i))).1 (hq0.trans (Classical.choose_spec (hc i)).symm)
          rw [← hσ]
          exact stabilizer_smul_eq_of_normal hKn σ q0 h0
        calc (∑ j : Fin n, if stabilizer G (Classical.choose (hc j)) ≠ K then (1 : ℚ) else 0)
            < ∑ j : Fin n, (1 : ℚ) := by
              apply Finset.sum_lt_sum
              · intro j _; split_ifs <;> norm_num
              · exact ⟨i, Finset.mem_univ _, by rw [if_neg (not_not.2 hi0)]; norm_num⟩
          _ = n := by simp
      rw [hw, h1] at h2
      exact lt_irrefl _ h2
    obtain ⟨q1, hs1⟩ := key
    refine ⟨c' q1, fun q hq => ⟨q1, rfl, ?_⟩⟩
    obtain ⟨σ, rfl⟩ := (exists_place_above₆ q0 q).1 (hq0.trans hq.symm)
    rw [hs1, stabilizer_smul_eq_of_normal hKn σ q0 h0]
  · have hpos : 0 < (Finset.univ.filter fun q : Q => stabilizer G q = stabilizer G q0).card :=
      Finset.card_pos.2 ⟨q0, by simp⟩
    rw [hE (stabilizer G q0) h0 (hK q0)] at hpos
    obtain ⟨q1, hq1⟩ := Finset.card_pos.1 hpos
    have hs1 : stabilizer G q1 = stabilizer G q0 := (Finset.mem_filter.1 hq1).2
    refine ⟨c' q1, fun q hq => ?_⟩
    obtain ⟨σ, rfl⟩ := (exists_place_above₆ q0 q).1 (hq0.trans hq.symm)
    refine ⟨σ • q1, ((hfib' q1 (σ • q1)).2 ⟨σ, rfl⟩).symm, ?_⟩
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj, hs1]

end G
end PadicSections
