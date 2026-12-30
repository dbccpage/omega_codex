import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.PadicLinearIndependence

def LIs {G : Type} [AddCommGroup G] {R : ℕ} (b : Fin R → G) (s : Finset (Fin R)) : Prop :=
  ∀ g : Fin R → ℤ, (∀ j ∉ s, g j = 0) → ∑ j, g j • b j = 0 → ∀ j, g j = 0

theorem matrix_eq_zero_of_linearIndependent_coeffs {l : ℕ} [Fact l.Prime] {R : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℚ_[l] V]
    (b : Fin R → G) (M : Fin R → V)
    (h1 : ∀ g : Fin R → ℤ, ∑ j, g j • b j = 0 → ∑ j, g j • M j = 0)
    (h4 : ∀ s : Finset (Fin R), LIs b s → ∀ q : Fin R → ℚ_[l], (∀ j ∉ s, q j = 0) →
      ∑ j, q j • M j = 0 → ∀ j ∈ s, q j = 0)
    (c : Fin R → ℤ_[l]) (hc : LinearIndependent ℤ c) (hsum : ∑ j, (c j : ℚ_[l]) • M j = 0) :
    ∀ j, M j = 0 := by
  obtain ⟨s, hsF, hsmax⟩ := Finset.exists_max_image (Finset.univ.filter fun s : Finset (Fin R) => LIs b s)
    Finset.card ⟨∅, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro g hg _ j; exact hg j (Finset.notMem_empty j)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsF hsmax
  have hrel : ∀ j, ∃ d : ℤ, d ≠ 0 ∧ ∃ e : Fin R → ℤ, (∀ i ∉ s, e i = 0) ∧ d • M j = ∑ i, e i • M i := by
    intro j
    by_cases hj : j ∈ s
    · refine ⟨1, one_ne_zero, Pi.single j 1, fun i hi => ?_, ?_⟩
      · rw [Pi.single_apply, if_neg (by rintro rfl; exact hi hj)]
      · rw [one_smul, Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_apply, if_neg hi, zero_smul])
          (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, one_smul]
    · have hnot : ¬ LIs b (insert j s) := by
        intro hli
        have := hsmax _ hli
        rw [Finset.card_insert_of_notMem hj] at this
        omega
      simp only [LIs, not_forall] at hnot
      obtain ⟨g, hgs, hgb, i₀, hi₀⟩ := hnot
      have hgj : g j ≠ 0 := by
        intro hgj
        apply hi₀
        refine hsF g (fun i hi => ?_) hgb i₀
        by_cases hij : i = j
        · rw [hij]; exact hgj
        · exact hgs i (by simp [hij, hi])
      refine ⟨g j, hgj, fun i => if i = j then 0 else -g i, fun i hi => ?_, ?_⟩
      · by_cases hij : i = j
        · simp [hij]
        · simp only [if_neg hij, neg_eq_zero]; exact hgs i (by simp [hij, hi])
      · have hM := h1 g hgb
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hM
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        dsimp only
        rw [if_pos rfl, zero_smul, zero_add]
        have e2 : ∑ x ∈ Finset.univ.erase j, (if x = j then 0 else -g x) • M x =
            -∑ x ∈ Finset.univ.erase j, g x • M x := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [if_neg (Finset.ne_of_mem_erase hx), neg_smul]
        rw [e2]
        exact eq_neg_of_add_eq_zero_left hM
  choose d hd e he hde using hrel
  have hde' : ∀ j, (d j : ℚ_[l]) • M j = ∑ i, (e j i : ℚ_[l]) • M i := by
    intro j
    rw [Int.cast_smul_eq_zsmul, hde j]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Int.cast_smul_eq_zsmul]
  set D : Fin R → ℤ := fun j => ∏ i ∈ Finset.univ.erase j, d i with hDdef
  have hD : ∀ j, D j ≠ 0 := fun j => Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  have hP : ∀ j, (∏ i, d i) = D j * d j := fun j => by
    rw [hDdef]; dsimp only; rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  set q : Fin R → ℚ_[l] := fun i => ∑ j, (c j : ℚ_[l]) * ((D j * e j i : ℤ) : ℚ_[l]) with hqdef
  have hq : ∑ i, q i • M i = 0 := by
    have key : ∑ i, q i • M i = ((∏ i, d i : ℤ) : ℚ_[l]) • ∑ j, (c j : ℚ_[l]) • M j := by
      rw [Finset.smul_sum]
      simp only [hqdef, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have e1 : ((∏ i, d i : ℤ) : ℚ_[l]) • ((c j : ℚ_[l]) • M j) =
          ((c j : ℚ_[l]) * (D j : ℚ_[l])) • ((d j : ℚ_[l]) • M j) := by
        rw [smul_smul, smul_smul, hP j]; congr 1; push_cast; ring
      rw [e1, hde' j, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul]; congr 1; push_cast; ring
    rw [key, hsum, smul_zero]
  have hqs : ∀ i ∉ s, q i = 0 := by
    intro i hi
    simp only [hqdef, he _ i hi, mul_zero, Int.cast_zero, Finset.sum_const_zero]
  have hq0 : ∀ i, q i = 0 := by
    intro i
    by_cases hi : i ∈ s
    · exact h4 s hsF q hqs hq i hi
    · exact hqs i hi
  have hz : ∀ i j, D j * e j i = 0 := by
    intro i
    have h0 := hq0 i
    rw [Fintype.linearIndependent_iff] at hc
    apply hc (fun j => D j * e j i)
    rw [← PadicInt.coe_eq_zero]
    simpa [hqdef, zsmul_eq_mul, mul_comm] using h0
  have he0 : ∀ j i, e j i = 0 := fun j i => (mul_eq_zero.mp (hz i j)).resolve_left (hD j)
  intro j
  have h5 := hde' j
  rw [Finset.sum_eq_zero (fun i _ => by rw [he0 j i, Int.cast_zero, zero_smul])] at h5
  exact (smul_eq_zero.mp h5).resolve_left (Int.cast_ne_zero.mpr (hd j))

end PadicSections.G.PadicLinearIndependence
