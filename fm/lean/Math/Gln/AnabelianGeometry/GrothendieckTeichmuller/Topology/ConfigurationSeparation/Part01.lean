import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace NestedScales
open NestedConfigurationExpansion Classical
variable {I : Type} {L : List (Set I)} {c : Set I → I → ℂ} {z : Set I → ℂ}

theorem mem_nodes₂ {A : Set I} : A ∈ nd L ↔ A = Set.univ ∨ A ∈ L := by
  simp [nd]

theorem nest (h : Lam L) {A B : Set I} (hA : A ∈ nd L) (hB : B ∈ nd L) {i : I}
    (iA : i ∈ A) (iB : i ∈ B) : A ⊆ B ∨ B ⊆ A := by
  rcases mem_nodes₂.1 hA with rfl | hA
  · exact Or.inr (Set.subset_univ _)
  rcases mem_nodes₂.1 hB with rfl | hB
  · exact Or.inl (Set.subset_univ _)
  rcases h A hA B hB with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (Set.disjoint_left.1 h iA iB).elim

theorem mem_of_mem_nodes_of_ssubset {A B : Set I} (hA : A ∈ nd L) (h : A ⊂ B) : A ∈ L := by
  rcases mem_nodes₂.1 hA with rfl | hA
  · exact (h.2 (Set.subset_univ _)).elim
  · exact hA

theorem weightedCentre_eq_of_mem_node (ha : Adm L c) {A : Set I} (hA : A ∈ nd L) {i j : I} (hi : i ∈ A) (hj : j ∈ A) :
    wc L c z A i = wc L c z A j := by
  unfold wc
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.mem_filter] at hB
  rw [(ha B hB.1 i (hB.2.1 hi) j (hB.2.1 hj)).2 (Or.inr ⟨A, mem_of_mem_nodes_of_ssubset hA hB.2, hB.2, hi, hj⟩)]

theorem split (h : Lam L) {A : Set I} (hA : A ∈ nd L) {i : I} (hi : i ∈ A) :
    F L c z i = wc L c z A i +
      ∑ B ∈ (nd L).filter (fun B => i ∈ B ∧ B ⊆ A), c B i * scale₃ L z B := by
  unfold F wc
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B hB => ?_
  by_cases iB : i ∈ B
  · by_cases h1 : B ⊆ A
    · have : ¬ A ⊂ B := fun h => h.2 h1
      simp [iB, h1, this]
    · have : A ⊂ B := ⟨(nest h hA hB hi iB).resolve_right h1, h1⟩
      simp [iB, h1, this]
  · have : ¬ A ⊂ B := fun h => iB (h.1 hi)
    simp [iB, this]

theorem split2 (h : Lam L) {A : Set I} (hA : A ∈ nd L) {i : I} (hi : i ∈ A) :
    F L c z i = wc L c z A i + c A i * scale₃ L z A +
      ∑ B ∈ (nd L).filter (fun B => i ∈ B ∧ B ⊂ A), c B i * scale₃ L z B := by
  rw [split h hA hi, add_assoc]
  have : (nd L).filter (fun B => i ∈ B ∧ B ⊆ A) =
      insert A ((nd L).filter (fun B => i ∈ B ∧ B ⊂ A)) := by
    ext B
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases h3.eq_or_ssubset with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨hA, hi, subset_rfl⟩
      · exact ⟨h1, h2, h3.1⟩
  rw [this, Finset.sum_insert]
  intro h
  exact (Finset.mem_filter.1 h).2.2.2 subset_rfl

theorem scl_eq_mul_prod_of_subset (h : Lam L) {A A' : Set I} (hA : A ∈ nd L) (hs : A' ⊆ A) {i : I} (hi : i ∈ A') :
    scale₃ L z A' = scale₃ L z A * ∏ B ∈ (nd L).filter (fun B => A' ⊆ B ∧ B ⊂ A), z B := by
  unfold scale₃
  simp only [Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun B hB => ?_
  by_cases iB : A' ⊆ B
  · by_cases h1 : A ⊆ B
    · have : ¬ B ⊂ A := fun h => h.2 h1
      simp [iB, h1, this]
    · have : B ⊂ A := ⟨(nest h hA hB (hs hi) (iB hi)).resolve_left h1, h1⟩
      simp [iB, h1, this]
  · have : ¬ A ⊆ B := fun h => iB (hs.trans h)
    simp [iB, this]

theorem bound (h : Lam L) (ht : Tm L c z) {D : Set I} (hD : D ∈ nd L) {i k : I} (hi : i ∈ D)
    (hk : k ∈ D) (hn : ¬ Sib L D i k) (S : Finset (Set I))
    (hS : ∀ B ∈ S, B ∈ nd L ∧ i ∈ B ∧ B ⊂ D) :
    16 * ‖∑ B ∈ S, c B i * scale₃ L z B‖ ≤ ‖scale₃ L z D * (c D i - c D k)‖ := by
  have hN : (0 : ℝ) < (nd L).card := by
    exact_mod_cast Finset.card_pos.2 ⟨D, hD⟩
  have hc : (S.card : ℝ) ≤ (nd L).card := by
    exact_mod_cast Finset.card_le_card fun B hB => (hS B hB).1
  have h1 : ∀ B ∈ S, 16 * ((nd L).card : ℝ) * ‖c B i * scale₃ L z B‖ ≤
      ‖scale₃ L z D * (c D i - c D k)‖ := by
    intro B hB
    obtain ⟨a, b, d⟩ := hS B hB
    have := ht.2 D hD B a d i b i hi k hk (Or.inl rfl) hn
    rw [scl_eq_mul_prod_of_subset h hD d.1 b, mul_left_comm (c B i), norm_mul (scale₃ L z D), norm_mul (scale₃ L z D),
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  have h2 := Finset.sum_le_card_nsmul S _ _ h1
  rw [← Finset.mul_sum, nsmul_eq_mul] at h2
  have h3 := norm_sum_le S (fun B => c B i * scale₃ L z B)
  have h4 := mul_le_mul_of_nonneg_right hc (norm_nonneg (scale₃ L z D * (c D i - c D k)))
  have h5 := mul_le_mul_of_nonneg_left h3 hN.le
  refine le_of_mul_le_mul_left ?_ hN
  linarith

theorem sibling_comm {A : Set I} {i j : I} (h : Sib L A i j) : Sib L A j i := by
  rcases h with h | ⟨B, a, b, d, e⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨B, a, b, e, d⟩

theorem lead (h : Lam L) (ha : Adm L c) (ht : Tm L c z) (i j : I) (hij : i ≠ j) :
    ∃ A ∈ nd L, i ∈ A ∧ j ∈ A ∧ ¬ Sib L A i j ∧ (∀ B ∈ nd L, i ∈ B → j ∈ B → A ⊆ B) ∧
    8 * ‖F L c z i - F L c z j - scale₃ L z A * (c A i - c A j)‖ ≤
      ‖scale₃ L z A * (c A i - c A j)‖ := by
  obtain ⟨A, hA, hm⟩ := Finset.exists_minimal (s := (nd L).filter (fun B => i ∈ B ∧ j ∈ B))
    ⟨Set.univ, by simp [mem_nodes₂]⟩
  simp only [Finset.mem_filter] at hA hm
  obtain ⟨hA, hi, hj⟩ := hA
  have hl : ∀ B ∈ nd L, i ∈ B → j ∈ B → A ⊆ B := fun B hB a b =>
    (nest h hA hB hi a).elim id fun e => hm ⟨hB, a, b⟩ e
  have hn : ¬ Sib L A i j := by
    rintro (e | ⟨B, a, b, d, e⟩)
    · exact hij e
    · exact b.2 (hl B (mem_nodes₂.2 (Or.inr a)) d e)
  refine ⟨A, hA, hi, hj, hn, hl, ?_⟩
  have b1 := bound h ht hA hi hj hn ((nd L).filter (fun B => i ∈ B ∧ B ⊂ A))
    (fun B hB => Finset.mem_filter.1 hB)
  have b2 := bound h ht hA hj hi (fun e => hn (sibling_comm e))
    ((nd L).filter (fun B => j ∈ B ∧ B ⊂ A)) (fun B hB => Finset.mem_filter.1 hB)
  rw [norm_mul, norm_sub_rev, ← norm_mul] at b2
  rw [split2 h hA hi, split2 h hA hj, weightedCentre_eq_of_mem_node ha hA hi hj]
  generalize (∑ B ∈ (nd L).filter (fun B => i ∈ B ∧ B ⊂ A), c B i * scale₃ L z B) = x at *
  generalize (∑ B ∈ (nd L).filter (fun B => j ∈ B ∧ B ⊂ A), c B j * scale₃ L z B) = y at *
  have e : wc L c z A j + c A i * scale₃ L z A + x - (wc L c z A j + c A j * scale₃ L z A + y) -
      scale₃ L z A * (c A i - c A j) = x - y := by ring
  rw [e]
  have := norm_sub_le x y
  linarith

theorem pos (ha : Adm L c) (ht : Tm L c z) {A : Set I} (hA : A ∈ nd L) {i j : I} (hi : i ∈ A)
    (hj : j ∈ A) (hn : ¬ Sib L A i j) : 0 < ‖scale₃ L z A * (c A i - c A j)‖ := by
  refine norm_pos_iff.2 (mul_ne_zero ?_ (sub_ne_zero.2 fun e => hn ((ha A hA i hi j hj).1 e)))
  exact Finset.prod_ne_zero_iff.2 fun B _ => ht.1 B

theorem scl_rz_eq_ite {D : Set I} (hD : D ∈ nd L) (u : ℂ) (B : Set I) :
    scale₃ L (rz z D u) B = if B ⊆ D then u * scale₃ L z B else scale₃ L z B := by
  unfold scale₃ rz
  split_ifs with hb
  · have hm : D ∈ (nd L).filter (B ⊆ ·) := Finset.mem_filter.2 ⟨hD, hb⟩
    rw [Finset.prod_update_of_mem hm, Finset.prod_eq_mul_prod_diff_singleton_of_mem hm z, mul_assoc]
  · exact Finset.prod_update_of_notMem (fun e => hb (Finset.mem_filter.1 e).2) _ _

end NestedScales

open NestedConfigurationExpansion NestedScales Classical in
theorem NestedScales.main : WindingAndOrder.S1 := by
  intro I _ L c z h ha ht
  refine ⟨lead h ha ht, ?_, ?_, fun A hA a h1 a' h2 => weightedCentre_eq_of_mem_node ha hA h1 h2, ?_, ?_⟩
  · intro i j e
    by_contra hij
    obtain ⟨A, hA, hi, hj, hn, -, hb⟩ := lead h ha ht i j hij
    have := pos ha ht hA hi hj hn
    rw [e, sub_self, zero_sub, norm_neg] at hb
    linarith
  · intro z' hz
    refine ⟨fun B e => ht.1 B (by rw [← norm_eq_zero, ← hz, e, norm_zero]), ?_⟩
    intro A hA A' hA' hs i hi j hj k hk s1 s2
    have := ht.2 A hA A' hA' hs i hi j hj k hk s1 s2
    simpa only [norm_mul, norm_prod, hz] using this
  · intro A hA a h1 i hi k hk
    obtain ⟨D, hD, iD, kD, hn, -, hb⟩ := lead h ha ht i k (fun e => hk (e ▸ hi))
    have hp := pos ha ht hD iD kD hn
    have hnd : ¬ D ⊆ A := fun e => hk (e kD)
    have hAD : A ⊂ D := ⟨(nest h hA hD hi iD).resolve_right hnd, hnd⟩
    have b1 := bound h ht hD iD kD hn ((nd L).filter (fun B => i ∈ B ∧ B ⊆ A))
      (fun B hB => by
        obtain ⟨p, q, r⟩ := Finset.mem_filter.1 hB
        exact ⟨p, q, ssubset_of_subset_of_ssubset r hAD⟩)
    rw [← sub_eq_of_eq_add' (split h hA hi), weightedCentre_eq_of_mem_node ha hA hi h1] at b1
    generalize scale₃ L z D * (c D i - c D k) = m at *
    generalize F L c z i = x at *
    generalize F L c z k = y at *
    generalize wc L c z A a = w at *
    have t1 := norm_sub_le ((x - w) - (y - w)) (x - y - m)
    have t2 := norm_sub_le (x - w) (y - w)
    rw [show (x - w) - (y - w) - (x - y - m) = m by ring] at t1
    linarith
  · intro D hD a h1 u i
    split_ifs with hi
    · rw [weightedCentre_eq_of_mem_node ha hD h1 hi, sub_eq_of_eq_add' (split h hD hi), split h hD hi, Finset.mul_sum]
      congr 1
      · unfold wc
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [scl_rz_eq_ite hD, if_neg (Finset.mem_filter.1 hB).2.2]
      · refine Finset.sum_congr rfl fun B hB => ?_
        rw [scl_rz_eq_ite hD, if_pos (Finset.mem_filter.1 hB).2.2]; ring
    · unfold F
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [scl_rz_eq_ite hD, if_neg fun e => hi (e (Finset.mem_filter.1 hB).2)]

end PadicSections.GrothendieckTeichmullerTheory
