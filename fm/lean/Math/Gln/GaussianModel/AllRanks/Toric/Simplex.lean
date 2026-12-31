import Gln.GaussianModel.AllRanks.Toric.SegmentSums

noncomputable section

namespace Grand.Toric

open Finset GaussianFoundations

variable {E : Type} [AddCommGroup E] [Module ℚ E] {α : Type*} [Lattice α] [OrderBot α] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P Z : Val E → ℝ}

theorem markov [IsModularLattice α] {f : (ι → ℕ) → α} (U V : (ι → ℕ) → Prop) [DecidablePred U] [DecidablePred V]
    (h : ∀ a c i, (Icc a (a + (c + Pi.single i 1))).sup f ⊓ (Icc (a + Pi.single i 1) (a + Pi.single i 1 + (c + Pi.single i 1))).sup f ≤
      (Icc (a + Pi.single i 1) (a + Pi.single i 1 + c)).sup f)
    (unit : ∀ a, (∀ k ∈ Icc a (a + 1), U k) ∨ ∀ k ∈ Icc a (a + 1), V k) (a c : ι → ℕ) :
    {k ∈ Icc a (a + c) | U k}.sup f ⊓ {k ∈ Icc a (a + c) | V k}.sup f ≤ {k ∈ Icc a (a + c) | U k ∧ V k}.sup f := by
  induction c using WellFoundedLT.induction generalizing a with | _ c ih
  by_cases! l : ∀ i, c i ≤ 1
  · have l : Icc a (a + c) ⊆ Icc a (a + 1) := by gcongr; exact l
    rcases unit a with u | u
    exacts [inf_le_of_right_le (sup_mono fun k => by grind), inf_le_of_left_le (sup_mono fun k => by grind)]
  obtain ⟨i, l⟩ := l
  obtain ⟨c, rfl⟩ := le_iff_exists_add'.1 (show Pi.single i 1 + Pi.single i 1 ≤ c from fun j => by by_cases e : j = i <;> simp [e]; omega)
  replace ih := ih (c + Pi.single i 1) (by simp)
  replace h := h a c i
  have p := ih a
  have q := ih (a + Pi.single i 1)
  set A := Icc a (a + (c + Pi.single i 1))
  set B := Icc (a + Pi.single i 1) (a + Pi.single i 1 + (c + Pi.single i 1))
  set C := Icc (a + Pi.single i 1) (a + Pi.single i 1 + c)
  have mem (a b k : ι → ℕ) : k ∈ Icc a b ↔ (a i ≤ k i ∧ k i ≤ b i) ∧ ∀ j ≠ i, a j ≤ k j ∧ k j ≤ b j := by simp only [mem_Icc, Pi.le_def]; grind
  have e : Icc a (a + (c + (Pi.single i 1 + Pi.single i 1))) = A ∪ B := by
    ext k; simp +contextual [A, B, mem, -mem_Icc, ← or_and_right]; intro; omega
  have ca : C ⊆ A := Icc_subset_Icc (by simp) (le_of_eq (by ring))
  have cb : C ⊆ B := Icc_subset_Icc_right (by simp)
  simp only [e, filter_union, sup_union]
  refine (sup_inf_sup_le_of_sup_inf_sup_le ?_).trans (sup_le_sup p q)
  refine le_trans (inf_le_inf ?_ ?_) (h.trans (Finset.sup_le fun k m => ?_))
  iterate 2 exact sup_le (sup_mono (filter_subset ..)) (sup_mono (filter_subset ..))
  rcases unit k with u | u <;> replace u := u k (by simp)
  exacts [le_sup_of_le_left (le_inf (le_sup (by grind)) (le_sup (by grind))), le_sup_of_le_right (le_inf (le_sup (by grind)) (le_sup (by grind)))]

namespace Monomials

variable [RankLattice α] (M : Monomials E α d) (χ : ι → E)

def cell (P : Val E → ℝ) (k : ι → ℕ) : α := M.Γ (P + (box χ 1 + lin (pt χ k)))

omit [DecidableEq ι] in
theorem le_sup_cell {s : Finset (ι → ℕ)} (p : IsPolytope P) (z : IsPolytope Z)
    (h : ∀ ψ ∈ points Z, ∃ k ∈ s, ∃ t : ι → ℚ, ∑ i, t i • χ i = ψ ∧ ∀ i, k i ≤ t i ∧ t i ≤ k i + 1) : M.Γ (P + Z) ≤ s.sup (M.cell χ P) := by
  refine M.cover (p.add z) (fun _ => by fun_prop) fun ψ m => ?_
  rw [points_add p z] at m
  obtain ⟨a, m, b, n, rfl⟩ := m
  obtain ⟨k, u, t, rfl, l⟩ := h b n
  refine ⟨k, u, add_mem_points m ?_⟩
  rw [mem_points, box_eq, pt_eq, map_sum, map_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simpa [mem_points, sub_smul, Nat.cast_smul_eq_nsmul] using mem_points_seg.2 ⟨t i - k i, ⟨by linarith [l i], by linarith [l i]⟩, Eq.refl (_ • χ i)⟩

theorem sup_cell (p : IsPolytope P) (a c : ι → ℕ) : (Icc a (a + c)).sup (M.cell χ P) = M.Γ (P + (box χ (c + 1) + lin (pt χ a))) := by
  refine le_antisymm (Finset.sup_le fun k m => M.mono ?_) (M.le_sup_cell χ p (by fun_prop) fun ψ m => ?_)
  · obtain ⟨b, rfl⟩ := le_iff_exists_add.1 (mem_Icc.1 m).1
    simp only [map_add]; linear_combination pt_le_box χ (le_of_add_le_add_left (mem_Icc.1 m).2)
  rw [points_add (by fun_prop) (by simp), points_lin] at m
  obtain ⟨ψ, m, _, rfl, rfl⟩ := m
  simp only [box_eq, ← seg_nsmul, points_sum fun _ => isPolytope_seg _, Set.mem_fintype_sum, mem_points_seg] at m
  obtain ⟨g, m, rfl⟩ := m
  choose t l e using m
  refine ⟨a + fun i => min ⌊t i * (c i + 1)⌋₊ (c i), by simp [Pi.le_def], fun i => t i * (c i + 1) + a i, ?_, fun i => ?_⟩
  · simp only [pt_eq, ← sum_add_distrib, ← e, Pi.add_apply, Pi.one_apply]; exact sum_congr rfl fun i _ => by module
  obtain ⟨u, v⟩ := l i
  have := Nat.floor_le (show 0 ≤ t i * (c i + 1) by positivity)
  push_cast [Pi.add_apply]
  constructor <;> cases min_cases (⌊t i * (c i + 1)⌋₊ : ℚ) (c i) <;>
    linarith [Nat.lt_floor_add_one (t i * (c i + 1)), mul_le_of_le_one_left (show (0 : ℚ) ≤ c i + 1 by positivity) v]

theorem saturated_cone (p : IsPolytope P) (h : ∀ Z, IsZonotope Z → Saturated M.Γ (P + Z)) (z : IsZonotope Z) : Saturated M.Γ (0 ⊔ P + Z) := by
  classical
  have := RankLattice.isModular (α := α)
  have := z.polytope
  obtain ⟨s, u, v⟩ := isPolytope_iff.1 p
  refine M.saturated_of_near (by fun_prop) fun ψ => ⟨(#s + 1) • box (fun i : s => i.1) 1, by fun_prop, fun N pos => ?_⟩
  obtain ⟨χ, r, b⟩ := exists_root (fun i : s => i.1) pos
  refine ⟨(#s + 1) • box χ 1, by fun_prop, by rw [smul_comm, b], rk_mono ?_⟩
  let B : Finset (s → ℕ) := Icc 0 (0 + fun _ => N)
  let U Z := {k ∈ B | ∑ i, k i ≤ N + #s}.sup (M.cell χ Z)
  let V Z := {k ∈ B | N ≤ ∑ i, k i}.sup (M.cell χ Z)
  have bound {k : s → ℕ} (l : ∑ i, k i ≤ N + #s) : lin (pt χ k) ≤ 0 ⊔ P + #s • box χ 1 ∧ (N ≤ ∑ i, k i → lin (pt χ k) ≤ P + #s • box χ 1) := by
    suffices ∀ G : Val E, G (pt χ k) ≤ 0 ⊔ P G + #s * box χ 1 G ∧ (N ≤ ∑ i, k i → G (pt χ k) ≤ P G + #s * box χ 1 G) from
      ⟨fun G => by simpa using (this G).1, fun l G => by simpa using (this G).2 l⟩
    intro G
    have n : (0 : ℝ) < N := mod_cast pos
    obtain ⟨φ, m, e⟩ := v G
    have e : P G = N * G (χ ⟨φ, m⟩) := by rw [← nsmul_eq_mul, ← map_nsmul, r, e]
    have a : G (pt χ k) ≤ (∑ i, k i : ℕ) * G (χ ⟨φ, m⟩) := by
      rw [apply_pt, Nat.cast_sum, sum_mul]; gcongr with i
      exact le_of_mul_le_mul_left (by rw [← e, ← nsmul_eq_mul, ← map_nsmul, r]; exact u _ i.2 G) n
    have b : G (χ ⟨φ, m⟩) ≤ box χ 1 G := by simpa using pt_le_box χ (a := Pi.single ⟨φ, m⟩ 1) (b := 1) (fun i => by simp [Pi.single_apply]; split_ifs <;> omega) G
    have c : 0 ≤ box χ 1 G := box_nonneg χ 1 G
    generalize ∑ i, k i = t at *
    rify at l ⊢
    refine ⟨?_, fun l' => ?_⟩ <;> cases le_total 0 (G (χ ⟨φ, m⟩)) <;>
      nlinarith [le_max_left 0 (P G), le_max_right 0 (P G), t.cast_nonneg (α := ℝ), (#s).cast_nonneg (α := ℝ)]
  have low {Z} (z : IsPolytope Z) : M.Γ (Z + 0 ⊔ P) ≤ U Z := M.le_sup_cell χ z (by fun_prop) fun x m => by
    obtain ⟨c, c0, e, t⟩ := exists_mean (s := univ) (a := fun i : Option s => i.elim 0 (·.1)) (ψ := x) fun G => (le_max_iff.1 (m G)).elim
      (fun l => ⟨none, by simpa using l⟩) fun l => let ⟨φ, m, e⟩ := v G; ⟨some ⟨φ, m⟩, mem_univ _, l.trans e.ge⟩
    rw [Fintype.sum_option] at e t
    have f i := Nat.floor_le (mul_nonneg (c0 (some i)) N.cast_nonneg)
    have l : ∑ i : s, ⌊c i * N⌋₊ ≤ N := by qify; grw [sum_le_sum fun i _ => f i, ← sum_mul]; exact mul_le_of_le_one_left (by simp) (by linarith [c0 none])
    exact ⟨fun i => ⌊c i * N⌋₊, mem_filter.2 ⟨mem_Icc.2 ⟨zero_le, fun i => by simpa using (single_le_sum (by simp) (mem_univ i)).trans l⟩, l.trans le_self_add⟩,
      fun i => c i * N, by simpa [mul_smul, Nat.cast_smul_eq_nsmul, r] using e, fun i => ⟨f i, (Nat.lt_floor_add_one _).le⟩⟩
  have meet φ : U (Z + seg φ) ⊓ V Z ≤ M.Γ (P + (Z + (#s + 1) • box χ 1) + seg φ) := by
    refine (inf_le_inf_left _ (sup_mono_fun fun k _ => M.mono (by simp [seg_nonneg]) : V Z ≤ V (Z + seg φ))).trans
      ((markov _ _ (fun a c i => ?_) (fun a => ?_) _ _).trans (Finset.sup_le fun k m => M.mono ?_))
    · simp only [M.sup_cell χ (z.add_seg φ).polytope]
      convert M.saturated_zonotope ((z.add_seg φ).add ((isZonotope_box χ (c + 1)).add (.lin (pt χ (a + Pi.single i 1))))) (-χ i) using 3 <;>
        simp [seg_neg (χ i)] <;> ring
    · refine (le_total (∑ i, a i) N).imp (fun l k m => ?_) fun l k m => l.trans (sum_le_sum fun i _ => (mem_Icc.1 m).1 i)
      exact (sum_le_sum fun i _ => (mem_Icc.1 m).2 i).trans (by simpa [sum_add_distrib] using l)
    · obtain ⟨-, a, b⟩ := mem_filter.1 m
      rw [succ_nsmul]; linear_combination (bound a).2 b
  have whole {Z} (z : IsPolytope Z) : U Z ⊔ V Z = M.Γ (Z + box χ ((fun _ => N) + 1)) := by
    rw [← sup_union, ← filter_or, filter_true_of_mem (by omega), M.sup_cell χ z]; simp
  have up φ : U Z ≤ U (Z + seg φ) := sup_mono_fun fun k _ => M.mono (by simp [seg_nonneg])
  have cube : U (Z + seg ψ) ⊓ U (Z + seg (-ψ)) ≤ U Z ⊔ V Z := by
    grw [whole this, ← M.saturated_zonotope (z.add (isZonotope_box χ _)) ψ, add_right_comm, add_right_comm _ _ (seg _), ← whole (by fun_prop),
      ← whole (by fun_prop), ← le_sup_left, ← le_sup_left]
  calc _ ≤ U (Z + seg ψ) ⊓ U (Z + seg (-ψ)) := by simp only [add_rotate (0 ⊔ P)]; exact inf_le_inf (low (by fun_prop)) (low (by fun_prop))
    _ ≤ (U Z ⊔ V Z) ⊓ _ := le_inf cube le_rfl
    _ ≤ _ := ?_
  rw [sup_inf_assoc_of_le _ (le_inf (up _) (up _))]
  refine sup_le (Finset.sup_le fun k m => M.mono (by rw [succ_nsmul]; linear_combination (bound (mem_filter.1 m).2).1)) ?_
  refine le_trans ?_ ((h _ (z.add ((isZonotope_box χ 1).nsmul (#s + 1))) ψ).trans (M.mono (by simp [add_assoc])))
  grw [← meet, ← meet]; order

theorem segExact : SegExact M.Γ where
  mono p q l := M.mono l
  span {P} φ p := by
    have := M.span (p.sub_lin φ) φ
    rw [sup_comm] at this
    rw [seg_neg]; ring_nf at this ⊢; exact this.le
  saturated {P} p := by
    suffices ∀ Z, IsZonotope Z → Saturated M.Γ (P + Z) by simpa using this 0 .zero
    refine p.induction (fun φ Z z => M.saturated_zonotope (.add (.lin φ) z)) fun P φ p h Z z => ?_
    have := M.saturated_cone (p.sub_lin φ) (fun Z z => by simpa [sub_eq_add_neg, add_assoc] using h _ (.add (.lin (-φ)) z)) (.add (.lin φ) z)
    rwa [← add_assoc, sup_add _ _ (lin φ), zero_add, sub_add_cancel] at this

theorem exists_numbers : ∃ Y : Numbers E d, ∀ P, IsPolytope P → Y.num (Chow.of P ^ d) / d.factorial = rk (M.Γ P) :=
  M.segExact.exists_numbers (fun _ φ p => M.rk_add_lin p φ) fun _ => M.exists_bound

end Monomials

end Grand.Toric
