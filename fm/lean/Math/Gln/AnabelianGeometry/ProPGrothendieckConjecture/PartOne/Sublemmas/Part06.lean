import Mathlib

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open scoped Classical in
theorem c1_cnt {I W : Type} [Fintype I] [Fintype W] (π : W → I) (n : W → ℕ) (d : I → ℕ) (q : ℕ) (NP : I → Prop) (g : I → ℤ) (g' : W → ℤ) (G G' : ℤ)
    (q2 : 2 ≤ q) (dpos : ∀ i, 0 < d i) (npos : ∀ w, 0 < n w) (nd : ∑ w, d (π w) * n w = (∑ i, d i) * q)
    (h1 : ∀ i, NP i → (∃ w, π w = i) ∧ ∀ w, π w = i → q ≤ n w) (h2 : ∀ i, ¬ NP i → ∃ f : Fin q → W, Function.Injective f ∧ ∀ k, π (f k) = i)
    (hg : ∀ w, (n w = 1 ∨ (n w = q ∧ NP (π w))) → g' w - 1 = n w * (g (π w) - 1))
    (s1 : ∑ i, g i = G) (s2 : ∑ w, g' w = G') (hur : G' - 1 = q * (G - 1)) : ∃! i, NP i := by
  have mf : ∀ {i w}, w ∈ Finset.univ.filter (fun w => π w = i) ↔ π w = i := by simp
  have A : ∑ w, d (π w) * n w = ∑ i, d i * ∑ w with π w = i, n w := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := π)]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w m => by rw [mf.1 m]
  have cq : ∀ i, ¬ NP i → q ≤ (Finset.univ.filter (fun w => π w = i)).card := fun i h => by
    obtain ⟨f, inj, hf⟩ := h2 i h
    simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin q))) f (fun k _ => mf.2 (hf k)) inj.injOn
  have cs : ∀ i, (Finset.univ.filter (fun w => π w = i)).card ≤ ∑ w with π w = i, n w := fun i => by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun w _ => npos w
  have B : ∀ i, q ≤ ∑ w with π w = i, n w := fun i => by
    by_cases h : NP i
    · obtain ⟨⟨w, e⟩, k⟩ := h1 i h
      exact (k w e).trans (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mf.2 e))
    · exact (cq i h).trans (cs i)
  have C : ∀ i, ∑ w with π w = i, n w = q := fun i => by
    have e : ∑ i, d i * q = ∑ i, d i * ∑ w with π w = i, n w := by rw [← A, nd, Finset.sum_mul]
    exact (Nat.eq_of_mul_eq_mul_left (dpos i) ((Finset.sum_eq_sum_iff_of_le fun i _ => Nat.mul_le_mul_left (d i) (B i)).1 e i (Finset.mem_univ i))).symm
  have D1 : ∀ i, NP i → (Finset.univ.filter (fun w => π w = i)).card = 1 ∧ ∀ w, π w = i → n w = q := fun i h => by
    obtain ⟨⟨w, e⟩, k⟩ := h1 i h
    have u := Finset.card_nsmul_le_sum _ n q fun w m => k w (mf.1 m)
    rw [C i, smul_eq_mul] at u
    have p : 0 < (Finset.univ.filter (fun w => π w = i)).card := Finset.card_pos.2 ⟨w, mf.2 e⟩
    refine ⟨by nlinarith, fun w e => le_antisymm ?_ (k w e)⟩
    exact (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mf.2 e)).trans (C i).le
  have D2 : ∀ i, ¬ NP i → (Finset.univ.filter (fun w => π w = i)).card = q ∧ ∀ w, π w = i → n w = 1 := fun i h => by
    have c := le_antisymm ((cs i).trans (C i).le) (cq i h)
    refine ⟨c, fun w e => ?_⟩
    have e1 : ∑ w with π w = i, 1 = ∑ w with π w = i, n w := by rw [← Finset.card_eq_sum_ones, c, C i]
    exact ((Finset.sum_eq_sum_iff_of_le fun w _ => npos w).1 e1 w (mf.2 e)).symm
  have E : ∀ w, g' w = 1 + n w * (g (π w) - 1) := fun w => by
    have := hg w (by
      by_cases h : NP (π w)
      · exact .inr ⟨(D1 _ h).2 w rfl, h⟩
      · exact .inl ((D2 _ h).2 w rfl))
    linarith
  have S : ∑ w, (n w : ℤ) * (g (π w) - 1) = q * (G - Fintype.card I) := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := π), ← s1]
    have : ∀ i, ∑ w with π w = i, (n w : ℤ) * (g (π w) - 1) = q * (g i - 1) := fun i => by
      rw [← C i, Nat.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun w m => by rw [mf.1 m]
    simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have cW : (Fintype.card W : ℤ) = ∑ i, (if NP i then (1 : ℤ) else q) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [(D1 i h).1, Nat.cast_one]
    · rw [(D2 i h).1]
  have e2 : ∑ i, (if NP i then (1 : ℤ) else q) = q * Fintype.card I - (q - 1) * (Finset.univ.filter NP).card := by
    have : ∀ i, (if NP i then (1 : ℤ) else q) = q - (q - 1) * (if NP i then 1 else 0) := fun i => by split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole, Finset.card_univ, nsmul_eq_mul]
    ring
  have T : G' = Fintype.card W + q * (G - Fintype.card I) := by
    rw [← s2, ← S, ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [E w]; simp
  have r1 : ((Finset.univ.filter NP).card : ℤ) = 1 := by
    have q1 : (q : ℤ) - 1 ≠ 0 := by omega
    have : ((q : ℤ) - 1) * (Finset.univ.filter NP).card = (q - 1) * 1 := by rw [cW, e2] at T; linarith
    exact mul_left_cancel₀ q1 this
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by exact_mod_cast r1 : (Finset.univ.filter NP).card = 1)
  have m : ∀ i, NP i ↔ i = a := fun i => by
    have := Finset.ext_iff.1 ha i
    simpa using this
  exact ⟨a, (m a).2 rfl, fun i h => (m i).1 h⟩
end ProPGrothendieck.PlaceModelReduction.L.K
