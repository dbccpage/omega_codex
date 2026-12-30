import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.FourierOperatorStatements

open Finset
noncomputable section
namespace HeightLimitLattices
open AbcFoundations Hadamard

theorem folner_count {n : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (i : Fin n) (c : Z) :
    (∑ v : Fin n → Z, if v i = c then (1 : ℝ) else 0) * Fintype.card Z = Fintype.card (Fin n → Z) := by
  rw [← (Equiv.funSplitAt i Z).symm.sum_comp, Fintype.card_congr (Equiv.funSplitAt i Z), Fintype.sum_prod_type]
  have : ∀ z w, (Equiv.funSplitAt i Z).symm (z, w) i = z := fun z w => by simp [Equiv.funSplitAt]
  simp only [this, Fintype.card_prod]
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem folner_subadditive_bound {n : ℕ} (D : (Fin n → ℤ) → ℝ) (h0 : D 0 = 0) (hn : ∀ a, D (-a) = D a)
    (ha : ∀ a b, D (a + b) ≤ D a + D b) {c : ℝ} (hc : ∀ i, D (Pi.single i 1) ≤ c) (hc0 : 0 ≤ c) (R : ℕ)
    (a : Fin n → ℤ) (h : ∀ i, |a i| ≤ (R : ℤ)) : D a ≤ n * (R * c) := by
  have h1 : ∀ i (m : ℕ), D (Pi.single i (m : ℤ)) ≤ m * c := fun i m => by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [Nat.cast_succ, Pi.single_add, Nat.cast_succ]
      linarith [ha (Pi.single i (m : ℤ)) (Pi.single i 1), hc i]
  have h2 : ∀ i, D (Pi.single i (a i)) ≤ R * c := fun i => by
    have hm : (((a i).natAbs : ℕ) : ℝ) ≤ R := by
      have := h i
      rw [← Int.natCast_natAbs] at this
      exact_mod_cast this
    refine le_trans ?_ ((h1 i (a i).natAbs).trans (mul_le_mul_of_nonneg_right hm hc0))
    rcases Int.natAbs_eq (a i) with e | e
    · rw [← e]
    · rw [← hn (Pi.single i ((a i).natAbs : ℤ)), ← Pi.single_neg, ← e]
  calc D a = D (∑ i, Pi.single i (a i)) := by rw [Finset.univ_sum_single]
    _ ≤ ∑ i, D (Pi.single i (a i)) := Finset.le_sum_of_subadditive D h0.le ha _ _
    _ ≤ ∑ _i : Fin n, R * c := Finset.sum_le_sum fun i _ => h2 i
    _ = _ := by simp

theorem folnerAlmostFixedPoint_holds : FolnerAlmostFixedPoint := by
  intro X _ _ n s iso add p δ ϱ R hϱ _ hp
  haveI : Nonempty X := ⟨p⟩
  obtain ⟨m, rfl⟩ : ∃ m, ϱ = m + 1 := ⟨ϱ - 1, by omega⟩
  have hδ : 0 ≤ δ := dist_nonneg.trans (hp 0 fun i => by simp; omega)
  have s0 : ∀ x, s 0 x = x := fun x => (iso 0).injective (by rw [← add, add_zero])
  let V := Fin n → Fin (m + 1)
  let up : V → Fin n → ℤ := fun v j => (v j : ℕ)
  have cpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  let w : V → ℝ := fun _ => 1 / Fintype.card V
  have w0 : ∀ v ∈ (univ : Finset V), 0 ≤ w v := fun _ _ => by positivity
  have w1 : ∑ v, w v = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have b1 : ∀ v, dist p (s (up v) p) ≤ δ := fun v => hp _ fun j => by
    have := (v j).2
    simp only [up, Nat.abs_cast]; omega
  have b2 : ∀ i v, dist p (s (Pi.single i 1 + up v) p) ≤ δ := fun i v => hp _ fun j => by
    have := (v j).2
    simp only [up, Pi.add_apply, Pi.single_apply, abs_le]
    split_ifs <;> omega
  let κ := bary univ w fun v => s (up v) p
  refine ⟨κ, ?_, fun a ha => ?_⟩
  · have h := bary_spec univ w (fun v => s (up v) p) w0 w1 p
    have h' : ∑ v, w v * dist p (s (up v) p) ^ 2 ≤ ∑ v, w v * δ ^ 2 := Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (b1 v) 2) (w0 v hv)
    rw [← Finset.sum_mul, w1, one_mul] at h'
    have h'' : 0 ≤ ∑ v, w v * dist κ (s (up v) p) ^ 2 :=
      Finset.sum_nonneg fun v hv => mul_nonneg (w0 v hv) (sq_nonneg _)
    rw [dist_comm]
    exact (abs_le_of_sq_le_sq' (by linarith) hδ).2
  have gen : ∀ i, dist κ (s (Pi.single i 1) κ) ≤ 2 * δ / ((m + 1 : ℕ) : ℝ) := fun i => by
    have e1 := bary_equiv univ w (fun v => s (up v) p) w0 w1 univ (Equiv.addLeft (Pi.single i 1 : V)) (by simp)
    have e2 := map_bary univ w (fun v => s (up v) p) w0 w1 (iso (Pi.single i 1))
    have h := dist_bary_bary univ w (fun v => s (up (Pi.single i 1 + v)) p) w0 w1
      (fun v => s (Pi.single i 1) (s (up v) p))
    have e1' : bary univ w (fun v => s (up (Pi.single i 1 + v)) p) = κ := e1
    rw [e1', ← e2] at h
    refine h.trans ?_
    have t : ∀ v : V, dist (s (up (Pi.single i 1 + v)) p) (s (Pi.single i 1) (s (up v) p)) ≤
        2 * δ * if v i = Fin.last m then 1 else 0 := fun v => by
      rw [← add]
      split_ifs with hv
      · linarith [dist_triangle_left (s (up (Pi.single i 1 + v)) p) (s (Pi.single i 1 + up v) p) p,
          b1 (Pi.single i 1 + v), b2 i v]
      · have : up (Pi.single i 1 + v) = Pi.single i 1 + up v := by
          funext j
          by_cases hj : j = i
          · subst hj
            have := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hv)
            change (((Pi.single j 1 : V) j + v j : Fin (m + 1)) : ℕ) = (Pi.single j 1 : Fin n → ℤ) j + (v j : ℕ)
            rw [Pi.single_eq_same, Pi.single_eq_same, add_comm 1 (v j), this]
            push_cast; ring
          · change (((Pi.single i 1 : V) j + v j : Fin (m + 1)) : ℕ) = (Pi.single i 1 : Fin n → ℤ) j + (v j : ℕ)
            rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, zero_add, zero_add]
        rw [this, dist_self, mul_zero]
    refine (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (t v) (w0 v hv)).trans (le_of_eq ?_)
    have c := folner_count i (Fin.last m)
    rw [Fintype.card_fin] at c
    simp only [w, ← Finset.mul_sum]
    rw [eq_div_iff (by positivity), mul_assoc, mul_assoc (2 * δ)]
    erw [c]
    change 1 / (Fintype.card V : ℝ) * (2 * δ * (Fintype.card V : ℝ)) = _
    field_simp
  have := folner_subadditive_bound (fun a => dist κ (s a κ)) (by simp [s0])
    (fun a => by rw [← (iso a).dist_eq, ← add, add_neg_cancel, s0, dist_comm])
    (fun a b => by rw [add, ← (iso a).dist_eq κ (s b κ)]; exact dist_triangle _ _ _) gen (by positivity) R a ha
  exact this.trans (le_of_eq (by ring))

end HeightLimitLattices
