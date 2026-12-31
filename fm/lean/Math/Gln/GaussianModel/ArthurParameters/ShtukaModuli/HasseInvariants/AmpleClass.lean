import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι}

theorem exists_positive (ε : Matrix ι ι ℚ) (h : ∀ j, ∑ i, |ε i j| ≤ 1 / 3) : ∃ x : ι → ℚ, ∀ j, 0 < x j ∧ x j + ∑ i, x i * ε i j = 1 := by
  have bound (x : ι → ℚ) (j) : ∃ l, |x j| ≤ |x l| ∧ ∀ j, |∑ i, x i * ε i j| ≤ |x l| * (1 / 3) := by
    have := Nonempty.intro j
    obtain ⟨l, top⟩ := Finite.exists_max (|x ·|)
    refine ⟨l, top j, fun j => ?_⟩
    grw [abs_sum_le_sum_abs, ← h j, mul_sum]; gcongr with i; grw [abs_mul, top i]
  obtain ⟨x, e⟩ := LinearMap.surjective_of_injective (K := ℚ) (V := ι → ℚ) (f := 1 + ε.vecMulLinear) ((injective_iff_map_eq_zero _).2 fun x e => funext fun j => by
    obtain ⟨l, p, q⟩ := bound x j
    have : x l + ∑ i, x i * ε i l = 0 := congrFun e l
    specialize q l; show x j = 0; grind) 1
  replace e (j) : x j + ∑ i, x i * ε i j = 1 := congrFun e j
  refine ⟨x, fun j => ⟨?_, e j⟩⟩
  obtain ⟨l, -, q⟩ := bound x j
  have := e j; have := e l; have := q j; have := q l; grind

theorem exists_strata (w : List C.Node) (a : C.Node → ℕ) (pos : ∀ s, 0 < a s) : ∃ Q, ∀ 𝔊 : Ground, Q ≤ 𝔊.q → ∃ h : Fin (w.length + 1) → ℕ, (∀ j, 0 < h j) ∧
    ∀ J : Finset (Fin w.length), ∃ u : Fin w.length → ℕ, (∀ i, u i ≠ 0 ↔ i ∈ J) ∧ ∀ l ∈ J, ∑ j, h j * hodgeWeight 𝔊 w a j l + ∑ i, u i * meet 𝔊 w i l = 0 := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin w.length × Fin w.length => (w[p.1].aff.root.wt ⬝ᵥ w[p.2].aff.root.co).natAbs
  obtain ⟨A, hA⟩ := Finite.exists_le a
  obtain ⟨b, hb⟩ := exists_gt (3 * w.length * ((w.length + 1) * A * B))
  have pb := hb.pos
  refine ⟨b ^ (w.length + 1), fun 𝔊 large => ?_⟩
  have pq := @q_pos 𝔊
  obtain ⟨η, eη, low, high⟩ : ∃ η : Fin w.length → ℕ, (∀ l, ∑ j : Fin (w.length + 1), b ^ j.1 * hodgeWeight 𝔊 w a j l = -η l) ∧ (∀ l, b ^ l.1 * 𝔊.q ≤ η l) ∧
      ∀ l, η l ≤ (w.length + 1) * (A * (b ^ l.1 * 𝔊.q)) := by
    refine ⟨fun l => ∑ j : Fin (w.length + 1), b ^ j.1 * (a w[l] * if l.1 < j then 1 else 𝔊.q), fun l => ?_, fun l => ?_, fun l => ?_⟩
    · simp only [hodgeWeight, mul_neg, sum_neg_distrib]; norm_cast
    · refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l.castSucc))
      grw [← Nat.succ_le_of_lt (pos w[l])]; simp
    · refine (sum_le_sum fun j _ => ?_).trans (Fin.sum_const ..).le
      grw [hA, mul_left_comm]; gcongr 1; split
      · exact (mul_one _).trans_le (((Nat.pow_le_pow_right pb j.2.le).trans large).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      · gcongr; omega
  have pη (l) : 0 < η l := (low l).trans_lt' (by positivity)
  have term (i j) (ne : i ≠ j) : b * (η i * (meet 𝔊 w i j).natAbs) ≤ (w.length + 1) * A * B * (η j * (𝔊.q + 1)) := by
    grw [high i, ← low j, ← Nat.le_add_right 𝔊.q 1]
    by_cases l : i < j <;> simp only [meet, ne, l, ite_false, ite_true, Int.natAbs_mul, Int.natAbs_natCast, one_mul] <;> grw [hB (i, j)]
    · grw [← Nat.pow_le_pow_right pb (show i.1 + 1 ≤ j from l)]; exact le_of_eq (by ring)
    · have : b ^ (i.1 + 1) ≤ b ^ j.1 * 𝔊.q := ((Nat.pow_le_pow_right pb (by omega)).trans large).trans (Nat.le_mul_of_pos_left _ (by positivity))
      grw [← this]; exact le_of_eq (by ring)
  choose x px ex using fun J : Finset (Fin w.length) => exists_positive (fun i j => if i ∈ J ∧ i ≠ j then η i * meet 𝔊 w i j / (η j * (𝔊.q + 1)) else 0) fun j => by
    refine (sum_le_sum (g := fun _ => ((w.length + 1) * A * B / b : ℚ)) fun i _ => ?_).trans ?_
    · have := pη j
      split_ifs with m
      · rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos (a := (η j * _ : ℚ)) (by positivity), div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
        simpa using (Nat.cast_le (α := ℚ)).2 (term i j m.2)
      · rw [abs_zero]; positivity
    · rw [Fin.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]; qify at hb; linarith
  obtain ⟨D, pD, int⟩ : ∃ D : ℕ, 0 < D ∧ ∀ J i, ∃ u : ℕ, u = D * x J i := by
    refine ⟨∏ p : _ × _, (x p.1 p.2).den, by positivity, fun J i => ?_⟩
    obtain ⟨c, e⟩ := dvd_prod_of_mem (fun p : _ × _ => (x p.1 p.2).den) (mem_univ (J, i))
    obtain ⟨u, f⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (px J i).le)
    exact ⟨u * c, by simp [e, mul_right_comm _ (c : ℚ), f]⟩
  choose u eu using int
  refine ⟨fun j => D * (𝔊.q + 1) * b ^ j.1, fun _ => by positivity, fun J => ⟨fun i => if i ∈ J then u J i * η i else 0, fun i => ?_, fun l m => ?_⟩⟩
  · have : 0 < u J i := by have := px J i; qify; rw [eu]; positivity
    simp [this.ne', (pη i).ne']
  · simp only [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_sum, eη, mul_neg, neg_add_eq_zero]
    have := congr(D * ((𝔊.q + 1) * η l) * $(ex J l))
    rw [← Fintype.sum_ite_eq' l (x J), ← sum_add_distrib, mul_sum, mul_one] at this
    qify; rw [← this]
    refine sum_congr rfl fun i _ => ?_
    have := pη l
    obtain rfl | ne := eq_or_ne i l
    · simp [m, meet, eu]; ring
    · by_cases k : i ∈ J <;> simp [k, ne, eu]; field_simp

end ArthurParameters.Carrier
