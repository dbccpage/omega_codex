import Gln.Functoriality.Statements.Statements.Cuspidality.BasedRings
open scoped Classical
namespace TransferCuspidality.ClebschGordanTower
open Based
variable {R : Type} [CommRing R] {B : Based R} {π ω : R} {S : ℕ → R}

theorem recS (h : B.Tow π ω S) (k : ℕ) : π * S (k + 1) = S (k + 2) + ω * S k := h.2.2.2.2.2.2.2.1 k
theorem sZero (h : B.Tow π ω S) : S 0 = 1 := h.2.2.2.2.2.1
theorem sOne (h : B.Tow π ω S) : S 1 = π := h.2.2.2.2.2.2.1
theorem sPos (h : B.Tow π ω S) (k : ℕ) : S k ∈ B.Pos := h.2.2.2.2.2.2.2.2 k
theorem charω (h : B.Tow π ω S) : B.Char ω := ⟨h.2.1, h.2.2.2.1⟩
theorem sTwo (h : B.Tow π ω S) : S 2 = π * π - ω := by
  have := recS h 0
  simp only [zero_add, sOne h, sZero h, mul_one] at this
  rw [this]; ring

theorem rank (h : B.Tow π ω S) (k : ℕ) : B.rk (S k) = (k : ℤ) + 1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [sZero h]
  | one => rw [sOne h, h.2.2.1]; norm_num
  | more k ih1 ih2 =>
    have := congrArg B.rk (recS h k)
    simp only [map_mul, map_add, h.2.2.1, h.2.2.2.1, ih1, ih2] at this
    push_cast at this ⊢
    linarith

theorem du (L : B.Lem) (h : B.Tow π ω S) (k : ℕ) : B.θ (S k) * ω ^ k = S k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [sZero h]
  | one => rw [sOne h, pow_one]; exact h.2.2.2.2.1
  | more k ih1 ih2 =>
    have hw := (L.chr ω (charω h)).1
    have hp : B.θ π * ω = π := h.2.2.2.2.1
    have e : S (k + 2) = π * S (k + 1) - ω * S k := by rw [recS h]; ring
    calc B.θ (S (k + 2)) * ω ^ (k + 2)
        = (B.θ π * ω) * (B.θ (S (k + 1)) * ω ^ (k + 1)) - (ω * B.θ ω) * ω * (B.θ (S k) * ω ^ k) := by
          rw [e, map_sub, map_mul, map_mul]; ring
      _ = S (k + 2) := by rw [hp, ih1, ih2, hw, e]; ring

theorem tower_succ_mul_succ (h : B.Tow π ω S) (b : ℕ) :
    ∀ a, S (a + 1) * S (b + 1) = S (a + b + 2) + ω * (S a * S b) := by
  induction b using Nat.twoStepInduction with
  | zero =>
    intro a
    have r := recS h a
    simp only [zero_add, add_zero, sOne h, sZero h]
    linear_combination r
  | one =>
    intro a
    have r2 := recS h a
    have r3 : π * S (a + 2) = S (a + 3) + ω * S (a + 1) := recS h (a + 1)
    show S (a + 1) * S 2 = S (a + 3) + ω * (S a * S 1)
    rw [sTwo h, sOne h]
    linear_combination π * r2 + r3
  | more b ih0 ih1 =>
    intro a
    have h0 : S (a + 1) * S (b + 1) = S (a + b + 2) + ω * (S a * S b) := ih0 a
    have h1 : S (a + 1) * S (b + 2) = S (a + b + 3) + ω * (S a * S (b + 1)) := ih1 a
    have rb : π * S (b + 2) = S (b + 3) + ω * S (b + 1) := recS h (b + 1)
    have rb' : π * S (b + 1) = S (b + 2) + ω * S b := recS h b
    have rr : π * S (a + b + 3) = S (a + b + 4) + ω * S (a + b + 2) := recS h (a + b + 2)
    show S (a + 1) * S (b + 3) = S (a + b + 4) + ω * (S a * S (b + 2))
    linear_combination π * h1 - ω * h0 + rr + ω * S a * rb' - S (a + 1) * rb

theorem cg (h : B.Tow π ω S) (a b : ℕ) (hab : b ≤ a) :
    S a * S b = ∑ j ∈ Finset.range (b + 1), ω ^ j * S (a + b - 2 * j) := by
  induction b generalizing a with
  | zero => simp [sZero h]
  | succ b ih =>
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [tower_succ_mul_succ h b a, ih a (by omega), Finset.mul_sum, Finset.sum_range_succ' _ (b + 1)]
    have e : a + 1 + (b + 1) - 2 * 0 = a + b + 2 := by omega
    simp only [pow_zero, one_mul, e]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 : a + 1 + (b + 1) - 2 * (j + 1) = a + b - 2 * j := by omega
    rw [e2]; ring

theorem le (L : B.Lem) (h : B.Tow π ω S) (a b : ℕ) : S a * S b - S (a + b) ∈ B.Pos := by
  cases b with
  | zero => simp [sZero h]
  | succ b =>
    cases a with
    | zero => simp [sZero h]
    | succ a =>
      have e : a + 1 + (b + 1) = a + b + 2 := by omega
      rw [tower_succ_mul_succ h b a, e, add_sub_cancel_left]
      exact L.posMul _ (L.ofC _ h.2.1) _ (L.posMul _ (sPos h a) _ (sPos h b))

theorem gram (L : B.Lem) (h : B.Tow π ω S) (k i : ℕ) :
    B.ip (S (k + 2 * i)) (ω ^ i * S k) = ∑ j ∈ Finset.Icc i (k + i), B.ip (S (2 * j)) (ω ^ j) := by
  have hc := L.chr ω (charω h)
  have e1 : B.ip (S (k + 2 * i)) (ω ^ i * S k) = B.ip (ω ^ (i + k)) (S (k + 2 * i) * S k) := by
    have e : ω ^ (i + k) * B.θ (S k) = ω ^ i * S k := by
      rw [pow_add, mul_assoc, mul_comm (ω ^ k), du L h k]
    rw [L.symm (ω ^ (i + k)), B.adj, e]
  rw [e1, cg h (k + 2 * i) k (by omega), map_sum]
  refine Finset.sum_nbij' (fun l => k + i - l) (fun j => k + i - j) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢
    omega
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
    omega
  · intro l hl
    simp only [Finset.mem_range] at hl
    show k + i - (k + i - l) = l
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    show k + i - (k + i - j) = j
    omega
  · intro l hl
    simp only [Finset.mem_range] at hl
    have e2 : ω ^ (i + k) = ω ^ l * ω ^ (k + i - l) := by
      rw [← pow_add]; congr 1; omega
    have e3 : k + 2 * i + k - 2 * l = 2 * (k + i - l) := by omega
    rw [e2, e3, (L.chr _ (hc.2.2.2.2.1 l)).2.2.2.2.2, L.symm]

theorem crit (L : B.Lem) (h : B.Tow π ω S) (k : ℕ) :
    S k ∈ B.C ↔ ∀ j, 0 < j → j ≤ k → B.ip (S (2 * j)) (ω ^ j) = 0 := by
  have hc := L.chr ω (charω h)
  have g := gram L h k 0
  simp only [mul_zero, add_zero, pow_zero, one_mul] at g
  have hI : Finset.Icc 0 k = Finset.range (k + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [L.norm1 _ (sPos h k), g, hI, Finset.sum_range_succ']
  have h0 : B.ip (S (2 * 0)) (ω ^ 0) = 1 := by
    simp only [mul_zero, pow_zero, sZero h]
    simp [B.orth 1 B.one 1 B.one]
  rw [h0]
  have nn : ∀ j ∈ Finset.range k, 0 ≤ B.ip (S (2 * (j + 1))) (ω ^ (j + 1)) := fun j _ =>
    L.nonneg _ (sPos h _) _ (L.ofC _ (hc.2.2.2.2.1 _).1)
  constructor
  · intro e j hj hk
    have s0 : ∑ j ∈ Finset.range k, B.ip (S (2 * (j + 1))) (ω ^ (j + 1)) = 0 := by linarith
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg nn).1 s0 j (Finset.mem_range.2 (by omega))
  · intro e
    rw [Finset.sum_eq_zero fun j hj => e (j + 1) (by omega) (by have := Finset.mem_range.1 hj; omega)]
    simp

theorem share (L : B.Lem) (h : B.Tow π ω S) (a b : ℕ) (hC : B.ContainsCharacter (S (a + b))) :
    ∃ c ∈ B.C, ∃ d ∈ B.C, 0 < B.ip c (S a) ∧ 0 < B.ip d (S b) ∧ B.rk c = B.rk d := by
  obtain ⟨χ, hχ, hp⟩ := hC
  have hx := L.chr χ hχ
  have hn := L.nonneg χ (L.ofC _ hχ.1) _ (le L h a b)
  rw [map_sub] at hn
  have h1 : 0 < B.ip χ (S a * S b) := by linarith
  rw [L.symm, B.adj] at h1
  obtain ⟨c, hc, c1, c2⟩ := L.common _ (sPos h a) _
    (L.posMul _ (L.ofC _ hχ.1) _ (L.posθ _ (sPos h b))) h1
  refine ⟨c, hc, χ * B.θ c, hx.2.2.1 _ (B.dual c hc).1, c1, ?_, ?_⟩
  · have e : B.ip (χ * B.θ c) (S b) = B.ip c (χ * B.θ (S b)) := by
      calc B.ip (χ * B.θ c) (S b) = B.ip (χ * B.θ c) (χ * (B.θ χ * S b)) := by
            rw [← mul_assoc, hx.1, one_mul]
        _ = B.ip (B.θ c) (B.θ χ * S b) := hx.2.2.2.2.2 _ _
        _ = B.ip (B.θ (B.θ c)) (B.θ (B.θ χ * S b)) := (L.ipθ _ _).symm
        _ = B.ip c (χ * B.θ (S b)) := by rw [L.θθ, map_mul, L.θθ]
    rw [e]; exact c2
  · rw [map_mul, hχ.2, L.rkθ, one_mul]

end TransferCuspidality.ClebschGordanTower

namespace TransferCuspidality

theorem towerClebschGordanLaws_holds : TransferCuspidality.TowerClebschGordanLaws := fun _ _ _ L _ _ _ h =>
  ⟨ClebschGordanTower.rank h, ClebschGordanTower.du L h, ClebschGordanTower.cg h, ClebschGordanTower.le L h, ClebschGordanTower.gram L h, ClebschGordanTower.crit L h, ClebschGordanTower.share L h⟩

end TransferCuspidality
