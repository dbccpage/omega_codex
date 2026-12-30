import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.ProductSlices

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ProductZeroCount

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem cx_ne_zero_baseChange (T : ThetaVarietyData K Ω) (y : T.M) : T.cx y ≠ 0 := by
  unfold ThetaVarietyData.cx; split_ifs <;> simp

theorem chix_ne_zero₃ (T : ThetaVarietyData K Ω) (y X : T.M) : T.χx y X ≠ 0 := by
  unfold ThetaVarietyData.χx ThetaVarietyData.χv; split_ifs <;> simp

theorem zero_iff (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (n : ℕ) (hn : 2 ≤ n) (A : T.M) (hA : T.IsFixedOverSubfield L A)
    (f : T.M → Ω) (hf : f ∈ T.Sec L n A) (X y : T.M) (hy : y ∈ T.Λ) :
    f (X + y) = 0 ↔ f X = 0 := by
  obtain ⟨c1, -⟩ := hS0c p K k Ω hp hU h T hT L hL
  obtain ⟨-, -, -, c4⟩ := c1 n A 0 f hn hA (fun σ _ => smul_zero σ) hf
  rw [c4 X y hy]
  constructor
  · intro e
    rcases mul_eq_zero.1 e with e | e
    · rcases mul_eq_zero.1 e with e | e
      · exact absurd (pow_eq_zero_iff (by omega) |>.1 e) (cx_ne_zero_baseChange T y)
      · exact absurd e (chix_ne_zero₃ T y _)
    · exact e
  · intro e; rw [e, mul_zero]

theorem count {α β : Type} [Fintype α] [Fintype β] (Z : Set (α × β)) (Hb : Set β)
    (q c1 c2 Ma Mb : ℕ) (hMa : Fintype.card α ≤ Ma) (hMb : Fintype.card β ≤ Mb)
    (h1 : ∀ b, b ∉ Hb → Set.ncard {a | (a, b) ∈ Z} * q ≤ c1 * Ma)
    (h2 : Set.ncard Hb * q ≤ c2 * Mb) :
    Set.ncard Z * q ≤ (c1 + c2) * (Ma * Mb) := by
  have hZ : Set.ncard Z = ∑ b, Set.ncard {a | (a, b) ∈ Z} := by
    rw [Set.ncard_eq_toFinset_card' Z]
    have e1 : Z.toFinset = Finset.univ.filter (· ∈ Z) := by ext x; simp
    rw [e1, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Set.ncard_eq_toFinset_card' {a | (a, b) ∈ Z}]
    have e2 : ({a | (a, b) ∈ Z} : Set α).toFinset = Finset.univ.filter (fun a => (a, b) ∈ Z) := by
      ext a; simp
    rw [e2, Finset.card_filter]
  have hH : Set.ncard Hb = ∑ b, (if b ∈ Hb then 1 else 0) := by
    rw [Set.ncard_eq_toFinset_card' Hb]
    have e1 : Hb.toFinset = Finset.univ.filter (· ∈ Hb) := by ext x; simp
    rw [e1, Finset.card_filter]
  have key : ∀ b, Set.ncard {a | (a, b) ∈ Z} * q ≤ c1 * Ma + (if b ∈ Hb then 1 else 0) * (Ma * q) := by
    intro b
    by_cases hb : b ∈ Hb
    · have : Set.ncard {a | (a, b) ∈ Z} ≤ Ma := by
        refine le_trans ?_ hMa
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ α]
        exact Set.ncard_le_ncard (Set.subset_univ _)
      simp only [hb, if_true, one_mul]
      nlinarith [Nat.zero_le (c1 * Ma)]
    · simp only [hb, if_false, zero_mul, add_zero]; exact h1 b hb
  rw [hZ, Finset.sum_mul]
  calc ∑ b, Set.ncard {a | (a, b) ∈ Z} * q
      ≤ ∑ b : β, (c1 * Ma + (if b ∈ Hb then 1 else 0) * (Ma * q)) := Finset.sum_le_sum fun b _ => key b
    _ = Fintype.card β * (c1 * Ma) + Set.ncard Hb * (Ma * q) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, hH, Finset.sum_mul]
    _ ≤ Mb * (c1 * Ma) + c2 * Mb * Ma := by
        have : Set.ncard Hb * (Ma * q) = (Set.ncard Hb * q) * Ma := by ring
        rw [this]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hMb) (Nat.mul_le_mul_right _ h2)
    _ = (c1 + c2) * (Ma * Mb) := by ring

end ProductZeroCount

end PadicSections.G.Mv
