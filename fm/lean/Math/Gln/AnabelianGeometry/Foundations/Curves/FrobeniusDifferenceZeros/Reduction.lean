import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.NonNormalStatements

noncomputable section

namespace PadicSections
namespace G
namespace OpenSubgroupUniqueness

def FrobeniusDifferenceZeroBound : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K' : Type) [Field ka] [Finite ka] [CharP ka p] [Field K'] [Algebra ka K'],
    B.IsFunField ka K' → ∀ u v : K', ∃ C : ℕ, ∀ e : ℕ, u - v ^ (p ^ e) ≠ 0 →
      {s : ValuationSubring K' | s ≠ ⊤ ∧ s.valuation (u - v ^ (p ^ e)) < 1}.encard ≤
        ((C * (p ^ e + 1) : ℕ) : ℕ∞)

def BoundedDegreePlaceCount : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K' : Type) [Field ka] [Finite ka] [CharP ka p] [Field K'] [Algebra ka K'],
    B.IsFunField ka K' → ∀ C : ℕ, ∃ n : ℕ, 1 ≤ n ∧
      ((C * (n + 1) * (p ^ (n / 2) + 1) : ℕ) : ℕ∞) <
        {s : ValuationSubring K' | s ≠ ⊤ ∧ ∃ D : ℕ, 1 ≤ D ∧ D ≤ n ∧
          Nat.card (IsLocalRing.ResidueField s) = p ^ D}.encard

theorem pow_char_pow_eq_pow_char_pow_mod {F : Type} [Field F] {p D : ℕ} (hp : 0 < p) (hD : Nat.card F = p ^ D)
    (z : F) (a : ℕ) : z ^ (p ^ a) = z ^ (p ^ (a % D)) := by
  have hfin : Finite F := Nat.finite_of_card_ne_zero (by rw [hD]; positivity)
  let _ := Fintype.ofFinite F
  have h1 : z ^ (p ^ D) = z := by
    rw [← hD, Nat.card_eq_fintype_card]; exact FiniteField.pow_card z
  have h2 : ∀ m, z ^ (p ^ (D * m)) = z := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h1]
  conv_lhs => rw [← Nat.div_add_mod a D, pow_add, pow_mul, h2]

theorem exists_frobenius_exponent_le_half {F : Type} [Field F] {p D N : ℕ} (hp : 0 < p) (hD : Nat.card F = p ^ D)
    (hD1 : 1 ≤ D) (x x' : Fin N → F) (a : ℕ)
    (h : (∀ i, x' i = x i ^ p ^ a) ∨ (∀ i, x i = x' i ^ p ^ a)) :
    ∃ b, b ≤ D / 2 ∧ ((∀ i, x' i = x i ^ p ^ b) ∨ (∀ i, x i = x' i ^ p ^ b)) := by
  have key : ∀ u u' : Fin N → F, (∀ i, u' i = u i ^ p ^ a) →
      ∃ b, b ≤ D / 2 ∧ ((∀ i, u' i = u i ^ p ^ b) ∨ (∀ i, u i = u' i ^ p ^ b)) := by
    intro u u' hu
    have hr : a % D < D := Nat.mod_lt _ (by omega)
    by_cases hrD : a % D ≤ D / 2
    · exact ⟨a % D, hrD, Or.inl fun i => by rw [hu i, pow_char_pow_eq_pow_char_pow_mod hp hD (u i) a]⟩
    · refine ⟨D - a % D, by omega, Or.inr fun i => ?_⟩
      rw [hu i, pow_char_pow_eq_pow_char_pow_mod hp hD (u i) a, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hr.le,
        pow_char_pow_eq_pow_char_pow_mod hp hD (u i) D, Nat.mod_self, pow_zero, pow_one]
  rcases h with h | h
  · exact key x x' h
  · obtain ⟨b, hb, hb'⟩ := key x' x h
    exact ⟨b, hb, hb'.symm⟩

theorem encard_biUnion_le_card_mul {α : Type} (f : ℕ → Set α) (k : ℕ) :
    ∀ s : Finset ℕ, (∀ b ∈ s, (f b).encard ≤ (k : ℕ∞)) →
      (⋃ b ∈ s, f b).encard ≤ ((s.card * k : ℕ) : ℕ∞) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro h
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    calc (f a ∪ ⋃ b ∈ s, f b).encard ≤ (f a).encard + (⋃ b ∈ s, f b).encard := Set.encard_union_le _ _
      _ ≤ (k : ℕ∞) + ((s.card * k : ℕ) : ℕ∞) :=
          add_le_add (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
      _ = (((s.card + 1) * k : ℕ) : ℕ∞) := by push_cast; ring

end OpenSubgroupUniqueness
end G
end PadicSections

namespace PadicSections
namespace G
namespace OpenSubgroupUniqueness

theorem u3_of (hZ : FrobeniusDifferenceZeroBound) (hC : BoundedDegreePlaceCount) : FiniteConstantFieldStatement := by
  intro p hp ka K' _ _ _ _ _ hK N y y' T hT hyp
  by_contra hno
  have hno' : ∀ e : ℕ, (∃ i, y' i ≠ y i ^ p ^ e) ∧ (∃ i, y i ≠ y' i ^ p ^ e) := fun e =>
    ⟨by_contra fun h => hno ⟨e, Or.inl fun i => not_not.mp fun hi => h ⟨i, hi⟩⟩,
     by_contra fun h => hno ⟨e, Or.inr fun i => not_not.mp fun hi => h ⟨i, hi⟩⟩⟩
  choose i1 hi1 using fun e => (hno' e).1
  choose i2 hi2 using fun e => (hno' e).2
  choose C1 hC1 using fun i => hZ p hp ka K' hK (y' i) (y i)
  choose C2 hC2 using fun i => hZ p hp ka K' hK (y i) (y' i)
  set C0 := ∑ i, (C1 i + C2 i) with hC0
  obtain ⟨n, hn1, hlt⟩ := hC p hp ka K' hK (2 * C0 + T.ncard)
  set P := p ^ (n / 2) with hP
  let Z : ℕ → Set (ValuationSubring K') := fun b =>
    {s | s ≠ ⊤ ∧ s.valuation (y' (i1 b) - y (i1 b) ^ p ^ b) < 1} ∪
    {s | s ≠ ⊤ ∧ s.valuation (y (i2 b) - y' (i2 b) ^ p ^ b) < 1}
  have hZb : ∀ b ∈ Finset.range (n / 2 + 1), (Z b).encard ≤ ((2 * C0 * (P + 1) : ℕ) : ℕ∞) := by
    intro b hb
    have hb' : b ≤ n / 2 := by rw [Finset.mem_range] at hb; omega
    have e1 := hC1 (i1 b) b (sub_ne_zero.mpr (hi1 b))
    have e2 := hC2 (i2 b) b (sub_ne_zero.mpr (hi2 b))
    have c1 : C1 (i1 b) ≤ C0 := le_trans (Nat.le_add_right _ _)
      (Finset.single_le_sum (f := fun i => C1 i + C2 i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    have c2 : C2 (i2 b) ≤ C0 := le_trans (Nat.le_add_left _ _)
      (Finset.single_le_sum (f := fun i => C1 i + C2 i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    have pw : p ^ b ≤ P := Nat.pow_le_pow_right hp.pos hb'
    have m1 : C1 (i1 b) * (p ^ b + 1) ≤ C0 * (P + 1) := Nat.mul_le_mul c1 (by omega)
    have m2 : C2 (i2 b) * (p ^ b + 1) ≤ C0 * (P + 1) := Nat.mul_le_mul c2 (by omega)
    calc (Z b).encard ≤ _ + _ := Set.encard_union_le _ _
      _ ≤ ((C1 (i1 b) * (p ^ b + 1) : ℕ) : ℕ∞) + ((C2 (i2 b) * (p ^ b + 1) : ℕ) : ℕ∞) := add_le_add e1 e2
      _ ≤ ((2 * C0 * (P + 1) : ℕ) : ℕ∞) := by
        rw [← Nat.cast_add]; exact_mod_cast (by nlinarith)
  have hB := encard_biUnion_le_card_mul Z (2 * C0 * (P + 1)) (Finset.range (n / 2 + 1)) hZb
  rw [Finset.card_range] at hB
  have hsub : ¬ {s : ValuationSubring K' | s ≠ ⊤ ∧ ∃ D : ℕ, 1 ≤ D ∧ D ≤ n ∧
      Nat.card (IsLocalRing.ResidueField s) = p ^ D} ⊆ (⋃ b ∈ Finset.range (n / 2 + 1), Z b) ∪ T := by
    intro hs
    have h1 := (Set.encard_le_encard hs).trans (Set.encard_union_le _ _)
    rw [← hT.cast_ncard_eq] at h1
    have h2 : (((n / 2 + 1) * (2 * C0 * (P + 1)) + T.ncard : ℕ) : ℕ∞) ≤
        (((2 * C0 + T.ncard) * (n + 1) * (P + 1) : ℕ) : ℕ∞) := by
      have a1 : (n / 2 + 1) * (2 * C0 * (P + 1)) ≤ (n + 1) * (2 * C0 * (P + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have a2 : T.ncard ≤ T.ncard * ((n + 1) * (P + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
      have a3 : (2 * C0 + T.ncard) * (n + 1) * (P + 1) =
          (n + 1) * (2 * C0 * (P + 1)) + T.ncard * ((n + 1) * (P + 1)) := by ring
      exact_mod_cast (by omega)
    have h4 : (((n / 2 + 1) * (2 * C0 * (P + 1)) : ℕ) : ℕ∞) + ((T.ncard : ℕ) : ℕ∞) =
        (((n / 2 + 1) * (2 * C0 * (P + 1)) + T.ncard : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
    exact absurd hlt (not_lt.mpr ((h1.trans (add_le_add hB le_rfl)).trans (h4.le.trans h2)))
  obtain ⟨s, ⟨hs, D, hD1, hDn, hDc⟩, hsn⟩ := Set.not_subset.mp hsub
  have hsT : s ∉ T := fun h => hsn (Or.inr h)
  obtain ⟨hy, hy', a, hrel⟩ := hyp s hs hsT
  obtain ⟨b, hbD, hb⟩ := exists_frobenius_exponent_le_half hp.pos hDc hD1
    (fun i => IsLocalRing.residue s ⟨y i, hy i⟩) (fun i => IsLocalRing.residue s ⟨y' i, hy' i⟩) a hrel
  have hbn : b ∈ Finset.range (n / 2 + 1) := by
    rw [Finset.mem_range]; have := Nat.div_le_div_right (c := 2) hDn; omega
  apply hsn
  refine Or.inl (Set.mem_biUnion hbn ?_)
  rcases hb with hb | hb
  · left
    refine ⟨hs, ?_⟩
    have hm : (⟨y' (i1 b), hy' _⟩ - ⟨y (i1 b), hy _⟩ ^ p ^ b : s) ∈ IsLocalRing.maximalIdeal s := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow]
      exact sub_eq_zero.mpr (hb (i1 b))
    have := (ValuationSubring.valuation_lt_one_iff s _).mp hm
    simpa using this
  · right
    refine ⟨hs, ?_⟩
    have hm : (⟨y (i2 b), hy _⟩ - ⟨y' (i2 b), hy' _⟩ ^ p ^ b : s) ∈ IsLocalRing.maximalIdeal s := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow]
      exact sub_eq_zero.mpr (hb (i2 b))
    have := (ValuationSubring.valuation_lt_one_iff s _).mp hm
    simpa using this

end OpenSubgroupUniqueness
end G
end PadicSections
