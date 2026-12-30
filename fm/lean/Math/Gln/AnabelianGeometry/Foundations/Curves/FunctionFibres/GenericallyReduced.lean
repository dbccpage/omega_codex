import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.DoubleZero

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def CriticalValues₂ (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (h : L) : Set k :=
  {a | ∃ (V : HPlace k L) (t : L), IsUnif V t ∧
    V.1.valuation (h - algebraMap k L a) ≤ V.1.valuation t ^ 2}

theorem valuation_nonzero_const_eq_one (V : HPlace k L) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k L c) = 1 := by
  have h1 := valuation_const_le_one V c
  have h2 := valuation_const_le_one V c⁻¹
  have h3 : V.1.valuation (algebraMap k L c) * V.1.valuation (algebraMap k L c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  by_contra hne
  have h4 := mul_lt_one_of_lt_of_le (lt_of_le_of_ne h1 hne) h2
  rw [h3] at h4
  exact lt_irrefl _ h4

theorem eq_of_valuation_sub_const_lt_one {V : HPlace k L} {h : L} {a b : k}
    (ha : V.1.valuation (h - algebraMap k L a) < 1) (hb : V.1.valuation (h - algebraMap k L b) < 1) :
    a = b := by
  by_contra hab
  have e : algebraMap k L (b - a) = (h - algebraMap k L a) - (h - algebraMap k L b) := by
    rw [map_sub]; ring
  have h1 := valuation_nonzero_const_eq_one V (sub_ne_zero.2 (Ne.symm hab))
  rw [e] at h1
  have h2 := lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt ha hb)
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem reducedFibre_fin [IsAlgClosed k] (hF : IsFunField k L) {h : L} (hd : O.dd (k := k) h ≠ 0) :
    (CriticalValues₂ k h).Finite := by
  obtain ⟨K, hK⟩ := PadicSections.V.exists_form_divisor k L hF _ hd
  have hsub : CriticalValues₂ k h ⊆ ⋃ V ∈ (K.support : Set (HPlace k L)),
      {a | V.1.valuation (h - algebraMap k L a) < 1} := by
    rintro a ⟨V, t, ht, hv⟩
    simp only [Set.mem_iUnion]
    refine ⟨V, ?_, ?_⟩
    · rw [Finset.mem_coe, Finsupp.mem_support_iff]
      have := differential_divisor_pos_of_double_zero hF hK ht hv
      omega
    · exact lt_of_le_of_lt hv (pow_lt_one₀ zero_le ht.1 two_ne_zero)
  refine Set.Finite.subset (Set.Finite.biUnion K.support.finite_toSet fun V _ => ?_) hsub
  exact Set.Subsingleton.finite fun a ha b hb => eq_of_valuation_sub_const_lt_one ha hb

theorem valuation_sub_const_eq_of_one_lt {V : HPlace k L} {g : L} {a : k} (b : k)
    (ha : 1 < V.1.valuation (g - algebraMap k L a)) :
    V.1.valuation (g - algebraMap k L a) = V.1.valuation (g - algebraMap k L b) := by
  have hg : 1 < V.1.valuation g := by
    by_contra hc
    push Not at hc
    exact absurd ((V.1.valuation.map_sub _ _).trans (max_le hc (valuation_const_le_one V a))) (not_le.2 ha)
  rw [V.1.valuation.map_sub_eq_of_lt_left (lt_of_le_of_lt (valuation_const_le_one V a) hg),
    V.1.valuation.map_sub_eq_of_lt_left (lt_of_le_of_lt (valuation_const_le_one V b) hg)]

theorem isReducedDivisor_sub_of_fibres (hB : FunctionFieldDivisorFacts k L) {g : L} {a b : k} (hab : a ≠ b) (ha : a ∉ CriticalValues₂ k g)
    (hb : b ∉ CriticalValues₂ k g) {Ea Eb : HDiv k L} (hEa : IsDivOf k L (g - algebraMap k L a) Ea)
    (hEb : IsDivOf k L (g - algebraMap k L b) Eb) : IsReducedDivisor (Ea - Eb) := by
  intro V
  obtain ⟨t, ht⟩ := hB.unif V
  have hva := hEa V t ht
  have hvb := hEb V t ht
  have t0 := valuation_pos_of_isUnif ht
  have t1 := ht.1
  have key : ∀ m n : ℤ, V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m := fun m n =>
    zpow_le_zpow_iff_right_of_lt_one₀ t0 t1
  have two : V.1.valuation t ^ (2 : ℕ) = V.1.valuation t ^ (2 : ℤ) := (zpow_natCast _ 2).symm
  have hx2 : Ea V < 2 := by
    by_contra hc
    push Not at hc
    exact ha ⟨V, t, ht, by rw [hva, two]; exact (key _ _).2 hc⟩
  have hy2 : Eb V < 2 := by
    by_contra hc
    push Not at hc
    exact hb ⟨V, t, ht, by rw [hvb, two]; exact (key _ _).2 hc⟩
  have lt1 : ∀ m : ℤ, 1 ≤ m → V.1.valuation t ^ m < 1 := fun m hm =>
    lt_of_le_of_lt ((key _ _).2 hm) (by rw [zpow_one]; exact t1)
  have gt1 : ∀ m : ℤ, m < 0 → 1 < V.1.valuation t ^ m := fun m hm => by
    have := zpow_right_strictAnti₀ t0 t1 hm
    simpa using this
  have hnot : ¬ (1 ≤ Ea V ∧ 1 ≤ Eb V) := by
    rintro ⟨h1, h2⟩
    exact hab (eq_of_valuation_sub_const_lt_one (V := V) (h := g) (by rw [hva]; exact lt1 _ h1)
      (by rw [hvb]; exact lt1 _ h2))
  have hinj := zpow_right_injective₀ t0 (ne_of_lt t1)
  have hneg : Ea V < 0 ∨ Eb V < 0 → Ea V = Eb V := by
    rintro (h1 | h1)
    · apply hinj
      change V.1.valuation t ^ Ea V = V.1.valuation t ^ Eb V
      rw [← hva, ← hvb]
      exact valuation_sub_const_eq_of_one_lt b (by rw [hva]; exact gt1 _ h1)
    · apply hinj
      change V.1.valuation t ^ Ea V = V.1.valuation t ^ Eb V
      rw [← hva, ← hvb]
      exact (valuation_sub_const_eq_of_one_lt a (by rw [hvb]; exact gt1 _ h1)).symm
  rw [Finsupp.sub_apply]
  by_cases hc : Ea V < 0 ∨ Eb V < 0
  · have := hneg hc
    omega
  · omega

theorem manyReducedFibres_of_differential_ne_zero [IsAlgClosed k] (hF : IsFunField k L) {g : L} (hg : IsNonconstantFunction k g)
    (hd : O.dd (k := k) g ≠ 0) : HasManyReducedFibres k g := by
  classical
  have hB := functionFieldDivisorFacts_of hF
  have hfin := reducedFibre_fin hF hd
  intro S
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (S ∪ hfin.toFinset)
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a (S ∪ hfin.toFinset))
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_insert, not_or] at ha hb
  obtain ⟨Ea, hEa⟩ := hB.ex _ (sub_algebraMap_ne_zero_of_nonconstant hg a)
  obtain ⟨Eb, hEb⟩ := hB.ex _ (sub_algebraMap_ne_zero_of_nonconstant hg b)
  exact ⟨a, b, ha.1, hb.2.1, Ne.symm hb.1, Ea, Eb, hEa, hEb,
    isReducedDivisor_sub_of_fibres hB (Ne.symm hb.1) ha.2 hb.2.2 hEa hEb⟩

end G
end PadicSections
