import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.ClassNumber

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {X : Type} {τ : Equiv.Perm X} {P0 : X} {Pr : AddSubgroup (X →₀ ℤ)}

theorem divisor_class_mk_eq_iff_sub_mem (A B : X →₀ ℤ) : QuotientAddGroup.mk' Pr A = QuotientAddGroup.mk' Pr B ↔ B - A ∈ Pr := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, neg_add_eq_sub]

theorem effective_invariant_fiber_eq_class (hP : τ P0 = P0) (hPr : ∀ E ∈ Pr, dg E = 0) (n : ℕ) (K : X →₀ ℤ) (c : InvariantDegreeZeroClasses τ Pr) :
    ∃ E1 : X →₀ ℤ, Inv τ E1 ∧ dg E1 = n ∧ {E : X →₀ ℤ | E ∈ Eff τ n ∧ (c : (X →₀ ℤ) ⧸ Pr) =
      QuotientAddGroup.mk' Pr (E - (n : ℤ) • Finsupp.single P0 1)} =
      {E' : X →₀ ℤ | 0 ≤ E' ∧ Inv τ E' ∧ E' - E1 ∈ Pr} ∧ (E1 - K ∈ Pr ↔
      QuotientAddGroup.mk' Pr (K - (n : ℤ) • Finsupp.single P0 1) = (c : (X →₀ ℤ) ⧸ Pr)) := by
  obtain ⟨c, E0, hE0, rfl⟩ := c
  have hd : dg (E0 + (n : ℤ) • Finsupp.single P0 1) = n := by
    rw [orbitSums_degree_add, orbitSums_degree_zsmul, orbitSums_degree_single, hE0.2]; ring
  refine ⟨E0 + (n : ℤ) • Finsupp.single P0 1, invariant_divisor_add hE0.1 (invariant_smul_single_of_fixed hP n), hd, ?_, ?_⟩
  · ext E
    simp only [Set.mem_setOf_eq]
    rw [divisor_class_mk_eq_iff_sub_mem, show E - (n : ℤ) • Finsupp.single P0 1 - E0 = E - (E0 + (n : ℤ) • Finsupp.single P0 1) by abel]
    constructor
    · rintro ⟨⟨a, b, _⟩, d⟩; exact ⟨a, b, d⟩
    · rintro ⟨a, b, d⟩
      refine ⟨⟨a, b, ?_⟩, d⟩
      have := hPr _ d
      rw [orbitSums_degree_sub, hd] at this; omega
  · rw [divisor_class_mk_eq_iff_sub_mem, show E0 - (K - (n : ℤ) • Finsupp.single P0 1) = E0 + (n : ℤ) • Finsupp.single P0 1 - K by abel]

theorem ncard_effective_mul_eq_card_classes_mul_add [Finite (InvariantDegreeZeroClasses τ Pr)] (hP : τ P0 = P0) (hPr : ∀ E ∈ Pr, dg E = 0) (n : ℕ) (hF : (Eff τ n).Finite)
    (K : X →₀ ℤ) (hK : Inv τ K) (hd : dg K = n) (w u v : ℤ)
    (h : ∀ E : X →₀ ℤ, Inv τ E → dg E = n →
      (E - K ∈ Pr → (Set.ncard {E' : X →₀ ℤ | 0 ≤ E' ∧ Inv τ E' ∧ E' - E ∈ Pr} : ℤ) * w = u) ∧
      (E - K ∉ Pr → (Set.ncard {E' : X →₀ ℤ | 0 ≤ E' ∧ Inv τ E' ∧ E' - E ∈ Pr} : ℤ) * w = v)) :
    ((Eff τ n).ncard : ℤ) * w = Nat.card (InvariantDegreeZeroClasses τ Pr) * v + (u - v) := by
  classical
  have := Fintype.ofFinite (InvariantDegreeZeroClasses τ Pr)
  have h0 : QuotientAddGroup.mk' Pr (K - (n : ℤ) • Finsupp.single P0 1) ∈ InvariantDegreeZeroClasses τ Pr :=
    ⟨_, ⟨invariant_divisor_sub hK (invariant_smul_single_of_fixed hP n), by rw [orbitSums_degree_sub, orbitSums_degree_zsmul, orbitSums_degree_single, hd]; ring⟩, rfl⟩
  have hc : ∀ c : InvariantDegreeZeroClasses τ Pr, (Finset.card {E ∈ hF.toFinset | (c : (X →₀ ℤ) ⧸ Pr) =
      QuotientAddGroup.mk' Pr (E - (n : ℤ) • Finsupp.single P0 1)} : ℤ) * w =
      v + if (⟨_, h0⟩ : InvariantDegreeZeroClasses τ Pr) = c then u - v else 0 := by
    intro c
    obtain ⟨E1, h1, h2, h3, h4⟩ := effective_invariant_fiber_eq_class hP hPr n K c
    have h5 : Finset.card {E ∈ hF.toFinset | (c : (X →₀ ℤ) ⧸ Pr) =
        QuotientAddGroup.mk' Pr (E - (n : ℤ) • Finsupp.single P0 1)} =
        Set.ncard {E' : X →₀ ℤ | 0 ≤ E' ∧ Inv τ E' ∧ E' - E1 ∈ Pr} := by
      rw [← h3, ← Set.ncard_coe_finset]
      congr 1
      ext E
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset]
    rw [h5]
    split_ifs with e
    · rw [(h E1 h1 h2).1 (h4.2 (congrArg Subtype.val e))]; ring
    · rw [(h E1 h1 h2).2 fun m => e (Subtype.ext (h4.1 m))]; ring
  rw [Set.ncard_eq_toFinset_card _ hF, Finset.card_eq_sum_ones, sum_effective_eq_sum_classes (Pr := Pr) hP hF]
  simp only [← Finset.card_eq_sum_ones]
  rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_congr rfl fun c _ => hc c, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
    Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

end
end AbsoluteGrothendieck.PicTorsionPairing
