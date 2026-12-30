import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.OrbitSums

namespace AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {X : Type} {τ : Equiv.Perm X} {P0 : X} {Pr : AddSubgroup (X →₀ ℤ)} {Q g : ℕ}

theorem mk_sub_smul_single_mem_of_effective (hP : τ P0 = P0) {n : ℕ} {E : X →₀ ℤ} (hE : E ∈ Eff τ n) :
    QuotientAddGroup.mk' Pr (E - (n : ℤ) • Finsupp.single P0 1) ∈ InvariantDegreeZeroClasses τ Pr :=
  ⟨_, ⟨invariant_divisor_sub hE.2.1 (invariant_smul_single_of_fixed hP n), by
    rw [orbitSums_degree_sub, orbitSums_degree_zsmul, orbitSums_degree_single, hE.2.2]; ring⟩, rfl⟩

theorem card_class_fiber_mul_sub_one (hP : τ P0 = P0) (hPr : ∀ E ∈ Pr, dg E = 0) (hC : Cnt τ Pr Q g) {n : ℕ}
    (hn : 2 * g ≤ n + 1) (c : InvariantDegreeZeroClasses τ Pr) :
    (Set.ncard {E : X →₀ ℤ | E ∈ Eff τ n ∧ (c : (X →₀ ℤ) ⧸ Pr) =
      QuotientAddGroup.mk' Pr (E - (n : ℤ) • Finsupp.single P0 1)} : ℤ) * ((Q : ℤ) - 1) =
      (Q : ℤ) ^ (n + 1 - g) - 1 := by
  obtain ⟨c, E0, hE0, rfl⟩ := c
  have hd : dg (E0 + (n : ℤ) • Finsupp.single P0 1) = n := by
    rw [orbitSums_degree_add, orbitSums_degree_zsmul, orbitSums_degree_single, hE0.2]; ring
  have h := hC (E0 + (n : ℤ) • Finsupp.single P0 1) (invariant_divisor_add hE0.1 (invariant_smul_single_of_fixed hP n))
    (by rw [hd]; omega)
  have he : ((n : ℤ) + 1 - g).toNat = n + 1 - g := by omega
  rw [hd, he] at h
  rw [← h]
  congr 3
  ext E
  have hq : QuotientAddGroup.mk' Pr E0 =
      QuotientAddGroup.mk' Pr (E - (n : ℤ) • Finsupp.single P0 1) ↔
      E - (E0 + (n : ℤ) • Finsupp.single P0 1) ∈ Pr := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
    have : -E0 + (E - (n : ℤ) • Finsupp.single P0 1) =
        E - (E0 + (n : ℤ) • Finsupp.single P0 1) := by abel
    rw [this]
  simp only [Set.mem_setOf_eq]
  rw [hq]
  constructor
  · rintro ⟨⟨a, b, _⟩, d⟩; exact ⟨a, b, d⟩
  · rintro ⟨a, b, d⟩
    refine ⟨⟨a, b, ?_⟩, d⟩
    have := hPr _ d
    rw [orbitSums_degree_sub, hd] at this; omega

theorem finite_invariant_classes (hQ : 2 ≤ Q) (hP : τ P0 = P0) (hPr : ∀ E ∈ Pr, dg E = 0)
    (hF : ∀ n : ℕ, (Eff τ n).Finite) (hC : Cnt τ Pr Q g) : Finite (InvariantDegreeZeroClasses τ Pr) := by
  have h : (InvariantDegreeZeroClasses τ Pr : Set ((X →₀ ℤ) ⧸ Pr)).Finite := by
    refine ((hF (2 * g)).image fun E =>
      QuotientAddGroup.mk' Pr (E - ((2 * g : ℕ) : ℤ) • Finsupp.single P0 1)).subset fun c hc => ?_
    have h1 := card_class_fiber_mul_sub_one hP hPr hC (n := 2 * g) (by omega) ⟨c, hc⟩
    have h2 : (1 : ℤ) < (Q : ℤ) ^ (2 * g + 1 - g) :=
      one_lt_pow₀ (by exact_mod_cast hQ) (by omega)
    obtain ⟨E, hE, e⟩ := Set.nonempty_of_ncard_ne_zero (s := {E : X →₀ ℤ | E ∈ Eff τ (2 * g) ∧
      c = QuotientAddGroup.mk' Pr (E - ((2 * g : ℕ) : ℤ) • Finsupp.single P0 1)}) (by
        intro h0
        simp only [h0] at h1
        omega)
    exact ⟨E, hE, e.symm⟩
  exact h

open Classical in
theorem sum_effective_eq_sum_classes [Fintype (InvariantDegreeZeroClasses τ Pr)] (hP : τ P0 = P0) {n : ℕ} (hF : (Eff τ n).Finite) {R : Type}
    [AddCommMonoid R] (f : (X →₀ ℤ) → R) :
    ∑ E ∈ hF.toFinset, f E = ∑ c : InvariantDegreeZeroClasses τ Pr, ∑ E ∈ hF.toFinset with (c : (X →₀ ℤ) ⧸ Pr) =
      QuotientAddGroup.mk' Pr (E - (n : ℤ) • Finsupp.single P0 1), f E := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E hE => ?_
  rw [Finset.sum_eq_single (⟨_, mk_sub_smul_single_mem_of_effective hP (hF.mem_toFinset.1 hE)⟩ : InvariantDegreeZeroClasses τ Pr)]
  · rw [if_pos rfl]
  · intro c _ hc
    rw [if_neg fun e => hc (Subtype.ext e)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem zc : ClassesStatement := by
  classical
  intro X τ P0 Pr Q g hQ hP hPr hF hC
  have hfin := finite_invariant_classes hQ hP hPr hF hC
  refine ⟨hfin, fun n hn => ?_⟩
  have := Fintype.ofFinite (InvariantDegreeZeroClasses τ Pr)
  have hc : ∀ c : InvariantDegreeZeroClasses τ Pr, (Finset.card {E ∈ (hF n).toFinset | (c : (X →₀ ℤ) ⧸ Pr) =
      QuotientAddGroup.mk' Pr (E - (n : ℤ) • Finsupp.single P0 1)} : ℤ) * ((Q : ℤ) - 1) =
      (Q : ℤ) ^ (n + 1 - g) - 1 := by
    intro c
    rw [← card_class_fiber_mul_sub_one hP hPr hC hn c, ← Set.ncard_coe_finset]
    congr 3
    ext E
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset]
  constructor
  · rw [Set.ncard_eq_toFinset_card _ (hF n), Finset.card_eq_sum_ones,
      sum_effective_eq_sum_classes (Pr := Pr) hP (hF n)]
    simp only [← Finset.card_eq_sum_ones]
    rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_congr rfl fun c _ => hc c, Finset.sum_const,
      Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
  · intro K _ ψ χ hψ hχ
    rw [finsum_mem_eq_finite_toFinset_sum _ (hF n), sum_effective_eq_sum_classes (Pr := Pr) hP (hF n)]
    have hQ1 : (Q : ℤ) - 1 ≠ 0 := by omega
    have h1 : ∀ c : InvariantDegreeZeroClasses τ Pr, ∑ E ∈ (hF n).toFinset with (c : (X →₀ ℤ) ⧸ Pr) =
        QuotientAddGroup.mk' Pr (E - (n : ℤ) • Finsupp.single P0 1), χ E =
        (Finset.card {E ∈ (hF n).toFinset | ((0 : InvariantDegreeZeroClasses τ Pr) : (X →₀ ℤ) ⧸ Pr) =
          QuotientAddGroup.mk' Pr (E - (n : ℤ) • Finsupp.single P0 1)}) • ψ c := by
      intro c
      have h2 := mul_right_cancel₀ hQ1 ((hc c).trans (hc 0).symm)
      rw [← Nat.cast_injective h2, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun E hE => ?_
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hE
      have h5 := (hF n).mem_toFinset.1 h3
      exact hχ E c h5.2.1 (by rw [h5.2.2]; exact h4)
    rw [Finset.sum_congr rfl fun c _ => h1 c, ← Finset.smul_sum,
      AddChar.sum_eq_zero_of_ne_one hψ, smul_zero]
end
end AbsoluteGrothendieck.ClassGroupPTorsion
