import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.LeadingTerm

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem residue_independent_combination_ne_zero {F L : Type} [Field F] [Field L] [Algebra F L] (A : ValuationSubring F)
    (B : ValuationSubring L) (hB : B.comap (algebraMap F L) = A) {ι : Type} (s : Finset ι)
    (bt : ι → L) (hbt : ∀ l ∈ s, bt l ∈ B)
    (hli : letI := (residueFieldMapOver₂ A B hB).toAlgebra
      LinearIndependent (IsLocalRing.ResidueField A)
        (fun l : s => residueOrZero₂ B (bt l)))
    (a : ι → F) (ha : ∀ l ∈ s, a l ∈ A) (hnz : ∃ l ∈ s, A.valuation (a l) = 1) :
    B.valuation (∑ l ∈ s, algebraMap F L (a l) * bt l) = 1 := by
  letI := (residueFieldMapOver₂ A B hB).toAlgebra
  have hmem : ∀ l ∈ s, algebraMap F L (a l) * bt l ∈ B := fun l hl =>
    B.mul_mem _ _ (by
      have : a l ∈ B.comap (algebraMap F L) := by rw [hB]; exact ha l hl
      exact this) (hbt l hl)
  have hsum : ∑ l ∈ s, algebraMap F L (a l) * bt l ∈ B := B.sum_mem hmem
  rcases B.valuation_lt_one_or_eq_one ⟨_, hsum⟩ with h | h
  · exfalso
    have hres : residueOrZero₂ B (∑ l ∈ s, algebraMap F L (a l) * bt l) = 0 := by
      rw [residueOrZero_of_mem B hsum, IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff]
      exact h
    rw [← Finset.sum_attach s, residueOrZero_sum B s.attach
      (fun l : s => algebraMap F L (a l) * bt l) (fun l => hmem l.1 l.2)] at hres
    have hterm : ∀ l : s, residueOrZero₂ B (algebraMap F L (a l) * bt l) =
        IsLocalRing.residue A ⟨a l, ha l l.2⟩ • residueOrZero₂ B (bt l) := fun l => by
      rw [show algebraMap F L (a l) = algebraMap F L ((⟨a l, ha l l.2⟩ : A) : F) from rfl,
        residueOrZero_algebraMap_mul A B hB ⟨a l, ha l l.2⟩ (hbt l l.2), Algebra.smul_def]
      rfl
    simp only [hterm] at hres
    rw [Fintype.linearIndependent_iff] at hli
    rw [Finset.attach_eq_univ] at hres
    have h0 := hli _ hres
    obtain ⟨l, hl, hl1⟩ := hnz
    have := h0 ⟨l, hl⟩
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at this
    exact absurd hl1 (ne_of_lt this)
  · exact h

theorem coeff_valuation_lt_one_of_level_family {F L : Type} [Field F] [Field L] [Algebra F L] (A : ValuationSubring F) (t : F)
    (htu : ∀ y : F, A.valuation y < 1 → A.valuation y ≤ A.valuation t) (ht0 : t ≠ 0)
    (B : ValuationSubring L) (hB : B.comap (algebraMap F L) = A)
    (p : L) (hp0 : p ≠ 0) (hp : B.valuation p < 1) (eB : ℕ)
    (hT : B.valuation (algebraMap F L t) = B.valuation p ^ eB)
    {ι : Type} [Fintype ι] (z bt : ι → L) (atB : ι → Prop) (lv : ι → ℕ)
    (hz : ∀ i, z i ∈ B)
    (hzo : ∀ i, ¬ atB i → B.valuation (z i) ≤ B.valuation (algebraMap F L t))
    (hzr : ∀ i, atB i → B.valuation (z i - p ^ lv i * bt i) ≤ B.valuation (algebraMap F L t))
    (hbt : ∀ i, atB i → bt i ∈ B)
    (hli : ∀ j, letI := (residueFieldMapOver₂ A B hB).toAlgebra
      LinearIndependent (IsLocalRing.ResidueField A)
        (fun l : (Finset.univ.filter (fun i => atB i ∧ lv i = j)) => residueOrZero₂ B (bt l)))
    (J : ℕ) (hJ : J ≤ eB) (a : ι → F) (ha : ∀ i, a i ∈ A)
    (hy : B.valuation (∑ i, algebraMap F L (a i) * z i) ≤ B.valuation p ^ J) :
    ∀ i, atB i → lv i < J → A.valuation (a i) < 1 := by
  have haB : ∀ i, algebraMap F L (a i) ∈ B := fun i => by
    have : a i ∈ B.comap (algebraMap F L) := by rw [hB]; exact ha i
    exact this
  have haB1 : ∀ i, B.valuation (algebraMap F L (a i)) ≤ 1 := fun i =>
    (B.valuation_le_one_iff _).2 (haB i)
  by_contra hcon
  push_neg at hcon
  have hex : ∃ j, ∃ i, atB i ∧ lv i = j ∧ j < J ∧ A.valuation (a i) = 1 := by
    obtain ⟨i, hi, hiJ, hi1⟩ := hcon
    exact ⟨lv i, i, hi, rfl, hiJ, le_antisymm ((A.valuation_le_one_iff _).2 (ha i)) hi1⟩
  set j0 := Nat.find hex with hyp425
  obtain ⟨i0, hi0B, hi0l, hj0J, hi01⟩ := Nat.find_spec hex
  have hmin : ∀ i, atB i → lv i < j0 → A.valuation (a i) < 1 := by
    intro i hi hil
    have := Nat.find_min hex hil
    push_neg at this
    rcases ((A.valuation_le_one_iff _).2 (ha i)).lt_or_eq with h | h
    · exact h
    · exact absurd h (this i hi rfl (lt_trans hil hj0J))
  have hv0 : B.valuation p ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
  have hTc : B.valuation (algebraMap F L t) ≤ B.valuation p ^ (j0 + 1) := by
    rw [hT]; exact pow_le_pow_of_le_one zero_le hp.le (by omega)
  set s := Finset.univ.filter (fun i => atB i ∧ lv i = j0) with hs
  have hsplit : ∑ i, algebraMap F L (a i) * z i =
      p ^ j0 * ∑ i ∈ s, algebraMap F L (a i) * bt i +
        (∑ i ∈ s, algebraMap F L (a i) * (z i - p ^ lv i * bt i) +
          ∑ i ∈ Finset.univ.filter (fun i => ¬ (atB i ∧ lv i = j0)), algebraMap F L (a i) * z i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => atB i ∧ lv i = j0), ← hs,
      ← add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [(Finset.mem_filter.mp hi).2.2]
    ring
  have hu : B.valuation (∑ i ∈ s, algebraMap F L (a i) * bt i) = 1 :=
    residue_independent_combination_ne_zero A B hB s bt (fun l hl => hbt l (Finset.mem_filter.mp hl).2.1) (hli j0) a
      (fun l _ => ha l) ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0B, hi0l⟩, hi01⟩
  have hr : B.valuation (∑ i ∈ s, algebraMap F L (a i) * (z i - p ^ lv i * bt i) +
        ∑ i ∈ Finset.univ.filter (fun i => ¬ (atB i ∧ lv i = j0)), algebraMap F L (a i) * z i) ≤
      B.valuation p ^ (j0 + 1) := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · refine Valuation.map_sum_le _ (fun i hi => ?_)
      rw [map_mul]
      calc B.valuation (algebraMap F L (a i)) * B.valuation (z i - p ^ lv i * bt i)
          ≤ 1 * B.valuation (algebraMap F L t) :=
            mul_le_mul' (haB1 i) (hzr i (Finset.mem_filter.mp hi).2.1)
        _ ≤ B.valuation p ^ (j0 + 1) := by rw [one_mul]; exact hTc
    · refine Valuation.map_sum_le _ (fun i hi => ?_)
      have hni := (Finset.mem_filter.mp hi).2
      rw [map_mul]
      by_cases hiB : atB i
      · have hne : lv i ≠ j0 := fun h => hni ⟨hiB, h⟩
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        ·
          have h1 := htu _ (hmin i hiB hlt)
          have hq : a i / t ∈ A := A.mem_of_valuation_le_one _ (by
            rw [map_div₀]; exact div_le_one_of_le₀ h1 zero_le)
          have hqB : algebraMap F L (a i / t) ∈ B := by
            have : a i / t ∈ B.comap (algebraMap F L) := by rw [hB]; exact hq
            exact this
          have heq : algebraMap F L (a i) = algebraMap F L t * algebraMap F L (a i / t) := by
            rw [← map_mul, mul_div_cancel₀ _ ht0]
          rw [heq, map_mul]
          calc B.valuation (algebraMap F L t) * B.valuation (algebraMap F L (a i / t)) *
                B.valuation (z i) ≤ B.valuation (algebraMap F L t) * 1 * 1 :=
                mul_le_mul' (mul_le_mul' le_rfl ((B.valuation_le_one_iff _).2 hqB))
                  ((B.valuation_le_one_iff _).2 (hz i))
            _ ≤ B.valuation p ^ (j0 + 1) := by rw [mul_one, mul_one]; exact hTc
        · have hzi : z i = p ^ lv i * bt i + (z i - p ^ lv i * bt i) := by ring
          have h2 : B.valuation (z i) ≤ B.valuation p ^ (j0 + 1) := by
            rw [hzi]
            refine (Valuation.map_add _ _ _).trans (max_le ?_ ((hzr i hiB).trans hTc))
            rw [map_mul, map_pow]
            calc B.valuation p ^ lv i * B.valuation (bt i) ≤ B.valuation p ^ lv i * 1 :=
                  mul_le_mul' le_rfl ((B.valuation_le_one_iff _).2 (hbt i hiB))
              _ ≤ B.valuation p ^ (j0 + 1) := by
                  rw [mul_one]; exact pow_le_pow_of_le_one zero_le hp.le (by omega)
          calc B.valuation (algebraMap F L (a i)) * B.valuation (z i)
              ≤ 1 * B.valuation p ^ (j0 + 1) := mul_le_mul' (haB1 i) h2
            _ = B.valuation p ^ (j0 + 1) := one_mul _
      · calc B.valuation (algebraMap F L (a i)) * B.valuation (z i)
            ≤ 1 * B.valuation (algebraMap F L t) := mul_le_mul' (haB1 i) (hzo i hiB)
          _ ≤ B.valuation p ^ (j0 + 1) := by rw [one_mul]; exact hTc
  have hval := valuation_pow_mul_unit_add_eq B j0 hp0 hp hu hr
  rw [← hsplit] at hval
  rw [hval] at hy
  have h3 : B.valuation p ^ J ≤ B.valuation p ^ (j0 + 1) :=
    pow_le_pow_of_le_one zero_le hp.le (by omega)
  have h4 : B.valuation p ^ (j0 + 1) < B.valuation p ^ j0 := by
    rw [pow_succ]
    calc B.valuation p ^ j0 * B.valuation p < B.valuation p ^ j0 * 1 :=
          mul_lt_mul_of_pos_left hp (pow_pos (zero_lt_iff.2 hv0) _)
      _ = B.valuation p ^ j0 := mul_one _
  exact absurd (hy.trans h3) (not_le.mpr h4)
