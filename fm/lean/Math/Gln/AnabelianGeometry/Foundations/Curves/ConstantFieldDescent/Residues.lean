import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.RiemannRochSpaces

noncomputable section

open Classical

namespace PadicSections.G.Residues₂

open PadicSections.B PadicSections.G.DefinableFunctionsPart1

variable {K k Fk : Type} [Field K] [Field k] [Algebra K k] [Field Fk] [Algebra k Fk]

theorem exmin {M : ℕ} (c : Fin M → k) (h : ∃ j, c j ≠ 0) (d : Fin M → ℤ) :
    ∃ j₀, c j₀ ≠ 0 ∧ ∀ j, c j ≠ 0 → d j₀ ≤ d j := by
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => c j ≠ 0) d
    (by obtain ⟨j, hj⟩ := h; exact ⟨j, by simp [hj]⟩)
  exact ⟨j₀, (Finset.mem_filter.1 hj₀).2, fun j hj => hmin j (by simp [hj])⟩

theorem ex_ne {M : ℕ} (c : Fin M → k) (w : Fin M → Fk) (h : ∑ j, c j • w j ≠ 0) :
    ∃ j, c j ≠ 0 := by
  by_contra hh
  push Not at hh
  exact h (Finset.sum_eq_zero fun j _ => by rw [hh j, zero_smul])

theorem resid (L : IntermediateField K k) {v : HPlace k Fk} {π : Fk} (hπ : IsUnif v π) {M : ℕ}
    (w : Fin M → Fk) (d : Fin M → ℤ) (hd : Function.Injective d)
    (hw : ∀ j, v.1.valuation (w j) = v.1.valuation π ^ d j) (a b : Fin M → k)
    (ha : ∀ j, a j ∈ L) (hb : ∀ j, b j ∈ L) (hb0 : ∑ j, b j • w j ≠ 0)
    (hf : (∑ j, a j • w j) / (∑ j, b j • w j) ∈ v.1) :
    ∃ c ∈ L, v.1.valuation ((∑ j, a j • w j) / (∑ j, b j • w j) - algebraMap k Fk c) < 1 := by
  set sa := ∑ j, a j • w j with hsa
  set sb := ∑ j, b j • w j with hsb
  obtain ⟨jb, hjb, hminb⟩ := exmin b (ex_ne b w hb0) d
  have hvb : v.1.valuation sb = v.1.valuation π ^ d jb := val_sum_min hπ w d hd hw b jb hjb hminb
  have hvb0 : v.1.valuation sb ≠ 0 := (Valuation.ne_zero_iff _).2 hb0
  have hvbpos : 0 < v.1.valuation sb := zero_lt_iff.2 hvb0
  by_cases ha0 : sa = 0
  · refine ⟨0, zero_mem _, ?_⟩
    rw [ha0, zero_div, map_zero, sub_zero, map_zero]
    exact zero_lt_one
  obtain ⟨ja, hja, hmina⟩ := exmin a (ex_ne a w ha0) d
  have hva : v.1.valuation sa = v.1.valuation π ^ d ja := val_sum_min hπ w d hd hw a ja hja hmina
  have hle : v.1.valuation (sa / sb) ≤ 1 := (v.1.valuation_le_one_iff _).2 hf
  rw [map_div₀, div_le_one₀ hvbpos, hva, hvb, zpow_le_iff hπ] at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hvbpos, hva, hvb, zpow_lt_iff hπ]
    exact hlt
  · have hj : jb = ja := hd heq
    subst hj
    refine ⟨a jb / b jb, div_mem (ha jb) (hb jb), ?_⟩
    have hrw : sa / sb - algebraMap k Fk (a jb / b jb) =
        (∑ j, (a j - a jb / b jb * b j) • w j) / sb := by
      rw [eq_div_iff hb0, sub_mul, div_mul_cancel₀ _ hb0, hsa, hsb, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_smul, mul_smul, Algebra.smul_def (a jb / b jb)]
    rw [hrw]
    by_cases he0 : ∑ j, (a j - a jb / b jb * b j) • w j = 0
    · rw [he0, zero_div, map_zero]
      exact zero_lt_one
    obtain ⟨je, hje, hmine⟩ := exmin _ (ex_ne _ w he0) d
    have hve := val_sum_min hπ w d hd hw _ je hje hmine
    rw [map_div₀, div_lt_one₀ hvbpos, hve, hvb, zpow_lt_iff hπ]
    have hne : je ≠ jb := by
      rintro rfl
      apply hje
      rw [div_mul_cancel₀ _ hjb, sub_self]
    have hle2 : d jb ≤ d je := by
      by_cases hae : a je = 0
      · have hbe : b je ≠ 0 := by
          intro hbe
          apply hje
          rw [hae, hbe, mul_zero, sub_zero]
        exact hminb je hbe
      · exact hmina je hae
    exact lt_of_le_of_ne hle2 (fun h => hne (hd h).symm)

end PadicSections.G.Residues₂
