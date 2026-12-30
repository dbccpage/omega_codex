import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.IndexCard

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : ValuationSubring F} {t : F}
  {S : Finset (ValuationSubring L)} {e : ValuationSubring L → ℕ} {pi : ValuationSubring L → L}
  {ι : Type} [Fintype ι] {rg : ι → ValuationSubring L} {lv : ι → ℕ} {z bt : ι → L}

theorem valuation_algebraMap_mul_le_uniformizer (ht0 : t ≠ 0) (htu : ∀ y : F, A.valuation y < 1 → A.valuation y ≤ A.valuation t)
    (B : ValuationSubring L) (hB : B.comap (algebraMap F L) = A) (a : F) (ha : A.valuation a < 1)
    (w : L) (hw : w ∈ B) :
    B.valuation (algebraMap F L a * w) ≤ B.valuation (algebraMap F L t) := by
  have h1 := htu _ ha
  have hq : a / t ∈ A := A.mem_of_valuation_le_one _ (by
    rw [map_div₀]; exact div_le_one_of_le₀ h1 zero_le)
  have hqB : algebraMap F L (a / t) ∈ B := by
    have : a / t ∈ B.comap (algebraMap F L) := by rw [hB]; exact hq
    exact this
  have heq : algebraMap F L a * w = algebraMap F L t * (algebraMap F L (a / t) * w) := by
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ ht0]
  rw [heq, map_mul]
  calc B.valuation (algebraMap F L t) * B.valuation (algebraMap F L (a / t) * w)
      ≤ B.valuation (algebraMap F L t) * 1 :=
        mul_le_mul' le_rfl ((B.valuation_le_one_iff _).2 (B.mul_mem _ _ hqB hw))
    _ = _ := mul_one _

theorem tvZero (ht0 : t ≠ 0) (htu : ∀ y : F, A.valuation y < 1 → A.valuation y ≤ A.valuation t)
    (H : IsAdaptedValuationFamily A t S e pi rg lv z bt) (c : L) (hc : ∀ B ∈ S, c ∈ B) (y : ι) (g : ι → F)
    (hg : c * z y = ∑ k, g k • z k) :
    ∀ k, (rg k ≠ rg y ∨ lv k < lv y) → A.valuation (g k) < 1 := by
  have hgA : ∀ k, g k ∈ A := adaptedFamily_coord_mem ht0 htu H (c * z y)
    (fun B hB => B.mul_mem _ _ (hc B hB) (H.2.2.2.2.1 y B hB)) g hg
  obtain ⟨hS, hrg, hpi, hlv, hz, hzo, hzr, hbt, hli⟩ := H
  have hsum : ∑ k, algebraMap F L (g k) * z k = c * z y := by
    rw [hg]; exact Finset.sum_congr rfl (fun k _ => (Algebra.smul_def _ _).symm)
  intro k hk
  by_cases hkB : rg k = rg y
  · have hkl : lv k < lv y := hk.resolve_left (not_not.mpr hkB)
    set B := rg y with hBdef
    have hB := hrg y
    obtain ⟨hp0, hp1, hT⟩ := hpi B hB
    have hyB : B.valuation (∑ k, algebraMap F L (g k) * z k) ≤ B.valuation (pi B) ^ lv y := by
      rw [hsum]
      have : c * z y = c * (pi B ^ lv y * bt y) + c * (z y - pi B ^ lv y * bt y) := by ring
      rw [this]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_mul, map_pow]
        calc B.valuation c * (B.valuation (pi B) ^ lv y * B.valuation (bt y))
            ≤ 1 * (B.valuation (pi B) ^ lv y * 1) :=
              mul_le_mul' ((B.valuation_le_one_iff _).2 (hc B hB))
                (mul_le_mul' le_rfl ((B.valuation_le_one_iff _).2 (hbt y)))
          _ = _ := by rw [one_mul, mul_one]
      · rw [map_mul]
        calc B.valuation c * B.valuation (z y - pi B ^ lv y * bt y)
            ≤ 1 * B.valuation (algebraMap F L t) :=
              mul_le_mul' ((B.valuation_le_one_iff _).2 (hc B hB)) (hzr y)
          _ ≤ B.valuation (pi B) ^ lv y := by
              rw [one_mul, hT]; exact pow_le_pow_of_le_one zero_le hp1.le (hlv y).le
    exact coeff_valuation_lt_one_of_level_family A t htu ht0 B ((hS B).1 hB) (pi B) hp0 hp1 (e B) hT z bt (fun k => rg k = B) lv
      (fun k => hz k B hB) (fun k hk => hzo k B hB hk) (fun k hk => by rw [← hk]; exact hzr k)
      (fun k hk => by rw [← hk]; exact hbt k) (fun j => hli B ((hS B).1 hB) j) (lv y) (hlv y).le
      g hgA hyB k hkB hkl
  · set B := rg k with hBdef
    have hB := hrg k
    obtain ⟨hp0, hp1, hT⟩ := hpi B hB
    have hne : rg y ≠ B := fun h => hkB h.symm
    have hyB : B.valuation (∑ k, algebraMap F L (g k) * z k) ≤ B.valuation (pi B) ^ e B := by
      rw [hsum, ← hT, map_mul]
      calc B.valuation c * B.valuation (z y) ≤ 1 * B.valuation (algebraMap F L t) :=
            mul_le_mul' ((B.valuation_le_one_iff _).2 (hc B hB)) (hzo y B hB hne)
        _ = _ := one_mul _
    exact coeff_valuation_lt_one_of_level_family A t htu ht0 B ((hS B).1 hB) (pi B) hp0 hp1 (e B) hT z bt (fun k => rg k = B) lv
      (fun k => hz k B hB) (fun k hk => hzo k B hB hk) (fun k hk => by rw [← hk]; exact hzr k)
      (fun k hk => by rw [← hk]; exact hbt k) (fun j => hli B ((hS B).1 hB) j) (e B) le_rfl
      g hgA hyB k rfl (hlv k)

end

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : ValuationSubring F} {t : F}
  {S : Finset (ValuationSubring L)} {e : ValuationSubring L → ℕ} {pi : ValuationSubring L → L}
  {ι : Type} [Fintype ι] {rg : ι → ValuationSubring L} {lv : ι → ℕ} {z bt : ι → L}

theorem adaptedFamily_residue_eq_block_sum (ht0 : t ≠ 0) (htu : ∀ y : F, A.valuation y < 1 → A.valuation y ≤ A.valuation t)
    (H : IsAdaptedValuationFamily A t S e pi rg lv z bt) (c : L) (hc : ∀ B ∈ S, c ∈ B) (y : ι) (g : ι → F)
    (hg : c * z y = ∑ k, g k • z k) :
    (rg y).valuation (c * bt y - ∑ k ∈ Finset.univ.filter (fun k => rg k = rg y ∧ lv k = lv y),
      algebraMap F L (g k) * bt k) < 1 := by
  have hgA : ∀ k, g k ∈ A := adaptedFamily_coord_mem ht0 htu H (c * z y)
    (fun B hB => B.mul_mem _ _ (hc B hB) (H.2.2.2.2.1 y B hB)) g hg
  have hsmall := tvZero ht0 htu H c hc y g hg
  obtain ⟨hS, hrg, hpi, hlv, hz, hzo, hzr, hbt, hli⟩ := H
  set B := rg y with hBdef
  have hB := hrg y
  have hBA := (hS B).1 hB
  obtain ⟨hp0, hp1, hT⟩ := hpi B hB
  set j := lv y with hj
  set s := Finset.univ.filter (fun k => rg k = B ∧ lv k = j) with hs
  have hTc : B.valuation (algebraMap F L t) ≤ B.valuation (pi B) ^ (j + 1) := by
    rw [hT]; exact pow_le_pow_of_le_one zero_le hp1.le (hlv y)
  have hgB : ∀ k, B.valuation (algebraMap F L (g k)) ≤ 1 := fun k => by
    apply (B.valuation_le_one_iff _).2
    have : g k ∈ B.comap (algebraMap F L) := by rw [hBA]; exact hgA k
    exact this
  set X := c * bt y - ∑ k ∈ s, algebraMap F L (g k) * bt k with hX
  have hid : pi B ^ j * X =
      ∑ k ∈ Finset.univ.filter (fun k => ¬ (rg k = B ∧ lv k = j)), algebraMap F L (g k) * z k -
        (c * (z y - pi B ^ j * bt y) - ∑ k ∈ s, algebraMap F L (g k) * (z k - pi B ^ j * bt k)) := by
    have h1 : c * z y = ∑ k ∈ s, algebraMap F L (g k) * z k +
        ∑ k ∈ Finset.univ.filter (fun k => ¬ (rg k = B ∧ lv k = j)), algebraMap F L (g k) * z k := by
      rw [Finset.sum_filter_add_sum_filter_not, hg]
      exact Finset.sum_congr rfl (fun k _ => Algebra.smul_def _ _)
    have h2 : ∑ k ∈ s, algebraMap F L (g k) * z k = pi B ^ j * ∑ k ∈ s, algebraMap F L (g k) * bt k +
        ∑ k ∈ s, algebraMap F L (g k) * (z k - pi B ^ j * bt k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hX, mul_sub]
    linear_combination h1 + h2
  have hbd : B.valuation (pi B ^ j * X) ≤ B.valuation (pi B) ^ (j + 1) := by
    rw [hid]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine Valuation.map_sum_le _ (fun k hk => ?_)
      have hni := (Finset.mem_filter.mp hk).2
      by_cases hkB : rg k = B
      · have hne : lv k ≠ j := fun h => hni ⟨hkB, h⟩
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact (valuation_algebraMap_mul_le_uniformizer ht0 htu B hBA (g k) (hsmall k (Or.inr hlt)) (z k) (hz k B hB)).trans hTc
        · have h2 : B.valuation (z k) ≤ B.valuation (pi B) ^ (j + 1) := by
            have : z k = pi B ^ lv k * bt k + (z k - pi B ^ lv k * bt k) := by ring
            rw [this]
            refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
            · rw [map_mul, map_pow]
              calc B.valuation (pi B) ^ lv k * B.valuation (bt k) ≤ B.valuation (pi B) ^ lv k * 1 :=
                    mul_le_mul' le_rfl ((B.valuation_le_one_iff _).2 (hkB ▸ hbt k))
                _ ≤ _ := by rw [mul_one]; exact pow_le_pow_of_le_one zero_le hp1.le (by omega)
            · have := hzr k
              rw [hkB] at this
              exact this.trans hTc
          rw [map_mul]
          calc B.valuation (algebraMap F L (g k)) * B.valuation (z k)
              ≤ 1 * B.valuation (pi B) ^ (j + 1) := mul_le_mul' (hgB k) h2
            _ = _ := one_mul _
      · rw [map_mul]
        calc B.valuation (algebraMap F L (g k)) * B.valuation (z k)
            ≤ 1 * B.valuation (algebraMap F L t) := mul_le_mul' (hgB k) (hzo k B hB hkB)
          _ ≤ _ := by rw [one_mul]; exact hTc
    · refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        calc B.valuation c * B.valuation (z y - pi B ^ j * bt y)
            ≤ 1 * B.valuation (algebraMap F L t) :=
              mul_le_mul' ((B.valuation_le_one_iff _).2 (hc B hB)) (hzr y)
          _ ≤ _ := by rw [one_mul]; exact hTc
      · refine Valuation.map_sum_le _ (fun k hk => ?_)
        obtain ⟨hk1, hk2⟩ := (Finset.mem_filter.mp hk).2
        have := hzr k
        rw [hk1, hk2] at this
        rw [map_mul]
        calc B.valuation (algebraMap F L (g k)) * B.valuation (z k - pi B ^ j * bt k)
            ≤ 1 * B.valuation (algebraMap F L t) := mul_le_mul' (hgB k) this
          _ ≤ _ := by rw [one_mul]; exact hTc
  have hv0 : B.valuation (pi B) ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
  rw [map_mul, map_pow, pow_succ] at hbd
  have hX' : B.valuation X ≤ B.valuation (pi B) :=
    le_of_mul_le_mul_left hbd (pow_pos (zero_lt_iff.2 hv0) _)
  exact lt_of_le_of_lt hX' hp1

end
