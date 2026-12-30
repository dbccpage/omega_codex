import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.LinearIndependence

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : ValuationSubring F} {t : F}
  {S : Finset (ValuationSubring L)} {e : ValuationSubring L → ℕ} {pi : ValuationSubring L → L}
  {ι : Type} [Fintype ι] {rg : ι → ValuationSubring L} {lv : ι → ℕ} {z bt : ι → L}

theorem adaptedFamily_reduced_coord_eq (ht0 : t ≠ 0) (htu : ∀ y : F, A.valuation y < 1 → A.valuation y ≤ A.valuation t)
    (H : IsAdaptedValuationFamily A t S e pi rg lv z bt)
    (hpu : ∀ B ∈ S, ∀ x : L, B.valuation x < 1 → B.valuation x ≤ B.valuation (pi B))
    (c : L) (hc : ∀ B ∈ S, c ∈ B) (i : ι) (g m : ι → F) (hg : c * z i = ∑ k, g k • z k)
    (hm : ∀ k, m k ∈ A) (hm0 : ∀ k, ¬ (rg k = rg i ∧ lv k = lv i) → m k = 0)
    (hres : (rg i).valuation (c * bt i - ∑ k, algebraMap F L (m k) * bt k) < 1) :
    ∀ k, (rg k ≠ rg i ∨ lv k ≤ lv i) → A.valuation (g k - m k) < 1 := by
  have hgA : ∀ k, g k ∈ A := adaptedFamily_coord_mem ht0 htu H (c * z i)
    (fun B hB => B.mul_mem _ _ (hc B hB) (H.2.2.2.2.1 i B hB)) g hg
  obtain ⟨hS, hrg, hpi, hlv, hz, hzo, hzr, hbt, hli⟩ := H
  have hdA : ∀ k, g k - m k ∈ A := fun k => sub_mem (hgA k) (hm k)
  have hy : ∑ k, algebraMap F L (g k - m k) * z k = c * z i - ∑ k, algebraMap F L (m k) * z k := by
    rw [hg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Algebra.smul_def, map_sub]; ring
  have hAB : ∀ B ∈ S, ∀ k, algebraMap F L (m k) ∈ B := fun B hB k => by
    have : m k ∈ B.comap (algebraMap F L) := by rw [(hS B).1 hB]; exact hm k
    exact this
  intro k hk
  by_cases hkB : rg k = rg i
  ·
    set B := rg i with hBdef
    have hB := hrg i
    obtain ⟨hp0, hp1, hT⟩ := hpi B hB
    have hkl : lv k ≤ lv i := hk.resolve_left (not_not.mpr hkB)
    have hJ : lv i + 1 ≤ e B := hlv i
    have hTc : B.valuation (algebraMap F L t) ≤ B.valuation (pi B) ^ (lv i + 1) := by
      rw [hT]; exact pow_le_pow_of_le_one zero_le hp1.le hJ
    have hyB : B.valuation (c * z i - ∑ k, algebraMap F L (m k) * z k) ≤
        B.valuation (pi B) ^ (lv i + 1) := by
      have hsplit : c * z i - ∑ k, algebraMap F L (m k) * z k =
          pi B ^ lv i * (c * bt i - ∑ k, algebraMap F L (m k) * bt k) +
          (c * (z i - pi B ^ lv i * bt i) -
            ∑ k, algebraMap F L (m k) * (z k - pi B ^ lv i * bt k)) := by
        rw [mul_sub, Finset.mul_sum]
        have : ∀ k, pi B ^ lv i * (algebraMap F L (m k) * bt k) =
            algebraMap F L (m k) * z k - algebraMap F L (m k) * (z k - pi B ^ lv i * bt k) :=
          fun k => by ring
        simp only [this, Finset.sum_sub_distrib]
        ring
      rw [hsplit]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow, pow_succ]
        exact mul_le_mul' le_rfl (hpu B hB _ hres)
      · refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
        · rw [map_mul]
          calc B.valuation c * B.valuation (z i - pi B ^ lv i * bt i)
              ≤ 1 * B.valuation (algebraMap F L t) :=
                mul_le_mul' ((B.valuation_le_one_iff _).2 (hc B hB)) (hzr i)
            _ ≤ B.valuation (pi B) ^ (lv i + 1) := by rw [one_mul]; exact hTc
        · refine Valuation.map_sum_le _ (fun k _ => ?_)
          by_cases hkk : rg k = rg i ∧ lv k = lv i
          · rw [map_mul]
            have h1 := hzr k
            rw [hkk.1, hkk.2] at h1
            calc B.valuation (algebraMap F L (m k)) * B.valuation (z k - pi B ^ lv i * bt k)
                ≤ 1 * B.valuation (algebraMap F L t) :=
                  mul_le_mul' ((B.valuation_le_one_iff _).2 (hAB B hB k)) h1
              _ ≤ B.valuation (pi B) ^ (lv i + 1) := by rw [one_mul]; exact hTc
          · rw [hm0 k hkk, map_zero, zero_mul, map_zero]; exact zero_le
    rw [← hy] at hyB
    exact coeff_valuation_lt_one_of_level_family A t htu ht0 B ((hS B).1 hB) (pi B) hp0 hp1 (e B) hT z bt (fun k => rg k = B) lv
      (fun k => hz k B hB) (fun k hk => hzo k B hB hk) (fun k hk => by rw [← hk]; exact hzr k)
      (fun k hk => by rw [← hk]; exact hbt k) (fun j => hli B ((hS B).1 hB) j) (lv i + 1) hJ
      (fun k => g k - m k) hdA hyB k hkB (by omega)
  ·
    set B := rg k with hBdef
    have hB := hrg k
    obtain ⟨hp0, hp1, hT⟩ := hpi B hB
    have hne : rg i ≠ B := fun h => hkB h.symm
    have hyB : B.valuation (∑ k, algebraMap F L (g k - m k) * z k) ≤ B.valuation (pi B) ^ e B := by
      rw [hy, ← hT]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        calc B.valuation c * B.valuation (z i) ≤ 1 * B.valuation (algebraMap F L t) :=
              mul_le_mul' ((B.valuation_le_one_iff _).2 (hc B hB)) (hzo i B hB hne)
          _ = B.valuation (algebraMap F L t) := one_mul _
      · refine Valuation.map_sum_le _ (fun k' _ => ?_)
        by_cases hkk : rg k' = rg i ∧ lv k' = lv i
        · rw [map_mul]
          calc B.valuation (algebraMap F L (m k')) * B.valuation (z k')
              ≤ 1 * B.valuation (algebraMap F L t) :=
                mul_le_mul' ((B.valuation_le_one_iff _).2 (hAB B hB k'))
                  (hzo k' B hB (by rw [hkk.1]; exact hne))
            _ = B.valuation (algebraMap F L t) := one_mul _
        · rw [hm0 k' hkk, map_zero, zero_mul]; exact zero_le
    exact coeff_valuation_lt_one_of_level_family A t htu ht0 B ((hS B).1 hB) (pi B) hp0 hp1 (e B) hT z bt (fun k => rg k = B) lv
      (fun k => hz k B hB) (fun k hk => hzo k B hB hk) (fun k hk => by rw [← hk]; exact hzr k)
      (fun k hk => by rw [← hk]; exact hbt k) (fun j => hli B ((hS B).1 hB) j) (e B) le_rfl
      (fun k => g k - m k) hdA hyB k rfl (hlv k)

end
