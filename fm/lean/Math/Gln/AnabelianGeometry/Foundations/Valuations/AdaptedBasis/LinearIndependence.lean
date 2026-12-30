import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.LevelLemma

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] (A : ValuationSubring F) (t : F)
  (S : Finset (ValuationSubring L)) (e : ValuationSubring L → ℕ) (pi : ValuationSubring L → L)
  {ι : Type} [Fintype ι] (rg : ι → ValuationSubring L) (lv : ι → ℕ) (z bt : ι → L)

def IsAdaptedValuationFamily : Prop :=
  (∀ B, B ∈ S ↔ B.comap (algebraMap F L) = A) ∧ (∀ i, rg i ∈ S) ∧
  (∀ B ∈ S, pi B ≠ 0 ∧ B.valuation (pi B) < 1 ∧
    B.valuation (algebraMap F L t) = B.valuation (pi B) ^ e B) ∧
  (∀ i, lv i < e (rg i)) ∧ (∀ i, ∀ B ∈ S, z i ∈ B) ∧
  (∀ i, ∀ B ∈ S, rg i ≠ B → B.valuation (z i) ≤ B.valuation (algebraMap F L t)) ∧
  (∀ i, (rg i).valuation (z i - pi (rg i) ^ lv i * bt i) ≤ (rg i).valuation (algebraMap F L t)) ∧
  (∀ i, bt i ∈ rg i) ∧
  ∀ B (hB : B.comap (algebraMap F L) = A) j, letI := (residueFieldMapOver₂ A B hB).toAlgebra
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun l : (Finset.univ.filter (fun i => rg i = B ∧ lv i = j)) => residueOrZero₂ B (bt l))

variable {A t S e pi rg lv z bt}

theorem adaptedFamily_coeff_valuation_lt_one (ht0 : t ≠ 0) (htu : ∀ y : F, A.valuation y < 1 → A.valuation y ≤ A.valuation t)
    (H : IsAdaptedValuationFamily A t S e pi rg lv z bt) (a : ι → F) (ha : ∀ i, a i ∈ A)
    (hy : ∀ B ∈ S, B.valuation (∑ i, algebraMap F L (a i) * z i) ≤ B.valuation (algebraMap F L t)) :
    ∀ i, A.valuation (a i) < 1 := by
  obtain ⟨hS, hrg, hpi, hlv, hz, hzo, hzr, hbt, hli⟩ := H
  intro i
  set B := rg i with hBdef
  have hB := hrg i
  obtain ⟨hp0, hp1, hT⟩ := hpi B hB
  refine coeff_valuation_lt_one_of_level_family A t htu ht0 B ((hS B).1 hB) (pi B) hp0 hp1 (e B) hT z bt (fun k => rg k = B) lv
    (fun k => hz k B hB) (fun k hk => hzo k B hB hk) (fun k hk => by rw [← hk]; exact hzr k)
    (fun k hk => by rw [← hk]; exact hbt k) (fun j => hli B ((hS B).1 hB) j) (e B) le_rfl a ha
    (by rw [← hT]; exact hy B hB) i rfl (hlv i)

theorem exists_max_valuation_coeff (g : ι → F) (hg : g ≠ 0) :
    ∃ i0, g i0 ≠ 0 ∧ ∀ i, A.valuation (g i / g i0) ≤ 1 := by
  have hne : (Finset.univ.filter (fun i => g i ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hg (funext fun i => by simpa using h (Finset.mem_univ i))
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ (fun i => A.valuation (g i)) hne
  refine ⟨i0, (Finset.mem_filter.mp hi0).2, fun i => ?_⟩
  have hv0 : A.valuation (g i0) ≠ 0 := by
    rw [ne_eq, Valuation.zero_iff]; exact (Finset.mem_filter.mp hi0).2
  rw [map_div₀]
  by_cases hgi : g i = 0
  · rw [hgi, map_zero, zero_div]; exact zero_le
  · exact div_le_one_of_le₀ (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩)) zero_le

theorem adaptedFamily_linearIndependent (ht0 : t ≠ 0) (htu : ∀ y : F, A.valuation y < 1 → A.valuation y ≤ A.valuation t)
    (H : IsAdaptedValuationFamily A t S e pi rg lv z bt) : LinearIndependent F z := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  have hg0 : g ≠ 0 := fun h => hne (fun i => by rw [h]; rfl)
  obtain ⟨i0, hi0, hle⟩ := exists_max_valuation_coeff (A := A) g hg0
  have hU := adaptedFamily_coeff_valuation_lt_one ht0 htu H (fun i => g i / g i0) (fun i => A.mem_of_valuation_le_one _ (hle i))
    (fun B hB => by
      have : ∑ i, algebraMap F L (g i / g i0) * z i = (algebraMap F L (g i0))⁻¹ * ∑ i, g i • z i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_div₀, Algebra.smul_def]; ring
      rw [this, hg, mul_zero, map_zero]; exact zero_le) i0
  rw [div_self hi0, map_one] at hU
  exact lt_irrefl _ hU

theorem adaptedFamily_coord_mem (ht0 : t ≠ 0) (htu : ∀ y : F, A.valuation y < 1 → A.valuation y ≤ A.valuation t)
    (H : IsAdaptedValuationFamily A t S e pi rg lv z bt) (y : L) (hy : ∀ B ∈ S, y ∈ B) (g : ι → F)
    (hyg : y = ∑ i, g i • z i) : ∀ i, g i ∈ A := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨i1, hi1⟩ := hcon
  have hg0 : g ≠ 0 := fun h => hi1 (by rw [h]; exact A.zero_mem)
  obtain ⟨i0, hi0, hle⟩ := exists_max_valuation_coeff (A := A) g hg0
  have norms_le_uniformBound : 1 < A.valuation (g i0) := by
    have h1 : 1 < A.valuation (g i1) := by rw [← not_le, A.valuation_le_one_iff]; exact hi1
    have h2 := hle i1
    rw [map_div₀] at h2
    have hv0 : A.valuation (g i0) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact hi0
    exact lt_of_lt_of_le h1 ((div_le_one₀ (zero_lt_iff.2 hv0)).mp h2)
  have hinv : A.valuation (g i0)⁻¹ < 1 := (Valuation.one_lt_val_iff _ hi0).mp norms_le_uniformBound
  have hq : (g i0)⁻¹ / t ∈ A := A.mem_of_valuation_le_one _ (by
    rw [map_div₀]; exact div_le_one_of_le₀ (htu _ hinv) zero_le)
  have hU := adaptedFamily_coeff_valuation_lt_one ht0 htu H (fun i => g i / g i0) (fun i => A.mem_of_valuation_le_one _ (hle i))
    (fun B hB => by
      have hS := H.1
      have hqB : algebraMap F L ((g i0)⁻¹ / t) ∈ B := by
        have : (g i0)⁻¹ / t ∈ B.comap (algebraMap F L) := by rw [(hS B).1 hB]; exact hq
        exact this
      have : ∑ i, algebraMap F L (g i / g i0) * z i =
          algebraMap F L t * (algebraMap F L ((g i0)⁻¹ / t) * y) := by
        rw [hyg, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hT0 : algebraMap F L t ≠ 0 := (map_ne_zero _).mpr ht0
        rw [Algebra.smul_def, map_div₀, map_div₀, map_inv₀]
        field_simp
      rw [this, map_mul]
      calc B.valuation (algebraMap F L t) * B.valuation (algebraMap F L ((g i0)⁻¹ / t) * y)
          ≤ B.valuation (algebraMap F L t) * 1 :=
            mul_le_mul' le_rfl ((B.valuation_le_one_iff _).2 (B.mul_mem _ _ hqB (hy B hB)))
        _ = B.valuation (algebraMap F L t) := mul_one _) i0
  rw [div_self hi0, map_one] at hU
  exact lt_irrefl _ hU

end
