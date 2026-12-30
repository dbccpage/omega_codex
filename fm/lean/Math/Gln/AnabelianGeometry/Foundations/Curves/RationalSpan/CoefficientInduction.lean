import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Constants

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem expansion_coeff_mem_of_higher_coeff_mem (L : IntermediateField K Ω) (V : C.CurvePlace₂) (t f : C.F) (a : ℤ → Ω) (M : ℤ)
    (hV : C.IsRationalPointOver L V) (ht : t ∈ C.FunctionSubfieldOver L) (hu : B.IsUnif V t) (hf : f ∈ C.FunctionSubfieldOver L)
    (hz : ∀ i, M < i → a i = 0)
    (hE : ∀ N : ℕ, V.1.valuation (f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M,
      algebraMap Ω C.F (a i) * t ^ (-i)) ≤ V.1.valuation t ^ ((N : ℤ) + 1))
    (k : ℤ) (hk : ∀ i, k < i → a i ∈ L) : a k ∈ L := by
  rcases lt_or_ge M k with hMk | hkM
  · rw [hz k hMk]; exact L.zero_mem
  have ht0 : t ≠ 0 := by
    intro h0
    have := B.Voc_unif_ne_zero V hu
    rw [h0, map_zero] at this
    exact this rfl
  have hvt0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V hu
  have hvt1 : V.1.valuation t ≤ 1 := le_of_lt hu.1
  have hvtpos : 0 < V.1.valuation t := zero_lt_iff.2 hvt0
  set N : ℕ := (1 - k).toNat with hNdef
  have hN : 1 - k ≤ (N : ℤ) := Int.self_le_toNat _
  set s := Finset.Icc (-(N : ℤ)) M with hs
  have hks : k ∈ s := by rw [hs, Finset.mem_Icc]; omega
  set T : ℤ → C.F := fun i => algebraMap Ω C.F (a i) * t ^ (-i) with hT
  set S := ∑ i ∈ (s.erase k).filter (fun i => ¬ i < k), T i with hS
  set R := ∑ i ∈ (s.erase k).filter (fun i => i < k), T i with hR
  have hsum : ∑ i ∈ s, T i = R + S + T k := by
    rw [← Finset.add_sum_erase s T hks, hR, hS, Finset.sum_filter_add_sum_filter_not]; ring
  have hSmem : S ∈ C.FunctionSubfieldOver L := by
    refine Subfield.sum_mem _ fun i hi => ?_
    rw [Finset.mem_filter, Finset.mem_erase] at hi
    have hki : k < i := by omega
    exact Subfield.mul_mem _ (C.algebraMap_mem_functionSubfieldOver L (hk i hki)) (Subfield.zpow_mem _ ht _)
  have hRv : V.1.valuation R ≤ V.1.valuation t ^ (1 - k) := by
    refine Valuation.map_sum_le _ fun i hi => ?_
    rw [Finset.mem_filter] at hi
    rw [hT]
    simp only
    rw [map_mul, map_zpow₀]
    calc V.1.valuation (algebraMap Ω C.F (a i)) * V.1.valuation t ^ (-i)
        ≤ 1 * V.1.valuation t ^ (-i) := mul_le_mul' (C.curve_valuation_algebraMap_le_one V _) le_rfl
      _ = V.1.valuation t ^ (-i) := one_mul _
      _ ≤ V.1.valuation t ^ (1 - k) := zpow_le_zpow_right_of_le_one₀ hvtpos hvt1 (by omega)
  have hEv : V.1.valuation (f - ∑ i ∈ s, T i) ≤ V.1.valuation t ^ (1 - k) :=
    le_trans (hE N) (zpow_le_zpow_right_of_le_one₀ hvtpos hvt1 (by omega))
  set g := (f - S) * t ^ k with hg
  have hgmem : g ∈ C.FunctionSubfieldOver L :=
    Subfield.mul_mem _ (Subfield.sub_mem _ hf hSmem) (Subfield.zpow_mem _ ht _)
  have he : t ^ (-k) * t ^ k = 1 := by rw [← zpow_add₀ ht0]; simp
  have hgk : g - algebraMap Ω C.F (a k) = ((f - ∑ i ∈ s, T i) + R) * t ^ k := by
    rw [hsum, hg, hT]; simp only
    linear_combination (algebraMap Ω C.F (a k)) * he
  have hgkv : V.1.valuation (g - algebraMap Ω C.F (a k)) < 1 := by
    rw [hgk, map_mul, map_zpow₀]
    calc V.1.valuation (f - ∑ i ∈ s, T i + R) * V.1.valuation t ^ k
        ≤ V.1.valuation t ^ (1 - k) * V.1.valuation t ^ k :=
          mul_le_mul' (Valuation.map_add_le _ hEv hRv) le_rfl
      _ = V.1.valuation t := by rw [← zpow_add₀ hvt0]; simp
      _ < 1 := hu.1
  have hgV : g ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff]
    have : g = algebraMap Ω C.F (a k) + (g - algebraMap Ω C.F (a k)) := by ring
    rw [this]
    exact Valuation.map_add_le _ (C.curve_valuation_algebraMap_le_one V _) (le_of_lt hgkv)
  obtain ⟨b, hbL, hb⟩ := hV.2 g hgmem hgV
  have hab : V.1.valuation (algebraMap Ω C.F (a k - b)) < 1 := by
    have : algebraMap Ω C.F (a k - b) = (g - algebraMap Ω C.F b) - (g - algebraMap Ω C.F (a k)) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb hgkv)
  have := C.eq_zero_of_curve_valuation_algebraMap_lt_one V _ hab
  rw [sub_eq_zero] at this
  rw [this]; exact hbL

end Cv

end PadicSections.G.ThetaVarieties
