import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ValueGroup

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem GrdNineCDivV2_term {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (z : L) (W : ValuationSubring L) (hW : GrdGauss O z W) (y : L)
    (c : IntermediateField.adjoin k₁ ({z} : Set L)) (k : ℕ) :
    ∃ e : k₁, W.valuation (c • y ^ k) = W.valuation (algebraMap k₁ L e) * W.valuation y ^ k := by
  obtain ⟨e, he⟩ := GrdNineCDivVal_field O z W hW (c : L) c.2
  refine ⟨e, ?_⟩
  rw [Algebra.smul_def, map_mul, map_pow, IntermediateField.algebraMap_apply, he]

theorem GrdNineCDivV2_holds {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] [IsAlgClosed k₁]
    (O : ValuationSubring k₁) (z : L) (W : ValuationSubring L) (hW : GrdGauss O z W)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k₁ ({z} : Set L)) L) (y : L)
    (hy : y ≠ 0) : ∃ β : k₁, W.valuation y = W.valuation (algebraMap k₁ L β) := by
  classical
  set K := IntermediateField.adjoin k₁ ({z} : Set L)
  have hint : IsIntegral K y := (Algebra.IsSeparable.isSeparable K y).isIntegral
  set f := minpoly K y
  have hmon : f.Monic := minpoly.monic hint
  have hf0 : aeval y f = 0 := minpoly.aeval K y
  rw [aeval_eq_sum_range] at hf0
  set n := f.natDegree
  set T : ℕ → W.ValueGroup := fun k => W.valuation (f.coeff k • y ^ k)
  have hyv : W.valuation y ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hy
  obtain ⟨k0, hk0, hmax⟩ := (Finset.range (n + 1)).exists_max_image T
    ⟨n, Finset.self_mem_range_succ n⟩
  have hTn : T n ≠ 0 := by
    simp only [T]
    rw [show f.coeff n = 1 from hmon.coeff_natDegree, one_smul, map_pow]
    exact pow_ne_zero _ hyv
  have hT0 : T k0 ≠ 0 := by
    intro h0
    have := hmax n (Finset.self_mem_range_succ n)
    rw [h0] at this
    exact hTn (le_antisymm this zero_le)
  have hex : ∃ k1 ∈ Finset.range (n + 1), k1 ≠ k0 ∧ T k1 = T k0 := by
    by_contra hne
    push Not at hne
    have hlt : ∀ k ∈ (Finset.range (n + 1)).erase k0, T k < T k0 := fun k hk =>
      lt_of_le_of_ne (hmax k (Finset.mem_of_mem_erase hk))
        (hne k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
    have hs := Valuation.map_sum_lt W.valuation hT0 hlt
    rw [← Finset.add_sum_erase _ _ hk0] at hf0
    have := Valuation.map_add_eq_of_lt_left W.valuation hs
    rw [hf0, map_zero] at this
    exact hT0 this.symm
  obtain ⟨k1, -, hne, heq⟩ := hex
  obtain ⟨e0, he0⟩ := GrdNineCDivV2_term O z W hW y (f.coeff k0) k0
  obtain ⟨e1, he1⟩ := GrdNineCDivV2_term O z W hW y (f.coeff k1) k1
  have hT0' := hT0
  have hT1 : T k1 ≠ 0 := heq ▸ hT0
  simp only [T] at heq hT0' hT1
  rw [he0] at heq hT0'
  rw [he1] at heq hT1
  have hnz : ∀ e : k₁, W.valuation (algebraMap k₁ L e) * W.valuation y ^ k0 ≠ 0 ∨
      W.valuation (algebraMap k₁ L e) * W.valuation y ^ k1 ≠ 0 → e ≠ 0 := by
    rintro e h rfl
    simp at h
  rcases lt_or_gt_of_ne hne with h | h
  · exact GrdNineCDivVal_root W _ e1 e0 (hnz e0 (.inl hT0')) k1 k0 h heq hyv
  · exact GrdNineCDivVal_root W _ e0 e1 (hnz e1 (.inr hT1)) k0 k1 h heq.symm hyv

end G
end PadicSections
