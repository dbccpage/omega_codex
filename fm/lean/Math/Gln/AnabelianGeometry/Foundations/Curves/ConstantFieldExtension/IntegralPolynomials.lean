import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SeparatingStatements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Residues
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.IntegralRoots
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem isIntegral_adjoin_of_forall_valuationSubring {K L : Type} [Field K] [Field L] [Algebra K L] (u a : L)
    (h : ∀ V : ValuationSubring L, (∀ c : K, algebraMap K L c ∈ V) → u ∈ V → a ∈ V) :
    IsIntegral (Algebra.adjoin K ({u} : Set L)) a := by
  set T : Set L := Set.range (algebraMap K L) ∪ {u}
  have h1 : IsIntegral (Subring.closure T) a := by
    refine isIntegral_closure_iff_forall_valuationSubring.2 fun V hV => h V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
  have hle : Subring.closure T ≤ (Algebra.adjoin K ({u} : Set L)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨c, rfl⟩ | h)
    · exact Subalgebra.algebraMap_mem _ c
    · rw [Set.mem_singleton_iff] at h
      exact Algebra.subset_adjoin (h ▸ rfl)
  refine isIntegral_of_range_algebraMap_subset ?_ h1
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨x.1, hle x.2⟩, rfl⟩

theorem poleClearingMultiplier_holds : PoleClearingMultiplier := by
  intro κ F K L _ _ _ _ _ _ _ _ hκ hK hF hL hc s hs g hg
  by_cases hg0 : g = 0
  · exact ⟨1, one_ne_zero, by rw [hg0, mul_zero]; exact isIntegral_zero⟩
  have hB := PadicSections.V.CBaseT_base K L hL
  obtain ⟨D, hD⟩ := hB.2.2.1 g hg0
  set fs := algebraMap F L s
  have ex : ∀ W' : HPlace K L, (1 < W'.1.valuation g ∧ fs ∈ W'.1) →
      ∃ c : κ, W'.1.valuation (algebraMap F L (s - algebraMap κ F c)) < 1 := by
    rintro W' ⟨h1, h2⟩
    obtain ⟨W, hW⟩ := hg W' h1
    have hsW : s ∈ W.1 := by rw [← hW]; exact h2
    obtain ⟨c, hcW⟩ := exists_constant_valuation_sub_lt_one₂ hF W hsW
    refine ⟨c, ?_⟩
    have h3 := (valuation_le_iff_of_comap_eq₃ hW 1 (s - algebraMap κ F c)).not
    rw [map_one, map_one, not_le, not_le] at h3
    exact h3.1 hcW
  choose! c hcv using ex
  let N : HPlace K L → ℕ := fun W' => if 1 < W'.1.valuation g ∧ fs ∈ W'.1 then (-D W').toNat else 0
  refine ⟨∏ W' ∈ D.support, (s - algebraMap κ F (c W')) ^ N W', ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun W' _ => pow_ne_zero _ (sub_ne_zero.2 fun h => hs ?_)
    rw [h]
    exact isAlgebraic_algebraMap _
  refine isIntegral_adjoin_of_forall_valuationSubring fs _ fun V hK' hsV => ?_
  by_cases hV : V = ⊤
  · rw [hV]; exact ValuationSubring.mem_top _
  let W' : HPlace K L := ⟨V, hK', hV⟩
  have hfac : ∀ X : HPlace K L, algebraMap F L ((s - algebraMap κ F (c X)) ^ N X) ∈ V := fun X => by
    rw [map_pow, map_sub, hc]
    exact V.pow_mem (V.sub_mem hsV (hK' _)) _
  by_cases hgV : g ∈ V
  · rw [map_prod]
    exact V.mul_mem _ _ (V.prod_mem fun X _ => hfac X) hgV
  have hgt : 1 < W'.1.valuation g := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hgV
  obtain ⟨t, ht⟩ := hB.2.1 W'
  have hDv := hD W' t ht
  have hneg : D W' < 0 := by
    by_contra h0
    push Not at h0
    rw [hDv] at hgt
    lift D W' to ℕ using h0 with d
    rw [zpow_natCast] at hgt
    exact absurd (pow_le_one' ht.1.le d) (not_le.2 hgt)
  have hmem : W' ∈ D.support := Finsupp.mem_support_iff.2 hneg.ne
  have ht0 : W'.1.valuation t ≠ 0 := by
    intro h0
    rw [hDv, h0, zero_zpow _ hneg.ne] at hgt
    exact not_lt.2 zero_le hgt
  have hP : 1 < W'.1.valuation g ∧ fs ∈ W'.1 := ⟨hgt, hsV⟩
  have hN : (N W' : ℤ) = -D W' := by
    simp only [N, if_pos hP]
    omega
  rw [← ValuationSubring.valuation_le_one_iff, map_prod, ← Finset.mul_prod_erase _ _ hmem, map_mul, map_mul]
  have hr : W'.1.valuation (∏ X ∈ D.support.erase W', algebraMap F L ((s - algebraMap κ F (c X)) ^ N X)) ≤ 1 :=
    (V.valuation_le_one_iff _).2 (V.prod_mem fun X _ => hfac X)
  have hf : W'.1.valuation (algebraMap F L ((s - algebraMap κ F (c W')) ^ N W')) ≤ W'.1.valuation t ^ N W' := by
    rw [map_pow, map_pow]
    exact pow_le_pow_left₀ zero_le (ht.2 _ (hcv W' hP)) _
  calc W'.1.valuation (algebraMap F L ((s - algebraMap κ F (c W')) ^ N W')) *
        W'.1.valuation (∏ X ∈ D.support.erase W', algebraMap F L ((s - algebraMap κ F (c X)) ^ N X)) *
        W'.1.valuation g
      ≤ W'.1.valuation t ^ N W' * 1 * W'.1.valuation g := by gcongr
    _ = 1 := by
      rw [mul_one, hDv, ← zpow_natCast, ← zpow_add₀ ht0, hN, neg_add_cancel, zpow_zero]
end PadicSections.G.LocalCurveModels
