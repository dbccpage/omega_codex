import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.IntegralRoots
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem regular_of_mem_integralOverChart (M : GaussModel b F) {a : F} (ha : a ∈ IntegralOverChart b M.t) :
    M.IsIntegralOnAllComponents a ∧ ∀ P : HPlace Ω F, M.t ∈ P.1 → a ∈ P.1 := by
  have H := isIntegral_closure_iff_forall_valuationSubring.1
    (show IsIntegral (Subring.closure (insert M.t (algebraMap Ω F '' (b.O : Set Ω)))) a from ha)
  refine ⟨fun i => H (M.V i) ?_, fun P hP => H P.1 ?_⟩
  · rintro x (rfl | ⟨c, hc, rfl⟩)
    · exact coordinate_mem_valuationRing M i
    · exact (algebraMap_mem_valuationRing_iff M i).2 hc
  · rintro x (rfl | ⟨c, -, rfl⟩)
    · exact hP
    · exact P.2.1 c

theorem isIntegral_adjoin_of_forall_place_mem (M : GaussModel b F) {a : F} (hP : ∀ P : HPlace Ω F, M.t ∈ P.1 → a ∈ P.1) :
    IsIntegral (Algebra.adjoin Ω {M.t}) a := by
  have h1 : IsIntegral (Subring.closure (insert M.t (Set.range (algebraMap Ω F)))) a := by
    refine isIntegral_closure_iff_forall_valuationSubring.2 fun V hV => ?_
    by_cases htop : V = ⊤
    · rw [htop]; exact ValuationSubring.mem_top _
    · exact hP ⟨V, fun c => hV (Set.mem_insert_of_mem _ ⟨c, rfl⟩), htop⟩ (hV (Set.mem_insert _ _))
  refine isIntegral_of_range_algebraMap_subset ?_ h1
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  refine ⟨⟨x, ?_⟩, rfl⟩
  refine (Subring.closure_le (t := (Algebra.adjoin Ω {M.t}).toSubring)).2 ?_ hx
  rintro y (rfl | ⟨c, rfl⟩)
  · exact Algebra.self_mem_adjoin_singleton Ω _
  · exact Subalgebra.algebraMap_mem _ c

theorem isIntegral_gauss_ring_of_regular (M : GaussModel b F) (i0 : Fin M.n) {a : F} (hN : M.IsIntegralOnAllComponents a)
    (hP : ∀ P : HPlace Ω F, M.t ∈ P.1 → a ∈ P.1) :
    IsIntegral (Subring.closure {x : F | x ∈ Ω⟮M.t⟯ ∧ x ∈ M.V i0}) a := by
  refine isIntegral_closure_iff_forall_valuationSubring.2 fun W hW => ?_
  have htK : M.t ∈ Ω⟮M.t⟯ := mem_adjoin_simple_self Ω M.t
  have hcK : ∀ c : Ω, algebraMap Ω F c ∈ Ω⟮M.t⟯ := fun c => Ω⟮M.t⟯.algebraMap_mem c
  by_cases hΩ : ∀ c : Ω, algebraMap Ω F c ∈ W
  · by_cases htop : W = ⊤
    · rw [htop]; exact ValuationSubring.mem_top _
    · exact hP ⟨W, hΩ, htop⟩ (hW ⟨htK, coordinate_mem_valuationRing M i0⟩)
  simp only [not_forall] at hΩ
  obtain ⟨d, hd⟩ := hΩ
  have hO : ∀ c : Ω, c ∈ b.O → algebraMap Ω F c ∈ W := fun c hc =>
    hW ⟨hcK c, (algebraMap_mem_valuationRing_iff M i0).2 hc⟩
  have hGs : LiesOverGaussPoint₂ b M.t W := by
    refine ⟨fun c => ⟨fun hcW => ?_, hO c⟩, fun c hc => ?_⟩
    · by_contra hcO
      have hn : 1 < ‖b.j c‖ := lt_of_not_ge fun h => hcO ((b.ok.2.2.1 c).2 h)
      have hc0 : c ≠ 0 := by rintro rfl; norm_num at hn
      apply hd
      by_cases hd0 : d = 0
      · rw [hd0, map_zero]; exact W.zero_mem
      have hjd : 0 < ‖b.j d‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 hd0)
      have hlt : ‖b.j c⁻¹‖ < 1 := by rw [map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ hn
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hjd) hlt
      have hmem : d * c⁻¹ ^ k ∈ b.O := by
        rw [b.ok.2.2.1, map_mul, norm_mul, map_pow, norm_pow]
        calc ‖b.j d‖ * ‖b.j c⁻¹‖ ^ k ≤ ‖b.j d‖ * ‖b.j d‖⁻¹ :=
              mul_le_mul_of_nonneg_left hk.le (norm_nonneg _)
          _ = 1 := mul_inv_cancel₀ hjd.ne'
      have : algebraMap Ω F d = algebraMap Ω F (d * c⁻¹ ^ k) * algebraMap Ω F c ^ k := by
        rw [← map_pow, ← map_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hc0, one_pow, mul_one]
      rw [this]; exact W.mul_mem _ _ (hO _ hmem) (W.pow_mem hcW k)
    · have hv : (M.V i0).valuation (M.t - algebraMap Ω F c) = 1 := (Gs_t_V M i0).2 c hc
      have h0 : M.t - algebraMap Ω F c ≠ 0 := by
        intro h; rw [h, map_zero] at hv; exact zero_ne_one hv
      refine valuation_eq_one_of_inv_mem₂ (hW ⟨sub_mem htK (hcK c), ?_⟩) (hW ⟨inv_mem (sub_mem htK (hcK c)), ?_⟩) h0
      · exact ((M.V i0).valuation_le_one_iff _).1 hv.le
      · rw [← (M.V i0).valuation_le_one_iff, map_inv₀, hv, inv_one]
  obtain ⟨i, hi⟩ := (M.ff.2.2.2 W).1 hGs
  rw [← hi]; exact hN i

theorem aeval_mem_closure_of_mem_prolongation (M : GaussModel b F) (i : Fin M.n) (q : Polynomial Ω) (h : aeval M.t q ∈ M.V i) :
    aeval M.t q ∈ Subring.closure (insert M.t (algebraMap Ω F '' (b.O : Set Ω))) := by
  have hcoef : ∀ k, q.coeff k ∈ b.O := by
    by_cases hq0 : q = 0
    · intro k; rw [hq0, coeff_zero]; exact b.O.zero_mem
    obtain ⟨c, -, p', hp', hq⟩ := exists_eq_C_mul_map_reduction_ne_zero₂ b q hq0
    have hv : (M.V i).valuation (aeval M.t q) = (M.V i).valuation (algebraMap Ω F c) := by
      rw [hq, map_mul, aeval_C, map_mul, ← polynomialEvalValuationRing_coe M i p', polynomialEvalValuationRing_unit M i hp', mul_one]
    have hcO : c ∈ b.O := (algebraMap_mem_valuationRing_iff M i).1
      (((M.V i).valuation_le_one_iff _).1 (hv ▸ ((M.V i).valuation_le_one_iff _).2 h))
    intro k; rw [hq, coeff_C_mul, coeff_map]; exact b.O.mul_mem _ _ hcO (p'.coeff k).2
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun k _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨_, hcoef k, rfl⟩))
    (Subring.pow_mem _ (Subring.subset_closure (Set.mem_insert _ _)) _)

end
end PadicSections.G.LocalCurveModels
