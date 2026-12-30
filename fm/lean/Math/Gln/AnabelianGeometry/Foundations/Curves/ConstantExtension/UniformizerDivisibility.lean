import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.GeneratedRing

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open Polynomial

variable (k : Type) {K F : Type} [Field k] [Field K] [Algebra k K] [Field F]
  [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
  (h1 : ∀ a : k, ι (algebraMap k K a) = algebraMap (AlgebraicClosure k) F (algebraMap k _ a))
  (v : ValuationSubring K) (t θ : K) (V : B.HPlace (AlgebraicClosure k) F)

omit [Algebra k K] in
theorem mem_place_of_mem_constantExtValuationAlgebra (hV : V.1.comap ι = v) (a : F) (ha : a ∈ ConstantExtValuationAlgebra k ι v) : a ∈ V.1 := by
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨c, hc, rfl⟩ := hz
    have : c ∈ V.1.comap ι := by rw [hV]; exact hc
    exact this
  | algebraMap a => exact V.2.1 a
  | add x y _ _ hx hy => exact V.1.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact V.1.mul_mem _ _ hx hy

omit [Algebra k K] in
theorem valuation_map_lt_one_iff_of_comap_eq₄ (hV : V.1.comap ι = v) (x : K) :
    V.1.valuation (ι x) < 1 ↔ v.valuation x < 1 := by
  have := valuation_comap_lt_iff₂ ι V.1 x 1
  rw [hV, map_one, map_one, map_one] at this
  exact this.symm

omit [Algebra k K] in
theorem valuation_aeval_sub_eval_lt_one (hV : V.1.comap ι = v) (hθv : θ ∈ v) (r : AlgebraicClosure k)
    (hr : V.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1)
    (G : Polynomial (AlgebraicClosure k)) :
    V.1.valuation (aeval (ι θ) G - algebraMap (AlgebraicClosure k) F (G.eval r)) < 1 := by
  have hroot : IsRoot (G - C (G.eval r)) r := by simp [IsRoot]
  obtain ⟨H, hH⟩ := Polynomial.dvd_iff_isRoot.2 hroot
  have e : aeval (ι θ) G - algebraMap (AlgebraicClosure k) F (G.eval r) =
      (ι θ - algebraMap (AlgebraicClosure k) F r) * aeval (ι θ) H := by
    have := congrArg (aeval (ι θ)) hH
    simpa [map_sub, map_mul, aeval_C, aeval_X] using this
  rw [e, map_mul]
  have hH1 : V.1.valuation (aeval (ι θ) H) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (mem_place_of_mem_constantExtValuationAlgebra k ι v V hV _ (aeval_mem_constantExtValuationAlgebra k ι v θ hθv H))
  exact mul_lt_one_of_lt_of_le hr hH1

include h1 in
theorem mem_roots_of_valuation_sub_lt_one (hV : V.1.comap ι = v) (hθv : θ ∈ v) (P : Polynomial k) (hPm : P.Monic)
    (hP : v.valuation (aeval θ P) < 1) (r : AlgebraicClosure k)
    (hr : V.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1) :
    r ∈ (P.map (algebraMap k (AlgebraicClosure k))).roots := by
  rw [mem_roots (hPm.map _).ne_zero]
  apply ChebotarevPoleDivisor.const_lt V
  have h2 := valuation_aeval_sub_eval_lt_one k ι v θ V hV hθv r hr (P.map (algebraMap k _))
  rw [aeval_map_algebraicClosure_eq_map_aeval k ι h1 θ P] at h2
  have h3 : V.1.valuation (ι (aeval θ P)) < 1 := (valuation_map_lt_one_iff_of_comap_eq₄ k ι v V hV _).2 hP
  have e : algebraMap (AlgebraicClosure k) F ((P.map (algebraMap k _)).eval r) =
      ι (aeval θ P) - (ι (aeval θ P) -
        algebraMap (AlgebraicClosure k) F ((P.map (algebraMap k _)).eval r)) := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 h2)


omit [Algebra k K] in
theorem place_valuation_const_eq_one₇ (c : AlgebraicClosure k) (hc : c ≠ 0) :
    V.1.valuation (algebraMap (AlgebraicClosure k) F c) = 1 := by
  have h := V.2.1 c
  have h' := V.2.1 c⁻¹
  rw [← ValuationSubring.valuation_le_one_iff] at h h'
  have hm : V.1.valuation (algebraMap (AlgebraicClosure k) F c) *
      V.1.valuation (algebraMap (AlgebraicClosure k) F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h ?_
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_one_of_lt_of_le hlt h'
  rw [hm] at this
  exact lt_irrefl _ this

omit [Algebra k K] in
theorem valuation_aeval_lagrangeRootFactor_eq_one (hV : V.1.comap ι = v) (hθv : θ ∈ v) (P : Polynomial k)
    (hPs : P.Separable) (r : AlgebraicClosure k)
    (hr : V.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1) :
    V.1.valuation (aeval (ι θ) (LagrangeRootFactor k P r)) = 1 := by
  have hc := lagrangeRootFactor_ne k P hPs r
  have hcV := place_valuation_const_eq_one₇ k V _ hc
  have h2 := valuation_aeval_sub_eval_lt_one k ι v θ V hV hθv r hr (LagrangeRootFactor k P r)
  rw [← hcV] at h2 ⊢
  exact Valuation.map_eq_of_sub_lt _ h2

include h1 in
theorem lagrangeRootFactor_mul_eq_uniformizer_mul_key (hV : V.1.comap ι = v) (htv : t ∈ v) (ht : v.valuation t < 1)
    (hdiv : ∀ y : K, v.valuation y < 1 → ∃ b ∈ v, y = t * b)
    (hθv : θ ∈ v) (hθ : ∀ c ∈ v, ∃ G : Polynomial k, v.valuation (c - aeval θ G) < 1)
    (P : Polynomial k) (hPm : P.Monic) (hP : v.valuation (aeval θ P) < 1) (r : AlgebraicClosure k)
    (hr : V.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1)
    (a : F) (ha : a ∈ ConstantExtValuationAlgebra k ι v) (hlt : V.1.valuation a < 1) :
    ∃ a' ∈ ConstantExtValuationAlgebra k ι v, aeval (ι θ) (LagrangeRootFactor k P r) * a = ι t * a' := by
  obtain ⟨G, a'', ha'', e⟩ := exists_eq_aeval_add_uniformizer_mul k ι h1 v t θ htv hdiv hθv hθ a ha
  have htV : V.1.valuation (ι t) < 1 := (valuation_map_lt_one_iff_of_comap_eq₄ k ι v V hV t).2 ht
  have ha''V : V.1.valuation a'' ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (mem_place_of_mem_constantExtValuationAlgebra k ι v V hV _ ha'')
  have hG : V.1.valuation (aeval (ι θ) G) < 1 := by
    have e1 : aeval (ι θ) G = a - ι t * a'' := by rw [e]; ring
    rw [e1]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt hlt (by rw [map_mul]; exact mul_lt_one_of_lt_of_le htV ha''V))
  have hGr : G.eval r = 0 := by
    apply ChebotarevPoleDivisor.const_lt V
    have h2 := valuation_aeval_sub_eval_lt_one k ι v θ V hV hθv r hr G
    have e2 : algebraMap (AlgebraicClosure k) F (G.eval r) =
        aeval (ι θ) G - (aeval (ι θ) G - algebraMap (AlgebraicClosure k) F (G.eval r)) := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hG h2)
  have hroot := mem_roots_of_valuation_sub_lt_one k ι h1 v θ V hV hθv P hPm hP r hr
  obtain ⟨H, hH⟩ := map_dvd_lagrangeRootFactor_mul k P hPm r hroot G hGr
  obtain ⟨b, hb, hb'⟩ := hdiv _ hP
  refine ⟨ι b * aeval (ι θ) H + aeval (ι θ) (LagrangeRootFactor k P r) * a'', ?_, ?_⟩
  · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (map_mem_constantExtValuationAlgebra k ι v b hb)
      (aeval_mem_constantExtValuationAlgebra k ι v θ hθv H))
      (Subalgebra.mul_mem _ (aeval_mem_constantExtValuationAlgebra k ι v θ hθv _) ha'')
  · have e2 : aeval (ι θ) (LagrangeRootFactor k P r) * aeval (ι θ) G = ι t * (ι b * aeval (ι θ) H) := by
      rw [← map_mul, hH, map_mul, aeval_map_algebraicClosure_eq_map_aeval k ι h1 θ P, hb', map_mul]; ring
    rw [e, mul_add, e2]; ring

end ConstantBaseChange
end G
end PadicSections
