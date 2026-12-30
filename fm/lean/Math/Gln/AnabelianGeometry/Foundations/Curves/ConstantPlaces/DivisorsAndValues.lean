import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPlaces.Places
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.UniquePlace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V PadicSections.G.UnramifiedGaloisCover PadicSections.G.FrobeniusTraceConstantExtension

theorem valuationSubring_valuation_eq_one_of_inv_mem {F : Type} [Field F] (V : ValuationSubring F) {x : F} (hx : x ≠ 0)
    (h1 : x ∈ V) (h2 : x⁻¹ ∈ V) : V.valuation x = 1 := by
  have a1 := (V.valuation_le_one_iff x).2 h1
  have a2 := (V.valuation_le_one_iff x⁻¹).2 h2
  rw [map_inv₀] at a2
  have h0 : V.valuation x ≠ 0 := by simpa using hx
  exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 a2)

section
variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
  [Algebra k Om] [IsScalarTower k K Om] [Field F] [Algebra Om F] [Algebra K F]

theorem valuation_algebraMap_lt_one_of_comap_eq₃ (W : HPlace Om F) (P : HPlace k K)
    (hW : W.1.comap (algebraMap K F) = P.1) {x : K} (hx : P.1.valuation x < 1) :
    W.1.valuation (algebraMap K F x) < 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  have hF0 : algebraMap K F x ≠ 0 := (map_ne_zero _).2 h0
  rw [valuation_lt_one_iff_inv_notMem₄ _ _ h0] at hx
  rw [valuation_lt_one_iff_inv_notMem₄ _ _ hF0, ← map_inv₀]
  intro h
  apply hx
  rw [← hW, ValuationSubring.mem_comap]; exact h

theorem isUnif_algebraMap_of_comap_eq (hB : IsBaseChangeFunctionField k K Om F) (P : HPlace k K) (W : HPlace Om F)
    (hW : W.1.comap (algebraMap K F) = P.1) {t : K} (ht : IsUnif P t) :
    IsUnif W (algebraMap K F t) := by
  have : IsAlgClosed k := hB.1
  have : IsAlgClosed Om := hB.2.2.1
  have hF := isFunField_of_isBaseChangeFunctionField hB
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := CBaseT_base k K hB.2.1
  have hkc := hB.2.2.2.2.1
  have hgen := hB.2.2.2.2.2.2
  have ht0 : algebraMap K F t ≠ 0 := (map_ne_zero _).2 (fun h => Voc_unif_ne_zero P ht (by rw [h, map_zero]))
  have h0s : (0 : F) ∈ Submodule.span Om ((algebraMap K F) '' (P.1 : Set K)) :=
    Submodule.zero_mem _
  refine ⟨?_, fun a ha => ?_⟩
  · rw [valuation_lt_one_iff_inv_notMem₄ _ _ ht0]
    intro hmem
    have hx : (algebraMap K F t)⁻¹ * (algebraMap K F t ^ 1 * (algebraMap Om F 1 +
        algebraMap K F t * 0)) = algebraMap K F t ^ 0 * (algebraMap Om F 1 +
        algebraMap K F t * 0) := by
      field_simp
    have := (mem_place_iff_le_of_factorisation P ht W hW h0s h0s one_ne_zero one_ne_zero _ hx).1 hmem
    omega
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]; exact zero_le
  obtain ⟨r, s, hr, hs, hs0, rfl⟩ := exists_eq_div_of_span_place hB.2.1 P ht hgen a
  have hr0 : r ≠ 0 := fun h => ha0 (by rw [h, zero_div])
  obtain ⟨n, c, u', hu', hc, er⟩ := hasUniformizerFactorisation_of_mem_span hkc P (hdeg P) ht W hW hF hr hr0
  obtain ⟨m, c', w', hw', hc', es⟩ := hasUniformizerFactorisation_of_mem_span hkc P (hdeg P) ht W hW hF hs hs0
  have hinv : (r / s)⁻¹ * (algebraMap K F t ^ n * (algebraMap Om F c + algebraMap K F t * u')) =
      algebraMap K F t ^ m * (algebraMap Om F c' + algebraMap K F t * w') := by
    rw [← er, ← es]; field_simp
  have hmn : m < n := by
    have h1 := (mem_place_iff_le_of_factorisation P ht W hW hw' hu' hc' hc _ hinv)
    rw [valuation_lt_one_iff_inv_notMem₄ _ _ ha0] at ha
    by_contra hh
    exact ha (h1.2 (by omega))
  have hdiv : r / s / algebraMap K F t * (algebraMap K F t ^ (m + 1) * (algebraMap Om F c' +
      algebraMap K F t * w')) = algebraMap K F t ^ n * (algebraMap Om F c + algebraMap K F t * u') := by
    have e1 : algebraMap K F t ^ (m + 1) * (algebraMap Om F c' + algebraMap K F t * w') =
        algebraMap K F t * s := by rw [es]; ring
    rw [e1, ← er]; field_simp
  rw [valuation_le_iff_div_mem₂ _ _ _ ht0]
  exact (mem_place_iff_le_of_factorisation P ht W hW hu' hw' hc hc' _ hdiv).2 (by omega)
end


section
variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
  [Algebra k Om] [IsScalarTower k K Om] [Field F] [Algebra Om F] [Algebra K F]

theorem isDivOf_algebraMap_conDiv (hB : IsBaseChangeFunctionField k K Om F) (cP : HPlace k K → HPlace Om F)
    (hcP : ∀ P, (cP P).1.comap (algebraMap K F) = P.1) {f : K} {D : HDiv k K} (hf : f ≠ 0)
    (hD : IsDivOf k K f D) : IsDivOf Om F (algebraMap K F f) (conDiv cP D) := by
  classical
  have : IsAlgClosed k := hB.1
  have hinj := constantPlace_injective cP hcP
  obtain ⟨-, hU, -, -, -, -, -⟩ := CBaseT_base k K hB.2.1
  intro W τ hτ
  have hfF : algebraMap K F f ≠ 0 := (map_ne_zero _).2 hf
  by_cases hR : W.1.comap (algebraMap K F) = ⊤
  · have hnot : W ∉ Set.range cP := by
      rintro ⟨P, rfl⟩; exact P.2.2 (by rw [← hcP P]; exact hR)
    have h0 : conDiv cP D W = 0 := Finsupp.mapDomain_of_notMem_range _ _ hnot
    rw [h0, zpow_zero]
    refine valuationSubring_valuation_eq_one_of_inv_mem W.1 hfF ?_ ?_
    · have h1 : f ∈ W.1.comap (algebraMap K F) := by rw [hR]; trivial
      exact ValuationSubring.mem_comap.1 h1
    · have h1 : f⁻¹ ∈ W.1.comap (algebraMap K F) := by rw [hR]; trivial
      rw [← map_inv₀]; exact ValuationSubring.mem_comap.1 h1
  · let P : HPlace k K := ⟨W.1.comap (algebraMap K F), fun c => by
        rw [ValuationSubring.mem_comap, ← hB.2.2.2.2.1 c]; exact W.2.1 _, hR⟩
    have hWP : W = cP P := funField_place_over_unique k K Om F hB (isFunField_of_isBaseChangeFunctionField hB) P W (cP P) rfl (hcP P)
    obtain ⟨t, ht⟩ := hU P
    have htW := isUnif_algebraMap_of_comap_eq hB P W rfl ht
    have hval : W.1.valuation τ = W.1.valuation (algebraMap K F t) :=
      le_antisymm (htW.2 τ hτ.1) (hτ.2 _ htW.1)
    have hcoef : conDiv cP D W = D P := by
      rw [hWP]; exact Finsupp.mapDomain_apply_of_injective hinj D P
    rw [hcoef, hval]
    have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero P ht (by rw [h, map_zero])
    have hvu : P.1.valuation (f * t ^ (-(D P))) = 1 := by
      rw [map_mul, map_zpow₀, hD P t ht, ← zpow_add₀ (Voc_unif_ne_zero P ht), add_neg_cancel,
        zpow_zero]
    have hu0 : f * t ^ (-(D P)) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ ht0)
    have hu1 : algebraMap K F (f * t ^ (-(D P))) ∈ W.1 :=
      ValuationSubring.mem_comap.1 ((P.1.valuation_le_one_iff _).1 hvu.le)
    have hu2 : (algebraMap K F (f * t ^ (-(D P))))⁻¹ ∈ W.1 := by
      have h1 : (f * t ^ (-(D P)))⁻¹ ∈ P.1 :=
        (P.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hvu, inv_one])
      rw [← map_inv₀]; exact ValuationSubring.mem_comap.1 h1
    have hWu := valuationSubring_valuation_eq_one_of_inv_mem W.1 ((map_ne_zero _).2 hu0) hu1 hu2
    have hfu : f = f * t ^ (-(D P)) * t ^ (D P) := by
      rw [mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, mul_one]
    conv_lhs => rw [hfu]
    rw [map_mul, map_mul, hWu, one_mul, map_zpow₀, map_zpow₀]

theorem divisor_eval_algebraMap_conDiv (hB : IsBaseChangeFunctionField k K Om F) (cP : HPlace k K → HPlace Om F)
    (hcP : ∀ P, (cP P).1.comap (algebraMap K F) = P.1) {f : K} {D : HDiv k K} {z : k}
    (h : IsValueOnDivisor f D z) :
    IsValueOnDivisor (algebraMap K F f) (conDiv cP D) (algebraMap K Om (algebraMap k K z)) := by
  classical
  have hinj := constantPlace_injective cP hcP
  obtain ⟨c, hc, rfl⟩ := h
  let c' : HPlace Om F → Om := fun W =>
    if hW : ∃ P, cP P = W then algebraMap k Om (c hW.choose) else 1
  have hc' : ∀ P, c' (cP P) = algebraMap k Om (c P) := by
    intro P
    have hW : ∃ P', cP P' = cP P := ⟨P, rfl⟩
    change (if hW : ∃ P', cP P' = cP P then algebraMap k Om (c hW.choose) else 1) = _
    rw [dif_pos hW, hinj hW.choose_spec]
  refine ⟨c', fun W hW => ?_, ?_⟩
  · have hsupp : W ∈ Finset.image cP D.support := by
      rwa [conDiv, Finsupp.mapDomain.addMonoidHom_apply,
        Finsupp.mapDomain_support_of_injective hinj] at hW
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hsupp
    obtain ⟨h1, h2⟩ := hc P hP
    rw [hc' P]
    refine ⟨?_, (map_ne_zero _).2 h2⟩
    unfold IsValueAtPlace at h1 ⊢
    rw [hB.2.2.2.2.1, ← map_sub]
    exact valuation_algebraMap_lt_one_of_comap_eq₃ (cP P) P (hcP P) h1
  · rw [conDiv, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.prod_mapDomain_index_inj hinj]
    simp only [hc']
    rw [← IsScalarTower.algebraMap_apply, map_finsuppProd]
    simp only [map_zpow₀]
end

end G
end PadicSections
