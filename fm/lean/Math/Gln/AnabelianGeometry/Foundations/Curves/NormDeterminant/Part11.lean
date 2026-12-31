import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.LowDegreeIntegrality
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.PoleCancellation
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.PositiveOrder
import Gln.AnabelianGeometry.Foundations.Valuations.TraceAtPlace.Integrality
import Gln.AnabelianGeometry.Foundations.Valuations.TraceAtPlace.MultiplicationMatrices
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem det_coeff_mem_valuationSubring (hT : RationalPlaceBelowZero) {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (a : K) (hta : Transcendental ka a) (D : B.HDiv ka K)
    (hD : B.IsDivOf ka K (a - algebraMap ka K 1) D) (a₀ : B.HPlace ka K) (pi : B.HPlace ka K → K)
    (hpi : ∀ V, B.IsUnif V (pi V)) (μ s : ℕ) (hog : Og a₀ (a - 1) μ) {m : ℕ} (e : Fin m → K)
    (he : ∀ i, e i ∈ B.LSp (Finsupp.single a₀ (s : ℤ))) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (IntermediateField.adjoin ka ({a} : Set K)) K) (V : B.HPlace ka K)
    (α : Fin m →₀ ℕ) (hα : s * α.degree < μ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra (IntermediateField.adjoin ka ({a} : Set K)) Ω]
    (hsc : algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω = (algebraMap K Ω).comp (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K))
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap K Ω) = V.1) :
    algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K
      ((oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b (e i))).det.coeff α) ∈ V.1 := by
  set A := O.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω)
  have hA : A = V.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) := by
    show O.comap (algebraMap _ Ω) = _
    rw [hsc, ← hO, ValuationSubring.comap_comap]
  set t : (IntermediateField.adjoin ka ({a} : Set K)) := adjoinGenSubConst a 1
  have htK : algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K t = a - 1 := by simp [t, adjoinGenSubConst]
  have htn : t ≠ 0 := by
    intro h0
    have : a - 1 = 0 := by rw [← htK, h0, map_zero]
    exact hta ⟨Polynomial.X - 1, Polynomial.X_sub_C_ne_zero 1, by simp [sub_eq_zero.1 this]⟩
  have hka : ∀ c : ka, algebraMap ka (IntermediateField.adjoin ka ({a} : Set K)) c ∈ A := fun c => map_mem_valuationSubring_of_finite ((algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω).comp (algebraMap ka (IntermediateField.adjoin ka ({a} : Set K)))) O c
  have hpl : ∀ W : ValuationSubring K, W.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) = A → W ≠ ⊤ →
      ∃ Wp : B.HPlace ka K, Wp.1 = W := by
    intro W hW hne
    refine ⟨⟨W, fun c => ?_, hne⟩, rfl⟩
    have : algebraMap ka (IntermediateField.adjoin ka ({a} : Set K)) c ∈ W.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) := hW ▸ hka c
    rw [ValuationSubring.mem_comap] at this
    simpa using this
  have hmemK : ∀ c : (IntermediateField.adjoin ka ({a} : Set K)), algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω c ∈ O → algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K c ∈ V.1 := by
    intro c hc; rw [← hO, ValuationSubring.mem_comap]; rw [hsc] at hc; exact hc
  refine hmemK _ ?_
  by_cases hc : O.valuation (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω t) < 1
  ·
    have hμ : 0 < μ := by omega
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω t) hμ
    have hVlt : V.1.valuation (a - algebraMap ka K 1) < 1 := by
      rw [map_one, ← htK, ← hO, valuation_comap_lt_one_iff₅]; rw [hsc] at hc; exact hc
    have hDV : 0 < D V := pos_of_valuation_eq_unif_zpow_lt_one V (pi V) _ (hpi V) (D V) (hD V (pi V) (hpi V)) hVlt
    obtain ⟨-, hT1, hT2, -⟩ := hT ka K hK a hta 1 D hD V hDV
    have hun : ∀ y : (IntermediateField.adjoin ka ({a} : Set K)), algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω y ∉ O → algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω (y * t)⁻¹ ∈ O := by
      intro y hy
      have hyA : y ∉ A := hy
      have hy0 : y ≠ 0 := fun h0 => hyA (h0 ▸ A.zero_mem)
      rw [hA] at hyA
      have h1 : (V.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation y⁻¹ < 1 := by
        rw [valuation_lt_one_iff_inv_notMem₂, inv_inv]; exact fun _ => hyA
      have h2 := hT2 _ h1
      have : (y * t)⁻¹ ∈ V.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) := by
        rw [← ValuationSubring.valuation_le_one_iff, mul_inv, map_mul]
        have ht0 : (V.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation t ≠ 0 := by rwa [ne_eq, map_eq_zero]
        calc _ ≤ (V.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation t * (V.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation t⁻¹ := by gcongr
          _ = 1 := by rw [← map_mul, mul_inv_cancel₀ htn, map_one]
      rw [← hA] at this; exact this
    have hz : ∀ i, ((algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K).comp (O.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω)).subtype).IsIntegralElem
        (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K t ^ s * e i ^ μ) := by
      intro i
      refine isIntegral_of_forall_mem_valuationSubring_over A (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K t ^ s * e i ^ μ) (fun W hW => ?_)
      by_cases hne : W = ⊤
      · rw [hne]; trivial
      obtain ⟨Wp, rfl⟩ := hpl W hW hne
      rw [htK]
      by_cases h0 : Wp = a₀
      · subst h0
        exact pow_mul_pow_mem_of_mem_LSp_single Wp s μ (pi Wp) (a - 1) (e i) (hpi Wp) (hog _ (hpi Wp)) (he i)
      · have htA : t ∈ A := by
          show algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω t ∈ O
          exact (ValuationSubring.valuation_le_one_iff _ _).1 hc.le
        have htW : a - 1 ∈ Wp.1 := by
          rw [← hW] at htA; rw [← htK]; exact htA
        exact Wp.1.mul_mem _ _ (Wp.1.pow_mem htW _)
          (Wp.1.pow_mem (mem_place_of_mem_LSp_single_of_ne a₀ s pi hpi (e i) (he i) Wp h0) _)
    have key := coeff_det_leftMulMatrix_mem_of_pole_bound (K := K) (Ω := Ω) b O e t u s μ htn hu hc hun hz α hα
    exact key
  · have hz : ∀ i, ((algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K).comp (O.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω)).subtype).IsIntegralElem (e i) := by
      intro i
      refine isIntegral_of_forall_mem_valuationSubring_over A (e i) (fun W hW => ?_)
      by_cases hne : W = ⊤
      · rw [hne]; trivial
      obtain ⟨Wp, rfl⟩ := hpl W hW hne
      refine mem_place_of_mem_LSp_single_of_ne a₀ s pi hpi (e i) (he i) Wp fun h0 => hc ?_
      subst h0
      rw [← valuation_comap_lt_one_iff₅ (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω) O t, show O.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) Ω) = Wp.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) from hW.symm,
        valuation_comap_lt_one_iff₅ (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K), htK]
      have hμ : 0 < μ := by omega
      exact lt_of_le_of_lt (hog _ (hpi Wp)) (by rw [zpow_natCast]; exact pow_lt_one₀ zero_le (hpi Wp).1 (by omega))
    exact coeff_det_leftMulMatrix_mem_of_integral (K := K) (Ω := Ω) b O e hz α

theorem det_oneAddGenericMatrix_coeff_mem_place (hT : RationalPlaceBelowZero) {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (a : K) (hta : Transcendental ka a) (D : B.HDiv ka K)
    (hD : B.IsDivOf ka K (a - algebraMap ka K 1) D) (a₀ : B.HPlace ka K) (pi : B.HPlace ka K → K)
    (hpi : ∀ V, B.IsUnif V (pi V)) (μ s : ℕ) (hog : Og a₀ (a - 1) μ) {m : ℕ} (e : Fin m → K)
    (he : ∀ i, e i ∈ B.LSp (Finsupp.single a₀ (s : ℤ))) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (IntermediateField.adjoin ka ({a} : Set K)) K) (V : B.HPlace ka K)
    (α : Fin m →₀ ℕ) (hα : s * α.degree < μ) :
    algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K
      ((oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b (e i))).det.coeff α) ∈ V.1 := by
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₁₃ (E := K) (L := AlgebraicClosure K) V.1
  exact det_coeff_mem_valuationSubring hT hK a hta D hD a₀ pi hpi μ s hog e he b V α hα (IsScalarTower.algebraMap_eq _ _ _) O hO

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
