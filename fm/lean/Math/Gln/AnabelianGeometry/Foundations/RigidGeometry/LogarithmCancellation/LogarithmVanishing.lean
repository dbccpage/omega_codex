import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.DerivativeOfLogarithm
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.NormBounds
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section D
variable {l : ℕ} {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D S K)

theorem gapPart_eq_zero_of_mem_A {x : K} (hx : x ∈ C.A) : C.h x = 0 := by
  obtain ⟨h1, -, -, hA, -, -, -, hba, -⟩ := C.sp x
  have ha : C.a x = x := hA.1 hx
  have hb : C.b x = 0 := by rw [← ha]; exact hba
  rw [ha, hb, add_zero] at h1
  exact add_eq_left.1 h1

theorem gapPart_eq_zero_of_mem_B {x : K} (hx : x ∈ C.B) : C.h x = 0 := (((C.sp x).2.2.2.2.1).1 hx).1

theorem padicLog_mem_coeffSubring (hN3 : N3) (hQl : C.toCe.IsScaledPrimeInvertible l) (T : Subring S) (hT : IsClosed (T : Set S))
    {t : S} (htT : t ∈ T) (hlt : (l : K) * C.c t = 1) {u : K} (hu : u ∈ CoeffSubringSeries C T hT) (hu1 : U1 u) :
    lo l u ∈ CoeffSubringSeries C T hT := by
  have ht := ((hN3 l K C.toCe hQl).1 u hu1).1
  have hil : Ring.inverse (l : K) = C.c t := by
    calc Ring.inverse (l : K) = Ring.inverse (l : K) * ((l : K) * C.c t) := by rw [hlt, mul_one]
      _ = C.c t := by rw [← mul_assoc, Ring.inverse_mul_cancel _ (IsUnit.of_mul_eq_one _ hlt), one_mul]
  have hcT : C.c t ∈ CoeffSubringSeries C T hT := fun j n => by
    show C.co (C.c t) j n ∈ T
    rw [C.cs]; split_ifs
    · exact htT
    · exact T.zero_mem
  refine (isClosed_coeffSubringSeries C T hT).mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  rw [hil]
  exact Subring.mul_mem _ (Subring.pow_mem _ hcT n) (Subring.sub_mem _ (Subring.pow_mem _ hu _) (Subring.one_mem _))

theorem gapPart_log_eq_zero_of_factorization (hN3 : N3) (hL3 : L3) (hQl : C.toCe.IsScaledPrimeInvertible l) {a β βi w : K} {ρ' : ℝ} (hρ : ρ' < 1)
    (ha : a ∈ C.A) (hβ : β ∈ C.B) (hβi : β * βi = 1) (hβin : ‖βi‖ ≤ 1) (hβn : ‖β‖ ≤ 1)
    (hw : ‖w - 1‖ ≤ ρ') (h : a = β * w) : C.h (lo l w) = 0 := by
  haveI := C.um.1
  have hρ0 : 0 ≤ ρ' := le_trans (norm_nonneg _) hw
  have hUl := isCompleteUltrametricRing_of_ce C.toCe
  have hL := hL3 r O S K D C
  have haβ : C.a β ∈ C.A := ((C.sp _).2.2.2.1).2 ((C.sp β).2.2.2.2.2.1)
  have haβB : C.a β ∈ C.B := (((C.sp β).2.2.2.2.1).1 hβ).2
  obtain ⟨s, hs⟩ := hL.2.2.1 _ haβ haβB
  set δ := C.a (β * (w - 1))
  have hδA : δ ∈ C.A := ((C.sp _).2.2.2.1).2 ((C.sp _).2.2.2.2.2.1)
  have hδn : ‖δ‖ ≤ ρ' := ((C.sp _).2.1).trans (norm_mul_le_of_le_one_of_le₄ hβn hw)
  have haa : a = C.c s + δ := by
    have h1 : C.a a = a := ((C.sp a).2.2.2.1).1 ha
    rw [← h1, h, show β * w = β + β * (w - 1) by ring, map_add, hs]
  set ε := β - C.c s
  have hεB : ε ∈ C.B := Subring.sub_mem _ hβ (hL.2.1 s 0).2.1
  have hεn : ‖ε‖ ≤ ρ' := by
    have : ε = δ - β * (w - 1) := by
      simp only [ε]; linear_combination haa - h
    rw [this]; exact ultrametric_norm_sub_le_of_le₈ hδn (norm_mul_le_of_le_one_of_le₄ hβn hw)
  obtain ⟨y, hy, hyn⟩ := exists_inv_one_add_norm_le_one hUl (-(βi * ε)) (lt_of_le_of_lt (by
    rw [norm_neg]; exact norm_mul_le_of_le_one_of_le₄ hβin hεn) hρ)
  have hcs : C.c s * (βi * y) = 1 := by
    have : C.c s = β * (1 + -(βi * ε)) := by simp only [ε]; linear_combination (β - C.c s) * hβi
    rw [this]; linear_combination (1 + -(βi * ε)) * y * hβi + hy
  set σ := C.co (βi * y) 0 0
  have hσ : s * σ = 1 := by
    have h1 := congrFun (congrFun (congrArg C.co hcs) 0) 0
    rw [coeff_const_mul_logDeriv, laurent_coeff_one C.toLr] at h1
    simpa using h1
  have hσn : ‖σ‖ ≤ 1 := ((C.nr _ 1 zero_le_one).1 (norm_mul_le_of_le_one_of_le₄ hβin hyn)) 0 0
  have hcσ : C.c σ * C.c s = 1 := by rw [← map_mul, mul_comm, hσ, map_one]
  have huA : C.c σ * a ∈ C.A := Subring.mul_mem _ (hL.2.1 σ 0).1 ha
  have huB : C.c σ * β ∈ C.B := Subring.mul_mem _ (hL.2.1 σ 0).2.1 hβ
  have hcσn : ‖C.c σ‖ ≤ 1 := (norm_laurent_const_le C.toLr σ).trans hσn
  have huA1 : U1 (C.c σ * a) := by
    show ‖C.c σ * a - 1‖ < 1
    have : C.c σ * a - 1 = C.c σ * δ := by rw [haa]; linear_combination hcσ
    rw [this]; exact lt_of_le_of_lt (norm_mul_le_of_le_one_of_le₄ hcσn hδn) hρ
  have huB1 : U1 (C.c σ * β) := by
    show ‖C.c σ * β - 1‖ < 1
    have : C.c σ * β - 1 = C.c σ * ε := by simp only [ε]; linear_combination hcσ
    rw [this]; exact lt_of_le_of_lt (norm_mul_le_of_le_one_of_le₄ hcσn hεn) hρ
  have hw1 : U1 w := lt_of_le_of_lt hw hρ
  have hN := (hN3 l K C.toCe hQl).1
  have hmul := (hN w hw1).2.2.2.2 (C.c σ * β) huB1
  have heq : w * (C.c σ * β) = C.c σ * a := by rw [h]; ring
  rw [heq] at hmul
  have hA0 := gapPart_eq_zero_of_mem_A C ((hN _ huA1).2.2.1 huA)
  have hB0 := gapPart_eq_zero_of_mem_B C ((hN _ huB1).2.2.2.1 huB)
  have := congrArg C.h hmul
  rw [map_add, hA0, hB0, add_zero] at this
  exact this.symm
end D

end PadicSections.G.LocalCurveModels
