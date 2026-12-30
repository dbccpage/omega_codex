import Gln.ForMathlib.AsymptoticSpectrum.Tensor.Scalars
import Gln.ForMathlib.Valuation.Gauss.Norm
import Gln.ForMathlib.Valuation.AbsoluteValue.Basic

open Real
open scoped NNReal

namespace Tensor

variable {K O : Type} [CommRing K] [CommRing O]

variable (O) in
structure ValuedPoint where
  Ω : Type
  [field : Field Ω]
  [valuedDomainWithHeight : ValuedDomainWithHeight Ω]
  realPower : AddChar ℝ Ω
  abv_realPower (w) : abv Ω (realPower w) = exp w
  height_eq (a : Ω) : height a = 0
  hom : O →+* Ω
  mem_integers (a) : hom a ∈ integers Ω

attribute [instance] ValuedPoint.field ValuedPoint.valuedDomainWithHeight
attribute [simp] ValuedPoint.abv_realPower

theorem ValuedPoint.realPower_ne_zero (v : ValuedPoint O) (w : ℝ) : v.realPower w ≠ 0 :=
  (abv v.Ω).ne_zero_iff.1 (by simp)

abbrev ValuedPoint.comap (v : ValuedPoint K) (O : Type) [CommRing O] [Algebra O K] :
    ValuedPoint O :=
  { v with
    hom := v.hom.comp (algebraMap O K)
    mem_integers _ := v.mem_integers _ }

def ValuedPoint.HasOrder (v : ValuedPoint O) (ord : O → ℝ) : Prop :=
  ∀ a ≠ 0, abv v.Ω (v.hom a) = exp (-ord a)

open AddMonoidAlgebra in
theorem exists_valuedPoint_abv_eq_valuation {K : Type} [Field K] [Algebra O K] (u : Valuation K ℝ≥0)
    (le : ∀ a, u (algebraMap O K a) ≤ 1) :
    ∃ v : ValuedPoint O, ∀ a, abv v.Ω (v.hom a) = u (algebraMap O K a) := by
  let norm : AddChar ℝ ℝ≥0 :=
    ⟨fun w => ⟨exp w, exp_nonneg w⟩, NNReal.eq exp_zero, fun _ _ => NNReal.eq (exp_add ..)⟩
  have supp := u.supp_monoidGauss (χ := norm) fun w => NNReal.coe_ne_zero.1 (exp_ne_zero w)
  let Ω := FractionRing K[ℝ]
  let v := (u.monoidGauss norm).extendToLocalization (S := nonZeroDivisors _)
    (fun P hP => by simpa [supp] using nonZeroDivisors.ne_zero hP) Ω
  have v_eq (P) : v (algebraMap _ Ω P) = u.monoidGauss norm P :=
    Valuation.extendToLocalization_apply_map_apply ..
  obtain ⟨w, ultrametric, w_eq⟩ := v.exists_absoluteValue_eq
  let : ValuedDomainWithHeight Ω := {
    abv := w
    isNonarchimedean := ultrametric
    height_one := zero_le_one }
  have abv_eq (s a) : abv Ω (algebraMap K[ℝ] Ω (single s a)) = u a * exp s :=
    calc _ = (u.monoidGauss norm (single s a) : ℝ) := (w_eq _).trans (congrArg _ (v_eq _))
      _ = _ := congrArg _ (u.monoidGauss_single ..)
  let σ := (algebraMap K Ω).comp (algebraMap O K)
  have extends_u (a) : abv Ω (σ a) = u (algebraMap O K a) := (abv_eq 0 _).trans (by simp)
  exact ⟨{
    Ω
    realPower := AddChar.toMonoidHomEquiv.symm ((algebraMap K[ℝ] Ω).toMonoidHom.comp (of K ℝ))
    abv_realPower s := (abv_eq s 1).trans (by simp)
    height_eq _ := rfl
    hom := σ
    mem_integers a := (extends_u a).trans_le (le a) }, extends_u⟩

end Tensor
