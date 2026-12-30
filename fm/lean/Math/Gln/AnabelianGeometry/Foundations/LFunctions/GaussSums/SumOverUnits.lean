import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.UnitsModuloDivisor

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def scaledSupportFamily (pi : B.HPlace ka K → Kˣ) (K0 f : B.HDiv ka K) (a : B.HPlace ka K → K) : B.HPlace ka K → K :=
  fun w => if w ∈ f.support then ((piE pi (-K0 - f) : B.HPlace ka K → Kˣ) w : K) * a w else 0

def differentialAddChar {l : ℕ} [Fact l.Prime] (ψ : AddChar ka (EllAdicAlgClosure l)) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (pi : B.HPlace ka K → Kˣ) (K0 f : B.HDiv ka K) (a : B.HPlace ka K → K) : EllAdicAlgClosure l :=
  ψ (om (scaledSupportFamily pi K0 f a))

theorem scaledSupportFamily_add (pi : B.HPlace ka K → Kˣ) (K0 f : B.HDiv ka K) (a b : B.HPlace ka K → K) :
    scaledSupportFamily pi K0 f (a + b) = scaledSupportFamily pi K0 f a + scaledSupportFamily pi K0 f b := by
  funext w; simp only [scaledSupportFamily, Pi.add_apply]; split_ifs <;> ring

theorem scaledSupportFamily_zero (pi : B.HPlace ka K → Kˣ) (K0 f : B.HDiv ka K) : scaledSupportFamily pi K0 f 0 = 0 := by
  funext w; simp [scaledSupportFamily]

theorem differentialAddChar_add {l : ℕ} [Fact l.Prime] (ψ : AddChar ka (EllAdicAlgClosure l)) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (pi : B.HPlace ka K → Kˣ) (K0 f : B.HDiv ka K) (a b : B.HPlace ka K → K) :
    differentialAddChar ψ om pi K0 f (a + b) = differentialAddChar ψ om pi K0 f a * differentialAddChar ψ om pi K0 f b := by
  simp only [differentialAddChar, scaledSupportFamily_add, map_add, AddChar.map_add_eq_mul]

theorem piE_val (pi : B.HPlace ka K → Kˣ) (E : B.HDiv ka K) (w : B.HPlace ka K) :
    ((piE pi E : B.HPlace ka K → Kˣ) w : K) = (pi w : K) ^ E w := by
  simp [piE, Units.val_zpow_eq_zpow_val]

theorem M_memA {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (K0 f : B.HDiv ka K)
    {a : B.HPlace ka K → K} (ha : ∀ w ∈ f.support, Og w (a w) (f w)) : scaledSupportFamily pi K0 f a ∈ PadicSections.K.RrA K0 := by
  intro V t ht
  simp only [scaledSupportFamily]
  split_ifs with hV
  · rw [map_mul, piE_val, map_zpow₀, valuation_eq_of_isUnif₁₅ (hpi V) ht]
    have hb := ha V hV t ht
    have h0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
    calc V.1.valuation t ^ ((-K0 - f) V) * V.1.valuation (a V)
        ≤ V.1.valuation t ^ ((-K0 - f) V) * V.1.valuation t ^ (f V) := mul_le_mul_right hb _
      _ = V.1.valuation t ^ (-(K0 V)) := by
          rw [← zpow_add₀ h0]; congr 1; simp only [Finsupp.sub_apply, Finsupp.neg_apply]; ring
  · simp

theorem differentialAddChar_eq_one_of_order_ge {l : ℕ} [Fact l.Prime] {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) (ψ : AddChar ka (EllAdicAlgClosure l)) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (f : B.HDiv ka K) {a : B.HPlace ka K → K} (ha : ∀ w ∈ f.support, Og w (a w) (f w)) :
    differentialAddChar ψ om pi K0 f a = 1 := by
  have h := (hW.2.2.2.2.2.1 K0).2 le_rfl _ (M_memA hpi K0 f ha)
  simp only [differentialAddChar, h, AddChar.map_zero_eq_one]

theorem differentialAddChar_congr {l : ℕ} [Fact l.Prime] {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) (ψ : AddChar ka (EllAdicAlgClosure l)) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    {f : B.HDiv ka K} (hf : 0 ≤ f) {a b : B.HPlace ka K → K} (ha : isIntegralOnSupport f a) (hb : isIntegralOnSupport f b)
    (hab : reduceModDivisor f a = reduceModDivisor f b) : differentialAddChar ψ om pi K0 f a = differentialAddChar ψ om pi K0 f b := by
  have hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t := fun V => ⟨_, hpi V⟩
  have h := (reduceModDivisor_eq_iff hf hu ha hb).1 hab
  have e : a = b + (a - b) := by abel
  rw [e, differentialAddChar_add, differentialAddChar_eq_one_of_order_ge hW ψ hpi f (a := a - b) (fun w hw => h w hw), mul_one]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
