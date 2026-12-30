import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.ValuationRingQuotients
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.IdeleRepresentative

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

abbrev localQuotientRing (f : B.HDiv ka K) (w : B.HPlace ka K) : Type :=
  ↥w.1 ⧸ (IsLocalRing.maximalIdeal ↥w.1) ^ (f w).toNat

abbrev divisorQuotientRing (f : B.HDiv ka K) : Type := ∀ w : f.support, localQuotientRing f w.1

def isIntegralOnSupport (f : B.HDiv ka K) (a : B.HPlace ka K → K) : Prop := ∀ w ∈ f.support, a w ∈ w.1

def reduceModDivisor (f : B.HDiv ka K) (a : B.HPlace ka K → K) : divisorQuotientRing f := fun w =>
  if h : a w.1 ∈ w.1.1 then Ideal.Quotient.mk _ ⟨a w.1, h⟩ else 0

theorem og_iff_valuation_le {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) (x : K) (k : ℤ) :
    Og v x k ↔ v.1.valuation x ≤ v.1.valuation t ^ k := by
  constructor
  · intro h; exact h t ht
  · intro h s hs; rw [valuation_eq_of_isUnif₁₅ hs ht]; exact h

theorem reduceModDivisor_congr {f : B.HDiv ka K} {a b : B.HPlace ka K → K} (h : ∀ w ∈ f.support, a w = b w) :
    reduceModDivisor f a = reduceModDivisor f b := by
  funext w
  simp only [reduceModDivisor, h w.1 w.2]

theorem reduceModDivisor_eq_iff {f : B.HDiv ka K} (hf : 0 ≤ f) (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    {a b : B.HPlace ka K → K} (ha : isIntegralOnSupport f a) (hb : isIntegralOnSupport f b) :
    reduceModDivisor f a = reduceModDivisor f b ↔ ∀ w ∈ f.support, Og w (a w - b w) (f w) := by
  rw [funext_iff]
  constructor
  · intro h w hw
    have h1 := h ⟨w, hw⟩
    simp only [reduceModDivisor, dif_pos (ha w hw), dif_pos (hb w hw)] at h1
    obtain ⟨t, ht⟩ := hu w
    rw [mk_eq_mk_maximalIdeal_pow_iff ht] at h1
    rw [og_iff_valuation_le ht]
    have hpos : (f w).toNat = f w := Int.toNat_of_nonneg (hf w)
    rw [← hpos, zpow_natCast]
    exact h1
  · intro h w
    simp only [reduceModDivisor, dif_pos (ha w.1 w.2), dif_pos (hb w.1 w.2)]
    obtain ⟨t, ht⟩ := hu w.1
    rw [mk_eq_mk_maximalIdeal_pow_iff ht]
    have h1 := (og_iff_valuation_le ht _ _).1 (h w.1 w.2)
    have hpos : (f w.1).toNat = f w.1 := Int.toNat_of_nonneg (hf w.1)
    rw [← hpos, zpow_natCast] at h1
    exact h1

theorem reduceModDivisor_add {f : B.HDiv ka K} {a b : B.HPlace ka K → K} (ha : isIntegralOnSupport f a) (hb : isIntegralOnSupport f b) :
    reduceModDivisor f (a + b) = reduceModDivisor f a + reduceModDivisor f b := by
  funext w
  have hab : a w.1 + b w.1 ∈ w.1.1 := w.1.1.add_mem _ _ (ha w.1 w.2) (hb w.1 w.2)
  simp only [reduceModDivisor, Pi.add_apply]
  rw [dif_pos hab, dif_pos (ha w.1 w.2), dif_pos (hb w.1 w.2), ← map_add]
  rfl

theorem reduceModDivisor_mul {f : B.HDiv ka K} {a b : B.HPlace ka K → K} (ha : isIntegralOnSupport f a) (hb : isIntegralOnSupport f b) :
    reduceModDivisor f (a * b) = reduceModDivisor f a * reduceModDivisor f b := by
  funext w
  have hab : a w.1 * b w.1 ∈ w.1.1 := w.1.1.mul_mem _ _ (ha w.1 w.2) (hb w.1 w.2)
  simp only [reduceModDivisor, Pi.mul_apply]
  rw [dif_pos hab, dif_pos (ha w.1 w.2), dif_pos (hb w.1 w.2), ← map_mul]
  rfl

theorem reduceModDivisor_one (f : B.HDiv ka K) : reduceModDivisor f 1 = 1 := by
  funext w
  simp only [reduceModDivisor, Pi.one_apply, dif_pos (w.1.1.one_mem)]
  exact map_one _

theorem isIntegralOnSupport_add {f : B.HDiv ka K} {a b : B.HPlace ka K → K} (ha : isIntegralOnSupport f a) (hb : isIntegralOnSupport f b) :
    isIntegralOnSupport f (a + b) := fun w hw => w.1.add_mem _ _ (ha w hw) (hb w hw)

theorem isIntegralOnSupport_mul {f : B.HDiv ka K} {a b : B.HPlace ka K → K} (ha : isIntegralOnSupport f a) (hb : isIntegralOnSupport f b) :
    isIntegralOnSupport f (a * b) := fun w hw => w.1.mul_mem _ _ (ha w hw) (hb w hw)

def liftModDivisor (f : B.HDiv ka K) (r : divisorQuotientRing f) : B.HPlace ka K → K := fun w =>
  if h : w ∈ f.support then (((Ideal.Quotient.mk_surjective (r ⟨w, h⟩)).choose : ↥w.1) : K) else 0

theorem isIntegralOnSupport_liftModDivisor (f : B.HDiv ka K) (r : divisorQuotientRing f) : isIntegralOnSupport f (liftModDivisor f r) := by
  intro w hw
  simp only [liftModDivisor, dif_pos hw]
  exact Subtype.mem _

theorem reduceModDivisor_liftModDivisor (f : B.HDiv ka K) (r : divisorQuotientRing f) : reduceModDivisor f (liftModDivisor f r) = r := by
  funext w
  simp only [reduceModDivisor, dif_pos (isIntegralOnSupport_liftModDivisor f r w.1 w.2)]
  have e : (⟨liftModDivisor f r w.1, isIntegralOnSupport_liftModDivisor f r w.1 w.2⟩ : ↥w.1.1) =
      (Ideal.Quotient.mk_surjective (r ⟨w.1, w.2⟩)).choose := by
    apply Subtype.ext; simp [liftModDivisor]
  rw [e, (Ideal.Quotient.mk_surjective (r ⟨w.1, w.2⟩)).choose_spec]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
