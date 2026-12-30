import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacters.IdeleCharacter
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def principalIdeleOfUnit (hB : FunctionFieldBasicProperties ka K) (a : Kˣ) : Ide ka K :=
  ⟨fun _ => a, by
    obtain ⟨Da, hDa⟩ := hB.2.2.2.2.1 (a : K) a.ne_zero
    refine (Finsupp.finite_support Da).subset fun v hv => ?_
    by_contra h0
    simp only [Function.mem_support, not_not] at h0
    obtain ⟨t, ht⟩ := hB.1 v
    exact hv (by rw [hDa v t ht, h0, zpow_zero])⟩

theorem valuation_eq_of_isUnif₁₆ (V : B.HPlace ka K) {s t : K} (hs : B.IsUnif V s) (ht : B.IsUnif V t) :
    V.1.valuation s = V.1.valuation t :=
  le_antisymm (ht.2 _ hs.1) (hs.2 _ ht.1)

theorem piE_apply₂ (pi : B.HPlace ka K → Kˣ) (D : B.HDiv ka K) (v : B.HPlace ka K) :
    ((piE pi D : Ide ka K) : B.HPlace ka K → Kˣ) v = pi v ^ D v := rfl

theorem bId_of (hBa : Base) : BId := by
  intro ka K _ _ _ _ hF l _ pi hpi M h hh hfin hk
  have hB := hBa ka K hF
  refine ⟨ideleHomOfDivisorChar hB pi hpi M h hh hk, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨n, hn, hn'⟩ := hfin
    refine ⟨n, hn, fun x => ?_⟩
    obtain ⟨a, ha0, hga⟩ := exists_isMulIdeleOneMod hB pi hpi M x
    obtain ⟨D, hD⟩ := exists_isDivisorOfMulIdele hB x a ha0
    rw [ideleHomOfDivisorChar_apply hB pi hpi M h hh hk x a D ha0 hga hD]
    exact hn' D
  · rintro x ⟨c, hc⟩
    have e : ∀ v, ((((c⁻¹ : Kˣ) : K)) * ((x : B.HPlace ka K → Kˣ) v : K)) = 1 := fun v => by
      rw [hc v]; simp
    rw [ideleHomOfDivisorChar_apply hB pi hpi M h hh hk x _ 0 (Units.ne_zero _)
      (fun v _ => by rw [e v]; simp) (fun V t ht => by rw [e V]; simp)]
    exact divisor_map_zero_eq_one_of_map_add h hh
  · intro x hu hM
    rw [ideleHomOfDivisorChar_apply hB pi hpi M h hh hk x 1 0 one_ne_zero
      (fun v hv => by rw [one_mul]; exact hM v hv) (fun V t ht => by rw [one_mul, hu V]; simp)]
    exact divisor_map_zero_eq_one_of_map_add h hh
  · intro D hD
    refine ideleHomOfDivisorChar_apply hB pi hpi M h hh hk _ 1 D one_ne_zero (fun v hv => ?_) (fun V t ht => ?_)
    · rw [piE_apply₂, hD v hv]; simp
    · rw [piE_apply₂, one_mul, Units.val_zpow_eq_zpow_val, map_zpow₀,
        valuation_eq_of_isUnif₁₆ V (hpi V) ht]
  · intro ch' hch' hval
    ext x
    obtain ⟨a, ha0, hga⟩ := exists_isMulIdeleOneMod hB pi hpi M x
    obtain ⟨D, hD⟩ := exists_isDivisorOfMulIdele hB x a ha0
    rw [ideleHomOfDivisorChar_apply hB pi hpi M h hh hk x a D ha0 hga hD]
    have hDM : ∀ v ∈ M, D v = 0 := by
      intro v hv
      have h1 := valuation_eq_one_of_sub_one_lt_one₂ (hga v hv)
      rw [hD v _ (hpi v)] at h1
      exact valuation_uniformizer_zpow_injective v _ (hpi v) _ 0 (by rw [h1, zpow_zero])
    set a' : Kˣ := Units.mk0 a ha0
    set u : Ide ka K := x * principalIdeleOfUnit hB a' * piE pi (-D)
    have huv : ∀ v, ((u : B.HPlace ka K → Kˣ) v : K) =
        (a * ((x : B.HPlace ka K → Kˣ) v : K)) * ((pi v : K) ^ (-D v)) := fun v => by
      simp only [u, Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, piE_apply₂,
        Units.val_zpow_eq_zpow_val, Finsupp.neg_apply, principalIdeleOfUnit, a', Units.val_mk0]
      ring
    have hu1 : ch' u = 1 := by
      refine hch'.2.2 u (fun v => ?_) (fun v hv => ?_)
      · rw [huv, map_mul, hD v _ (hpi v), map_zpow₀, ← zpow_add₀ (B.Voc_unif_ne_zero v (hpi v)),
          add_neg_cancel, zpow_zero]
      · rw [huv, hDM v hv, neg_zero, zpow_zero, mul_one]
        exact hga v hv
    have hc1 : ch' (principalIdeleOfUnit hB a') = 1 := hch'.2.1 _ ⟨a', fun v => rfl⟩
    have hp : ch' (piE pi (-D)) = h (-D) :=
      hval (-D) (fun v hv => by rw [Finsupp.neg_apply, hDM v hv, neg_zero])
    have hsum : h D * h (-D) = 1 := by rw [← hh, add_neg_cancel, divisor_map_zero_eq_one_of_map_add h hh]
    have hx : ch' x * h (-D) = 1 := by
      have := hu1
      simp only [u, map_mul, hc1, mul_one, hp] at this
      exact this
    have : ch' x = h D := by
      exact mul_right_cancel (hx.trans hsum.symm)
    rw [this]
end FunctionFieldLFunctionRoots
end G
end PadicSections
