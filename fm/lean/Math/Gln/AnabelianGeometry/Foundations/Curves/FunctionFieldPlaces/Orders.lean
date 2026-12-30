import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.GL2InvarianceStatement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

section
variable (V : B.HPlace ka K) {t : K} (ht : B.IsUnif V t)
include ht

theorem valuation_uniformizer_pos₄ : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)

theorem valuation_add_le_uniformizer_zpow {a b : K} {n : ℤ} (ha : V.1.valuation a ≤ V.1.valuation t ^ n)
    (hb : V.1.valuation b ≤ V.1.valuation t ^ n) : V.1.valuation (a + b) ≤ V.1.valuation t ^ n :=
  (V.1.valuation.map_add a b).trans (max_le ha hb)

theorem valuation_sub_le_uniformizer_zpow {a b : K} {n : ℤ} (ha : V.1.valuation a ≤ V.1.valuation t ^ n)
    (hb : V.1.valuation b ≤ V.1.valuation t ^ n) : V.1.valuation (a - b) ≤ V.1.valuation t ^ n :=
  (V.1.valuation.map_sub a b).trans (max_le ha hb)

theorem valuation_le_uniformizer_zpow_of_le {a : K} {m n : ℤ} (ha : V.1.valuation a ≤ V.1.valuation t ^ n) (h : m ≤ n) :
    V.1.valuation a ≤ V.1.valuation t ^ m :=
  ha.trans (uniformizer_valuation_zpow_le_of_le V ht h)

theorem valuation_le_uniformizer_zpow_iff₂ {a : K} {m n : ℤ} (ha : V.1.valuation a = V.1.valuation t ^ m) :
    V.1.valuation a ≤ V.1.valuation t ^ n ↔ n ≤ m := by
  rw [ha, zpow_le_zpow_iff_right_of_lt_one₀ (valuation_uniformizer_pos₄ V ht) ht.1]

theorem valuation_uniformizer_zpow_inj₂ {m n : ℤ} (h : V.1.valuation t ^ m = V.1.valuation t ^ n) : m = n :=
  zpow_right_injective₀ (valuation_uniformizer_pos₄ V ht) (ne_of_lt ht.1) h

theorem valuation_add_eq_uniformizer_zpow {a b : K} {m : ℤ} (ha : V.1.valuation a = V.1.valuation t ^ m)
    (hb : V.1.valuation b ≤ V.1.valuation t ^ (m + 1)) :
    V.1.valuation (a + b) = V.1.valuation t ^ m := by
  have hlt : V.1.valuation b < V.1.valuation a := by
    rw [ha]
    exact lt_of_le_of_lt hb
      ((zpow_lt_zpow_iff_right_of_lt_one₀ (valuation_uniformizer_pos₄ V ht) ht.1).2 (by omega))
  rw [add_comm, Valuation.map_add_eq_of_lt_right _ hlt, ha]

theorem valuation_mul_eq_uniformizer_zpow {a b : K} {m n : ℤ} (ha : V.1.valuation a = V.1.valuation t ^ m)
    (hb : V.1.valuation b = V.1.valuation t ^ n) :
    V.1.valuation (a * b) = V.1.valuation t ^ (m + n) := by
  rw [map_mul, ha, hb, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem valuation_mul_le_uniformizer_zpow {a b : K} {m n : ℤ} (ha : V.1.valuation a ≤ V.1.valuation t ^ m)
    (hb : V.1.valuation b = V.1.valuation t ^ n) :
    V.1.valuation (a * b) ≤ V.1.valuation t ^ (m + n) := by
  rw [map_mul, hb, zpow_add₀ (B.Voc_unif_ne_zero V ht)]
  gcongr

theorem valuation_inv_eq_uniformizer_zpow {a : K} {m : ℤ} (ha : V.1.valuation a = V.1.valuation t ^ m) :
    V.1.valuation a⁻¹ = V.1.valuation t ^ (-m) := by
  rw [map_inv₀, ha, zpow_neg]

end

theorem mem_RrA_of_valuation_le_uniformizer {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    {a : B.HPlace ka K → K} {D : B.HDiv ka K}
    (h : ∀ V, V.1.valuation (a V) ≤ V.1.valuation (pi V : K) ^ (-(D V))) : a ∈ PadicSections.K.RrA D :=
  fun V t ht => by rw [valuation_eq_of_isUnif₁₅ ht (hpi V)]; exact h V

def levelSetIndicatorDivisor (S : Finset (B.HPlace ka K)) (Du D : B.HDiv ka K) (c : ℤ) (hc : c ≠ 0) :
    B.HDiv ka K :=
  Finsupp.onFinset (Du.support ∪ D.support)
    (fun V => if V ∉ S ∧ Du V + D V = c then 1 else 0) (by
      intro V hV
      by_contra hn
      simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hn
      apply hV
      rw [if_neg]
      rintro ⟨-, h⟩
      rw [hn.1, hn.2, add_zero] at h
      exact hc h.symm)

theorem levelSetIndicatorDivisor_apply (S : Finset (B.HPlace ka K)) (Du D : B.HDiv ka K) (c : ℤ)
    (hc : c ≠ 0) (V : B.HPlace ka K) :
    levelSetIndicatorDivisor S Du D c hc V = if V ∉ S ∧ Du V + D V = c then 1 else 0 :=
  Finsupp.onFinset_apply

end FunctionFieldLFunctionRoots
end G
end PadicSections
