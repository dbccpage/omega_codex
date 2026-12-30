import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPlaces.ValuationSubring
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPlaces.CommonPole

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField
namespace UltraproductPoleCombination

open UltraproductMembership UltraproductValuationSubring UltraproductCommonPole

def PoleCount (k L : ℕ → Type) [∀ i, Field (k i)] [∀ i, Field (L i)] [∀ i, Algebra (k i) (L i)] :
    Prop :=
  ∀ i (x : L i), {Q : B.HPlace (k i) (L i) | x ∉ Q.1}.Finite ∧
    {Q : B.HPlace (k i) (L i) | x ∉ Q.1}.ncard ≤ functionDegree₂ (k i) (L i) x

def Comb (k L : ℕ → Type) [∀ i, Field (k i)] [∀ i, Field (L i)] [∀ i, Algebra (k i) (L i)] : Prop :=
  ∀ i (t a b : L i), a ≠ 0 → b ≠ 0 → ∃ c : k i, a⁻¹ + algebraMap (k i) (L i) c * b⁻¹ ≠ 0 ∧
    ∀ Q : B.HPlace (k i) (L i), t ∉ Q.1 → (a ∈ Q.1 ∨ b ∈ Q.1) →
      (a⁻¹ + algebraMap (k i) (L i) c * b⁻¹)⁻¹ ∈ Q.1

theorem not_mem_inv_of_lt {K : Type} [Field K] (W : ValuationSubring K) (x : K) (hx : x ≠ 0)
    (h : W.valuation x < 1) : x⁻¹ ∉ W := by
  intro hi
  have h1 : W.valuation x⁻¹ ≤ 1 := (W.valuation_le_one_iff _).2 hi
  have h2 : W.valuation x * W.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have := lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
  rw [h2] at this
  exact lt_irrefl _ this

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] {S : IntermediateField (UP U k) (UP U L)}

theorem ne_zero_of_not_mem {W : ValuationSubring S} {y : S} (hy : y ∉ W) {f : ∀ i, L i}
    (hf : mk U f = (y : UP U L)) : ∀ᶠ i in (U : Filter ℕ), f i ≠ 0 := by
  rw [← ne_zero_iff, hf]
  intro h; apply hy; rw [ZeroMemClass.coe_eq_zero.1 h]; exact W.zero_mem

theorem comb_step (h5 : Comb k L) (W : ValuationSubring S)
    (hK : ∀ c : UP U k, algebraMap (UP U k) S c ∈ W) (ft : ∀ i, L i)
    (a b : S) (ha : a ∉ W) (hb : b ∉ W) {fa fb : ∀ i, L i}
    (hfa : mk U fa = (a : UP U L)) (hfb : mk U fb = (b : UP U L)) :
    ∃ z : S, z ∉ W ∧ ∃ fz : ∀ i, L i, mk U fz = (z : UP U L) ∧
      ∀ᶠ i in (U : Filter ℕ), ∀ Q : B.HPlace (k i) (L i), ft i ∉ Q.1 →
        (fz i ∉ Q.1 ↔ fa i ∉ Q.1 ∧ fb i ∉ Q.1) := by
  have hex : ∀ᶠ i in (U : Filter ℕ), ∃ c : k i, (fa i)⁻¹ + algebraMap (k i) (L i) c * (fb i)⁻¹ ≠ 0 ∧
      ∀ Q : B.HPlace (k i) (L i), ft i ∉ Q.1 → (fa i ∈ Q.1 ∨ fb i ∈ Q.1) →
        ((fa i)⁻¹ + algebraMap (k i) (L i) c * (fb i)⁻¹)⁻¹ ∈ Q.1 := by
    filter_upwards [ne_zero_of_not_mem ha hfa, ne_zero_of_not_mem hb hfb] with i h1 h2
    exact h5 i (ft i) (fa i) (fb i) h1 h2
  obtain ⟨c, hc⟩ := choose_ae _ hex
  set C : UP U k := mk U c
  set zz : S := a⁻¹ + algebraMap (UP U k) S C * b⁻¹
  set fzz : ∀ i, L i := fun i => (fa i)⁻¹ + algebraMap (k i) (L i) (c i) * (fb i)⁻¹
  have hzz : mk U fzz = (zz : UP U L) := by
    simp only [zz, IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_inv]
    rw [show ((algebraMap (UP U k) S C : S) : UP U L) =
      mk U (fun i => algebraMap (k i) (L i) (c i)) from coe_algebraMap_mk _]
    rw [← hfa, ← hfb, ← mk_inv, ← mk_inv, ← mk_mul, ← mk_add]
    rfl
  have hzz0 : zz ≠ 0 := by
    intro h
    have : mk U fzz ≠ 0 := by
      rw [ne_zero_iff]
      filter_upwards [hc] with i hi
      exact hi.1
    apply this; rw [hzz, h]; rfl
  have hlt : W.valuation zz < 1 := by
    have hai := val_inv_lt_one W a ha
    have hbi := val_inv_lt_one W b hb
    have hC : W.valuation (algebraMap (UP U k) S C) ≤ 1 := (W.valuation_le_one_iff _).2 (hK _)
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hai ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hC) hbi
  refine ⟨zz⁻¹, not_mem_inv_of_lt W zz hzz0 hlt, fun i => (fzz i)⁻¹, ?_, ?_⟩
  · rw [mk_inv, hzz, IntermediateField.coe_inv]
  · filter_upwards [hc, ne_zero_of_not_mem ha hfa, ne_zero_of_not_mem hb hfb] with i hi h1 h2
    intro Q hQ
    constructor
    · intro hz
      by_contra hn
      rw [not_and_or, not_not, not_not] at hn
      exact hz (hi.2 Q hQ hn)
    · rintro ⟨h3, h4⟩ hz
      have h3' : (fa i)⁻¹ ∈ Q.1 := ((Q.1.mem_or_inv_mem (fa i)).resolve_left h3)
      have h4' : (fb i)⁻¹ ∈ Q.1 := ((Q.1.mem_or_inv_mem (fb i)).resolve_left h4)
      have hv3 : Q.1.valuation (fa i)⁻¹ < 1 := val_inv_lt_one Q.1 _ h3
      have hv4 : Q.1.valuation (fb i)⁻¹ < 1 := val_inv_lt_one Q.1 _ h4
      have hcq : Q.1.valuation (algebraMap (k i) (L i) (c i)) ≤ 1 :=
        (Q.1.valuation_le_one_iff _).2 (Q.2.1 _)
      have hs : Q.1.valuation (fzz i) < 1 := by
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hv3 ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hcq) hv4
      exact not_mem_inv_of_lt Q.1 (fzz i) hi.1 hs hz

end UltraproductPoleCombination
end UltralimitFunctionField
end G
end PadicSections
