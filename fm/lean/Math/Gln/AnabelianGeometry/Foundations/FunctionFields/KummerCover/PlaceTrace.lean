import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.ValuationLemmas

namespace PadicSections
namespace H

open Polynomial PadicSections.B

theorem uniformizer_ne_zero₇ {K L : Type} [Field K] [Field L] [Algebra K L] {V : HPlace K L}
    {t : L} (ht : IsUnif V t) : t ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ : ∃ x, x ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.2 fun x _ => h x)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ V.1.zero_mem)
  have h1 : V.1.valuation x⁻¹ < 1 := by
    rw [valuation_lt_one_iff_inv_notMem₁₂ _ (inv_ne_zero hx0), inv_inv]; exact hx
  have h2 := ht.2 x⁻¹ h1
  rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h2
  exact inv_ne_zero hx0 h2

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra F F']
  [Algebra k F'] [IsScalarTower k F F']

omit [Algebra k F] [IsScalarTower k F F'] in
theorem kummer_place_comap_ne_top (P' : HPlace k F') {n : ℕ} (hn : 0 < n) {f : F} {y : F'}
    (hy : y ^ n = algebraMap F F' f) (hadj : IntermediateField.adjoin F {y} = ⊤) :
    P'.1.comap (algebraMap F F') ≠ ⊤ := by
  intro htop
  have hF : ∀ a : F, algebraMap F F' a ∈ P'.1 := fun a => by
    have : a ∈ P'.1.comap (algebraMap F F') := by rw [htop]; exact ValuationSubring.mem_top a
    exact this
  have hyA : y ∈ P'.1 := by
    rw [← ValuationSubring.valuation_le_one_iff]
    by_contra h
    push Not at h
    have h2 : 1 < P'.1.valuation y ^ n := one_lt_pow' h hn.ne'
    rw [← map_pow, hy] at h2
    exact absurd ((ValuationSubring.valuation_le_one_iff _ _).2 (hF f)) (not_le.2 h2)
  have halg : IsAlgebraic F y := ⟨X ^ n - C f, X_pow_sub_C_ne_zero hn f, by simp [hy]⟩
  let S : Subalgebra F F' := { P'.1.toSubring with algebraMap_mem' := hF }
  have hle : Algebra.adjoin F {y} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hyA)
  apply P'.2.2
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ (IntermediateField.adjoin F {y}).toSubalgebra := by
    rw [IntermediateField.mem_toSubalgebra, hadj]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg] at hx
  exact hle hx

def PlaceTrace (P' : HPlace k F') (hne : P'.1.comap (algebraMap F F') ≠ ⊤) :
    HPlace k F :=
  ⟨P'.1.comap (algebraMap F F'), fun c => by
    show algebraMap F F' (algebraMap k F c) ∈ P'.1
    rw [← IsScalarTower.algebraMap_apply]
    exact P'.2.1 c, hne⟩

theorem comap_algebraMap_valuation_lt_one_iff₂ (B : ValuationSubring F') {x : F} (hx : x ≠ 0) :
    (B.comap (algebraMap F F')).valuation x < 1 ↔ B.valuation (algebraMap F F' x) < 1 := by
  rw [valuation_lt_one_iff_inv_notMem₁₂ _ hx, valuation_lt_one_iff_inv_notMem₁₂ _ ((_root_.map_ne_zero _).2 hx),
    ValuationSubring.mem_comap, map_inv₀]

theorem comap_algebraMap_valuation_le_iff₂ (B : ValuationSubring F') {x t : F} (ht : t ≠ 0) :
    (B.comap (algebraMap F F')).valuation x ≤ (B.comap (algebraMap F F')).valuation t ↔
      B.valuation (algebraMap F F' x) ≤ B.valuation (algebraMap F F' t) := by
  rw [valuation_le_iff_div_mem₆ _ ht, valuation_le_iff_div_mem₆ _ ((_root_.map_ne_zero _).2 ht),
    ValuationSubring.mem_comap, map_div₀]

theorem valuation_algebraMap_eq_one_of_comap₂ (B : ValuationSubring F') {x : F}
    (hx : (B.comap (algebraMap F F')).valuation x = 1) : B.valuation (algebraMap F F' x) = 1 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h1 : x ∈ B.comap (algebraMap F F') := (ValuationSubring.valuation_le_one_iff _ _).1 hx.le
  have h2 : x⁻¹ ∈ B.comap (algebraMap F F') :=
    (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, hx, inv_one])
  refine valuation_eq_one_of_mem_of_inv_mem₂₃ ((_root_.map_ne_zero _).2 hx0) h1 ?_
  rw [← map_inv₀]
  exact h2

end H
end PadicSections
