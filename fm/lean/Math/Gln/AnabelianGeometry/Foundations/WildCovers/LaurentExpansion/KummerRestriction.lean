import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.Order

universe u

namespace PadicSections
namespace Y

open B

variable {K' FZ FY : Type u} [Field K'] [Field FZ] [Field FY] [Algebra K' FZ] [Algebra K' FY]
  [Algebra FZ FY]

theorem comap_valuation_le_iff₄ (W : ValuationSubring FY) (a b : FZ) :
    (W.comap (algebraMap FZ FY)).valuation a ≤ (W.comap (algebraMap FZ FY)).valuation b ↔
      W.valuation (algebraMap FZ FY a) ≤ W.valuation (algebraMap FZ FY b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact (map_eq_zero (algebraMap FZ FY)).symm
  · have hb' : algebraMap FZ FY b ≠ 0 := (map_ne_zero _).mpr hb
    rw [← div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb)), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
      ← ValuationSubring.valuation_le_one_iff, map_div₀, map_div₀,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb'))]

theorem comap_ne_top_of_kummer (W : HPlace K' FY) {n : ℕ} (hn : 0 < n) {f : FZ} {y : FY}
    (hy : algebraMap FZ FY f = y ^ n) (hadj : IntermediateField.adjoin FZ ({y} : Set FY) = ⊤) :
    W.1.comap (algebraMap FZ FY) ≠ ⊤ := by
  intro htop
  have hall : ∀ a : FZ, algebraMap FZ FY a ∈ W.1 := fun a => by
    rw [← ValuationSubring.mem_comap, htop]; trivial
  have hyW : y ∈ W.1 := by
    by_contra hyn
    have h1 : 1 < W.1.valuation y := by
      rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hyn
    have h2 : W.1.valuation (y ^ n) ≤ 1 := by
      rw [← hy]; exact (ValuationSubring.valuation_le_one_iff _ _).mpr (hall f)
    rw [map_pow] at h2
    exact absurd h2 (not_le.mpr (one_lt_pow₀ h1 hn.ne'))
  have hint : IsIntegral FZ y :=
    ⟨Polynomial.X ^ n - Polynomial.C f, Polynomial.monic_X_pow_sub_C f hn.ne', by
      simp [Polynomial.eval₂_sub, hy]⟩
  have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic
  apply W.2.2
  rw [eq_top_iff]
  intro z hz0
  clear hz0
  have hz : z ∈ (IntermediateField.adjoin FZ ({y} : Set FY)).toSubalgebra := by
    rw [hadj]; trivial
  rw [hsub] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hyW
  | algebraMap r => exact hall r
  | add x y _ _ hx hy => exact W.1.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact W.1.mul_mem _ _ hx hy

def PlaceRestriction₃ (hcomp : ∀ c : K', algebraMap FZ FY (algebraMap K' FZ c) = algebraMap K' FY c)
    (W : HPlace K' FY) (hne : W.1.comap (algebraMap FZ FY) ≠ ⊤) : HPlace K' FZ :=
  ⟨W.1.comap (algebraMap FZ FY), fun c => by
    rw [ValuationSubring.mem_comap, hcomp]; exact W.2.1 c, hne⟩

theorem exists_uniformizer_expansionOrder_pos {W : HPlace K' FY} {t : FY} {φ : FY →ₐ[K'] LaurentSeries K'}
    (hφ : PadicSections.V.IsLaurentExpansionAt W t φ) (V : HPlace K' FZ) (hV : V.1 = W.1.comap (algebraMap FZ FY)) :
    ∃ tV : FZ, IsUnif V tV ∧ 0 < ExpansionOrder φ (algebraMap FZ FY tV) := by
  have hcmp : ∀ a b : FZ, V.1.valuation a ≤ V.1.valuation b ↔
      W.1.valuation (algebraMap FZ FY a) ≤ W.1.valuation (algebraMap FZ FY b) := by
    intro a b; rw [hV]; exact comap_valuation_le_iff₄ W.1 a b
  have hinj : ∀ a : FZ, a ≠ 0 → algebraMap FZ FY a ≠ 0 := fun a ha => (map_ne_zero _).mpr ha
  obtain ⟨g, hg⟩ : ∃ g : FZ, g ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.mpr fun x _ => h x)
  have hg0 : g ≠ 0 := fun h => hg (h ▸ V.1.zero_mem)
  have hog : ExpansionOrder φ (algebraMap FZ FY g) < 0 := by
    have : ¬ V.1.valuation g ≤ V.1.valuation 1 := by
      rw [map_one, ValuationSubring.valuation_le_one_iff]; exact hg
    rw [hcmp, map_one, val_le_val_iff hφ (hinj g hg0) one_ne_zero, expansionOrder_one] at this
    omega
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ a : FZ, a ≠ 0 ∧ ExpansionOrder φ (algebraMap FZ FY a) = m :=
    ⟨(-(ExpansionOrder φ (algebraMap FZ FY g))).toNat, by omega, g⁻¹, inv_ne_zero hg0, by
      rw [map_inv₀, expansionOrder_inv φ (hinj g hg0)]; omega⟩
  classical
  obtain ⟨he0, tV, htV0, htV⟩ := Nat.find_spec hex
  refine ⟨tV, ⟨?_, ?_⟩, by rw [htV]; exact_mod_cast he0⟩
  · rw [← not_le]
    intro h
    have h' : V.1.valuation 1 ≤ V.1.valuation tV := by rwa [map_one]
    rw [hcmp, map_one, val_le_val_iff hφ one_ne_zero (hinj _ htV0), expansionOrder_one,
      htV] at h'
    omega
  · intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [map_zero]; exact zero_le
    rw [hcmp, val_le_val_iff hφ (hinj _ ha0) (hinj _ htV0), htV]
    have hpos : 0 < ExpansionOrder φ (algebraMap FZ FY a) := by
      have : ¬ V.1.valuation 1 ≤ V.1.valuation a := by rw [map_one]; exact not_le.mpr ha
      rw [hcmp, map_one, val_le_val_iff hφ one_ne_zero (hinj _ ha0), expansionOrder_one] at this
      omega
    have := Nat.find_min' hex (m := (ExpansionOrder φ (algebraMap FZ FY a)).toNat)
      ⟨by omega, a, ha0, by omega⟩
    omega

theorem expansionOrder_of_le {W : HPlace K' FY} {t : FY} {φ : FY →ₐ[K'] LaurentSeries K'}
    (hφ : PadicSections.V.IsLaurentExpansionAt W t φ) (V : HPlace K' FZ) (hV : V.1 = W.1.comap (algebraMap FZ FY))
    {a b : FZ} (ha : a ≠ 0) (hb : b ≠ 0) (h : V.1.valuation a ≤ V.1.valuation b) :
    ExpansionOrder φ (algebraMap FZ FY b) ≤ ExpansionOrder φ (algebraMap FZ FY a) := by
  rw [hV, comap_valuation_le_iff₄] at h
  exact (val_le_val_iff hφ ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb)).mp h

end Y
end PadicSections
