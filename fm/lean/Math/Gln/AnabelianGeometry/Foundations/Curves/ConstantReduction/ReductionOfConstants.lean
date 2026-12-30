import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ResidueSurjective

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem valuation_eq_one_of_mem_of_inv_mem₂₀ (A : ValuationSubring F) (y : F) (hy : y ≠ 0) (h1 : y ∈ A) (h2 : y⁻¹ ∈ A) :
    A.valuation y = 1 := by
  have a1 := (A.valuation_le_one_iff _).2 h1
  have a2 := (A.valuation_le_one_iff _).2 h2
  have hm : A.valuation y * A.valuation y⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hy, map_one]
  refine le_antisymm a1 ?_
  calc (1 : _) = A.valuation y * A.valuation y⁻¹ := hm.symm
    _ ≤ A.valuation y * 1 := mul_le_mul_right a2 _
    _ = A.valuation y := mul_one _

theorem valuation_algebraMap_lt_one_of_comap_eq₅ (w : ValuationSubring κ) (u : ValuationSubring F)
    (hu : u.comap (algebraMap κ F) = w) (x : κ) (hx : w.valuation x < 1) :
    u.valuation (algebraMap κ F x) < 1 := by
  have hxw : x ∈ w := (w.valuation_le_one_iff _).1 hx.le
  have hxu : algebraMap κ F x ∈ u := by rw [← hu] at hxw; exact hxw
  by_contra h
  push Not at h
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero] at h
    exact absurd h (not_le.2 zero_lt_one)
  have h1 : u.valuation (algebraMap κ F x) = 1 := le_antisymm ((u.valuation_le_one_iff _).2 hxu) h
  have hinv : (algebraMap κ F x)⁻¹ ∈ u := by
    rw [← u.valuation_le_one_iff, map_inv₀, h1, inv_one]
  rw [← map_inv₀] at hinv
  have hxi : x⁻¹ ∈ w := by rw [← hu]; exact hinv
  have a2 := (w.valuation_le_one_iff _).2 hxi
  rw [map_inv₀] at a2
  have hv : w.valuation x ≠ 0 := by simpa using hx0
  have := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 hv, hx⟩
  exact absurd a2 (not_le.2 this)

theorem valuation_algebraMap_eq_one_of_comap_eq₃ (w : ValuationSubring κ) (u : ValuationSubring F)
    (hu : u.comap (algebraMap κ F) = w) (x : κ) (hx : w.valuation x = 1) :
    u.valuation (algebraMap κ F x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact zero_ne_one hx
  have hxw : x ∈ w := (w.valuation_le_one_iff _).1 hx.le
  have hxi : x⁻¹ ∈ w := by
    rw [← w.valuation_le_one_iff, map_inv₀, hx, inv_one]
  have h1 : algebraMap κ F x ∈ u := by rw [← hu] at hxw; exact hxw
  have h2 : (algebraMap κ F x)⁻¹ ∈ u := by
    rw [← map_inv₀]; rw [← hu] at hxi; exact hxi
  exact valuation_eq_one_of_mem_of_inv_mem₂₀ u _ (by simpa using hx0) h1 h2

theorem rd_algebraMap_eq_of_valuation_sub_lt_one (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L)
    (hu : u.comap (algebraMap κ F) = w) (hloc : IsLocalHom rd)
    (hL : ∀ f : L, ∃ h : algebraMap L F f ∈ u, rd ⟨_, h⟩ = f)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (x : κ) (hxu : algebraMap κ F x ∈ u) (e : k) (hxe : w.valuation (x - algebraMap k κ e) < 1) :
    rd ⟨_, hxu⟩ = algebraMap k L e := by
  obtain ⟨he, hre⟩ := hL (algebraMap k L e)
  have hd : algebraMap κ F (x - algebraMap k κ e) ∈ u :=
    (u.valuation_le_one_iff _).1 (valuation_algebraMap_lt_one_of_comap_eq₅ w u hu _ hxe).le
  have hsplit : (⟨_, hxu⟩ : u) = ⟨_, hd⟩ + ⟨_, he⟩ := by
    apply Subtype.ext
    show algebraMap κ F x = algebraMap κ F (x - algebraMap k κ e) + algebraMap L F (algebraMap k L e)
    rw [hcomp, map_sub]
    ring
  have hz : rd ⟨_, hd⟩ = 0 := by
    by_contra hne
    have hu1 : IsUnit (⟨_, hd⟩ : u) := (isUnit_map_iff rd _).1 (Ne.isUnit hne)
    have := (u.valuation_eq_one_iff _).1 hu1
    exact absurd this (ne_of_lt (valuation_algebraMap_lt_one_of_comap_eq₅ w u hu _ hxe))
  rw [hsplit, map_add, hz, zero_add, hre]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
