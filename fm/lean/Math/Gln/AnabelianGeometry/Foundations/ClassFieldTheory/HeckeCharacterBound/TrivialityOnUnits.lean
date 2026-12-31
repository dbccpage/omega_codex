import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterBound.LocalConstantIdeles

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace HeckeTrivialOnUnits

open LocalConstantIdele

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem res {R : Type} [CommMonoid R] (M : Finset (B.HPlace ka K)) (v0 : B.HPlace ka K)
    (hv0 : v0 ∈ M) (hdeg : ∀ P ∈ M, P.deg = 1) (ψ : Ide ka K →* Rˣ) (hψ : IsHecke M ψ) (γ : kaˣ)
    (hγ : ∀ c : kaˣ, c ∈ Subgroup.zpowers γ) (hloc : ∀ w ∈ M.erase v0, ψ (localConstantIdele₂ w γ) = 1)
    (u : Ide ka K) (hu : ∀ w : B.HPlace ka K, w.1.valuation (((u : B.HPlace ka K → Kˣ) w : K)) = 1) :
    ψ u = 1 := by
  have hloc' : ∀ w ∈ M.erase v0, ∀ c : kaˣ, ψ (localConstantIdele₂ w c) = 1 := by
    intro w hw c
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hγ c)
    rw [localConstantIdele_zpow, map_zpow, hloc w hw, one_zpow]
  have hZ : ∀ (T : Finset (B.HPlace ka K)) (c : B.HPlace ka K → kaˣ), T ⊆ M.erase v0 →
      ψ (LocalConstantIdele₃ T c) = 1 := by
    intro T c
    induction T using Finset.induction_on with
    | empty => intro _; rw [Zc_empty_eq_one, map_one]
    | insert a T ha ih =>
      intro hT
      rw [Zc_insert_eq_locC_mul ha, map_mul, hloc' a (hT (Finset.mem_insert_self a T)),
        ih ((Finset.subset_insert a T).trans hT), one_mul]
  have hc : ∀ w : B.HPlace ka K, ∃ c : kaˣ, w ∈ M →
      w.1.valuation (((u : B.HPlace ka K → Kˣ) w : K) - algebraMap ka K c) < 1 := by
    intro w
    by_cases hw : w ∈ M
    · obtain ⟨c, hc⟩ := DegreeOneResidueConstant.cst_of_deg1 w (hdeg w hw) _ (le_of_eq (hu w))
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [map_zero, sub_zero, hu w] at hc
        exact lt_irrefl _ hc
      exact ⟨Units.mk0 c hc0, fun _ => by simpa using hc⟩
    · exact ⟨1, fun h => absurd h hw⟩
  choose c hc using hc
  set y : Ide ka K := diagonalConstantIdele₂ (c v0) * LocalConstantIdele₃ (M.erase v0) (fun w => c w / c v0) with hydef
  have hy : ∀ w, ((y : B.HPlace ka K → Kˣ) w) =
      cK (c v0) * (if w ∈ M.erase v0 then cK (c w / c v0) else 1) := fun w => rfl
  have hyM : ∀ w ∈ M, ((y : B.HPlace ka K → Kˣ) w) = cK (c w) := by
    intro w hw
    rw [hy]
    by_cases h : w = v0
    · subst h; simp
    · rw [if_pos (Finset.mem_erase.2 ⟨h, hw⟩), ← map_mul]
      congr 1
      rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel, mul_one]
  have hyv : ∀ w : B.HPlace ka K, w.1.valuation (((y : B.HPlace ka K → Kˣ) w : K)) = 1 := by
    intro w; rw [hy]; split_ifs <;> simp [valuation_cK_eq_one]
  have h1 : ψ (u * y⁻¹) = 1 := by
    apply hψ.2.2
    · intro w
      show w.1.valuation ((((u : B.HPlace ka K → Kˣ) w * ((y : B.HPlace ka K → Kˣ) w)⁻¹ : Kˣ)) : K) = 1
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hu w, hyv w]; simp
    · intro w hw
      show w.1.valuation ((((u : B.HPlace ka K → Kˣ) w * ((y : B.HPlace ka K → Kˣ) w)⁻¹ : Kˣ) : K) - 1) < 1
      rw [hyM w hw]
      have hne : algebraMap ka K (c w : ka) ≠ 0 := by simp
      have e : (((u : B.HPlace ka K → Kˣ) w * (cK (c w))⁻¹ : Kˣ) : K) - 1 =
          (((u : B.HPlace ka K → Kˣ) w : K) - algebraMap ka K (c w)) * ((cK (c w) : Kˣ) : K)⁻¹ := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, val_constUnit_eq_algebraMap, sub_mul, mul_inv_cancel₀ hne]
      rw [e, map_mul, map_inv₀, valuation_cK_eq_one, inv_one, mul_one]
      exact hc w hw
  have h2 : ψ y = 1 := by
    rw [hydef, map_mul, hZ _ _ subset_rfl, mul_one]
    exact hψ.2.1 _ ⟨cK (c v0), fun _ => rfl⟩
  have : u = (u * y⁻¹) * y := by group
  rw [this, map_mul, h1, h2, one_mul]

end HeckeTrivialOnUnits
end FunctionFieldLFunctionRoots
end G
end PadicSections
