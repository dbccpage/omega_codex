import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem zpow_le_zpow_of_le_one_of_ne_zero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (h0 : γ ≠ 0) (h1 : γ ≤ 1)
    {a b : ℤ} (hab : a ≤ b) : γ ^ b ≤ γ ^ a := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  rw [hn, zpow_add₀ h0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' h1 n)

theorem og_mono₂ {v : B.HPlace ka K} {x : K} {k k' : ℤ} (h : Og v x k) (hk : k' ≤ k) : Og v x k' := by
  intro t ht
  exact (h t ht).trans (zpow_le_zpow_of_le_one_of_ne_zero (B.Voc_unif_ne_zero v ht) ht.1.le hk)

theorem og_zero₂ (v : B.HPlace ka K) (k : ℤ) : Og v 0 k := by
  intro t ht; simp

theorem og_add₂ {v : B.HPlace ka K} {x y : K} {k : ℤ} (hx : Og v x k) (hy : Og v y k) : Og v (x + y) k := by
  intro t ht
  exact (v.1.valuation.map_add x y).trans (max_le (hx t ht) (hy t ht))

theorem og_mul_of_valuation_le_one {v : B.HPlace ka K} {x y : K} {k : ℤ} (hx : Og v x k) (hy : v.1.valuation y ≤ 1) :
    Og v (y * x) k := by
  intro t ht
  rw [map_mul]
  exact (mul_le_of_le_one_left' hy).trans (hx t ht)

theorem og_neg {v : B.HPlace ka K} {x : K} {k : ℤ} (hx : Og v x k) : Og v (-x) k := by
  intro t ht; rw [Valuation.map_neg]; exact hx t ht

def ideleCongruenceSubgroup (f : B.HDiv ka K) : Subgroup (Ide ka K) where
  carrier := {x | IsUnitAtAllPlaces x ∧ ∀ v, Og v (ideleComponentFamily x v - 1) (f v)}
  one_mem' := ⟨fun v => by simp, fun v => by simpa [ideleComponentFamily] using og_zero₂ v (f v)⟩
  mul_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have h1 := hx1 v; have h2 := hy1 v
      simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, map_mul] at *
      rw [h1, h2, one_mul]
    · have e : ideleComponentFamily (x * y) v - 1 = ideleComponentFamily x v * (ideleComponentFamily y v - 1) + (ideleComponentFamily x v - 1) := by
        simp only [ideleComponentFamily, Subgroup.coe_mul, Pi.mul_apply, Units.val_mul]; ring
      rw [e]
      exact og_add₂ (og_mul_of_valuation_le_one (hy2 v) (le_of_eq (hx1 v))) (hx2 v)
  inv_mem' := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have h1 := hx1 v
      simp only [Subgroup.coe_inv, Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀] at *
      rw [h1, inv_one]
    · have hne : ideleComponentFamily x v ≠ 0 := Units.ne_zero _
      have e : ideleComponentFamily x⁻¹ v - 1 = (ideleComponentFamily x v)⁻¹ * (-(ideleComponentFamily x v - 1)) := by
        simp only [ideleComponentFamily, Subgroup.coe_inv, Pi.inv_apply, Units.val_inv_eq_inv_val]
        field_simp
        ring
      rw [e]
      refine og_mul_of_valuation_le_one (og_neg (hx2 v)) ?_
      have h1 := hx1 v
      simp only [ideleComponentFamily, map_inv₀]
      rw [show v.1.valuation ((x : B.HPlace ka K → Kˣ) v : K) = 1 from h1, inv_one]

theorem UD_eq_ideleCongruenceSubgroup (f : B.HDiv ka K) : UnitIdelesOneModDivisor f = ideleCongruenceSubgroup f := by
  apply le_antisymm
  · exact (Subgroup.closure_le _).2 fun x hx => hx
  · intro x hx; exact Subgroup.subset_closure hx

theorem mem_UD_iff {f : B.HDiv ka K} {x : Ide ka K} :
    x ∈ UnitIdelesOneModDivisor f ↔ IsUnitAtAllPlaces x ∧ ∀ v, Og v (ideleComponentFamily x v - 1) (f v) := by
  rw [UD_eq_ideleCongruenceSubgroup]; rfl

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
