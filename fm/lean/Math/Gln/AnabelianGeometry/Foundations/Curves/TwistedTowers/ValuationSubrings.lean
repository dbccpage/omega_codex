import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections.G.ValuationComapEquiv

open PadicSections.B

section V

variable {F F' : Type} [Field F] [Field F'] (e : F ≃+* F')

theorem vle (A : ValuationSubring F) (x y : F') :
    (A.comap e.symm.toRingHom).valuation x ≤ (A.comap e.symm.toRingHom).valuation y ↔
      A.valuation (e.symm x) ≤ A.valuation (e.symm y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    refine ⟨⟨e.symm a, ValuationSubring.mem_comap.1 ha⟩, ?_⟩
    rw [← h]; simp
  · rintro ⟨⟨b, hb⟩, h⟩
    refine ⟨⟨e b, ValuationSubring.mem_comap.2 (by simpa using hb)⟩, ?_⟩
    apply e.symm.injective
    rw [← h]; simp

theorem vlt (A : ValuationSubring F) (x y : F') :
    (A.comap e.symm.toRingHom).valuation x < (A.comap e.symm.toRingHom).valuation y ↔
      A.valuation (e.symm x) < A.valuation (e.symm y) := by
  rw [← not_le, ← not_le, vle]

theorem veq (A : ValuationSubring F) (x y : F') :
    (A.comap e.symm.toRingHom).valuation x = (A.comap e.symm.toRingHom).valuation y ↔
      A.valuation (e.symm x) = A.valuation (e.symm y) := by
  rw [le_antisymm_iff, le_antisymm_iff, vle, vle]

theorem comap_valuation_le_one_iff₂ (A : ValuationSubring F) (x : F') :
    (A.comap e.symm.toRingHom).valuation x ≤ 1 ↔ A.valuation (e.symm x) ≤ 1 := by
  have h := vle e A x 1
  rwa [map_one, map_one, map_one] at h

theorem comap_valuation_lt_one_iff₁₄ (A : ValuationSubring F) (x : F') :
    (A.comap e.symm.toRingHom).valuation x < 1 ↔ A.valuation (e.symm x) < 1 := by
  have h := vlt e A x 1
  rwa [map_one, map_one, map_one] at h

theorem comap_symm_valuation_le_zpow_iff (A : ValuationSubring F) (x y : F') (n : ℤ) :
    (A.comap e.symm.toRingHom).valuation x ≤ (A.comap e.symm.toRingHom).valuation y ^ n ↔
      A.valuation (e.symm x) ≤ A.valuation (e.symm y) ^ n := by
  rw [← map_zpow₀, ← map_zpow₀, vle, map_zpow₀]

theorem comap_symm_valuation_eq_zpow_iff (A : ValuationSubring F) (x y : F') (n : ℤ) :
    (A.comap e.symm.toRingHom).valuation x = (A.comap e.symm.toRingHom).valuation y ^ n ↔
      A.valuation (e.symm x) = A.valuation (e.symm y) ^ n := by
  rw [← map_zpow₀, ← map_zpow₀, veq, map_zpow₀]

theorem comap_comap_symm (A : ValuationSubring F) :
    (A.comap e.symm.toRingHom).comap e.toRingHom = A := by
  ext x; simp [ValuationSubring.mem_comap]

end V

end PadicSections.G.ValuationComapEquiv
