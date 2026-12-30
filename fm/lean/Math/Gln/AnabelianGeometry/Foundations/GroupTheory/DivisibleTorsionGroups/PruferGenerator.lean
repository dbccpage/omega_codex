import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Defs

noncomputable section

namespace PadicSections
namespace G

theorem padicQuotientInt_mk_eq_zero_iff_norm_le_one (l : ℕ) [Fact l.Prime] (z : ℚ_[l]) :
    (Submodule.Quotient.mk z : PadicQuotientInt l) = 0 ↔ ‖z‖ ≤ 1 := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    simpa [PadicInt.algebraMap_apply] using a.norm_le_one
  · intro h
    exact ⟨(⟨z, h⟩ : ℤ_[l]), rfl⟩

theorem padicQuotientInt_exists_zsmul_eq (l : ℕ) [Fact l.Prime] (n : ℤ) (hn : n ≠ 0) (x : PadicQuotientInt l) :
    ∃ y : PadicQuotientInt l, n • y = x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨Submodule.Quotient.mk (z / (n : ℚ_[l])), ?_⟩
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  have hn' : (n : ℚ_[l]) ≠ 0 := by exact_mod_cast hn
  rw [zsmul_eq_mul]
  field_simp

def pruferInvPrime (l : ℕ) [Fact l.Prime] : PadicQuotientInt l :=
  Submodule.Quotient.mk (1 / (l : ℚ_[l]))

theorem zsmul_t (l : ℕ) [Fact l.Prime] (k : ℤ) :
    k • pruferInvPrime l = Submodule.Quotient.mk ((k : ℚ_[l]) / l) := by
  rw [pruferInvPrime, ← Submodule.Quotient.mk_smul, zsmul_eq_mul]
  congr 1
  ring

theorem prime_smul_pruferInvPrime (l : ℕ) [Fact l.Prime] : (l : ℤ) • pruferInvPrime l = 0 := by
  rw [zsmul_t, padicQuotientInt_mk_eq_zero_iff_norm_le_one]
  have hl : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have : ((l : ℤ) : ℚ_[l]) / l = 1 := by push_cast; exact div_self hl
  rw [this, norm_one]

theorem dvd_of_zsmul_pruferInvPrime_eq_zero (l : ℕ) [Fact l.Prime] (k : ℤ) (hk : k • pruferInvPrime l = 0) :
    (l : ℤ) ∣ k := by
  rw [zsmul_t, padicQuotientInt_mk_eq_zero_iff_norm_le_one, norm_div, Padic.norm_p] at hk
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hl0 : (0 : ℝ) < l := by linarith
  have h1 : ‖(k : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
    rw [div_inv_eq_mul] at hk
    rw [Nat.cast_one, zpow_neg_one]
    rw [← one_div, le_div_iff₀ hl0]
    exact hk
  have := (Padic.norm_int_le_pow_iff_dvd k 1).1 h1
  simpa using this

end G
end PadicSections
