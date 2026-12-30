import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.DivisibleTorsionGroups.PruferGenerator

noncomputable section

namespace PadicSections
namespace G

theorem exists_eq_nsmul_pruferInvPrime (l : ℕ) [Fact l.Prime] (x : PadicQuotientInt l) (hx : l • x = 0) :
    ∃ k : ℕ, x = k • pruferInvPrime l := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, nsmul_eq_mul, padicQuotientInt_mk_eq_zero_iff_norm_le_one] at hx
  set a : ℤ_[l] := ⟨(l : ℚ_[l]) * z, hx⟩ with ha
  obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range a
  have hn' : ‖a - n‖ < 1 := by
    rwa [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hn
  obtain ⟨b, hb⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 hn'
  have hb' : (l : ℚ_[l]) * z - n = l * (b : ℚ_[l]) := by
    have := congrArg (fun y : ℤ_[l] => (y : ℚ_[l])) hb
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_natCast] at this
    exact this
  have hl : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hz : z = (n : ℚ_[l]) / l + b := by
    field_simp
    linear_combination hb'
  refine ⟨n, ?_⟩
  have h1 : ((n : ℤ) : ℤ) • pruferInvPrime l = Submodule.Quotient.mk (((n : ℤ) : ℚ_[l]) / l) :=
    zsmul_t l n
  rw [natCast_zsmul] at h1
  rw [h1, hz, Submodule.Quotient.mk_add]
  have h0 : (Submodule.Quotient.mk (b : ℚ_[l]) : PadicQuotientInt l) = 0 :=
    (padicQuotientInt_mk_eq_zero_iff_norm_le_one l _).2 b.norm_le_one
  rw [h0, add_zero]
  push_cast
  rfl

theorem padicQuotientInt_exists_pow_nsmul_eq_zero (l : ℕ) [Fact l.Prime] (x : PadicQuotientInt l) : ∃ c : ℕ, (l ^ c) • x = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt ‖z‖ hl
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, nsmul_eq_mul, padicQuotientInt_mk_eq_zero_iff_norm_le_one, norm_mul, Nat.cast_pow,
    norm_pow, Padic.norm_p, inv_pow]
  have : (0 : ℝ) < (l : ℝ) ^ c := by positivity
  rw [inv_mul_le_iff₀ this, mul_one]
  exact hc.le

@[instance_reducible]
def pruferDivisibleBy (l : ℕ) [Fact l.Prime] : DivisibleBy (PadicQuotientInt l) ℤ where
  div x n := if h : n = 0 then 0 else Classical.choose (padicQuotientInt_exists_zsmul_eq l n h x)
  div_zero x := by simp
  div_cancel {n} x hn := by
    simp only [hn, dite_false]
    exact Classical.choose_spec (padicQuotientInt_exists_zsmul_eq l n hn x)

theorem exists_extension_pi_padicQuotientInt (l : ℕ) [Fact l.Prime] (r : ℕ) {M N : Type} [AddCommGroup M]
    [AddCommGroup N] (f : M →+ N) (hf : Function.Injective f) (g : M →+ (Fin r → PadicQuotientInt l)) :
    ∃ h : N →+ (Fin r → PadicQuotientInt l), h.comp f = g := by
  let _ := pruferDivisibleBy l
  exact (Module.Baer.of_divisible (Fin r → PadicQuotientInt l)).extension_property_addMonoidHom f hf g

end G
end PadicSections
