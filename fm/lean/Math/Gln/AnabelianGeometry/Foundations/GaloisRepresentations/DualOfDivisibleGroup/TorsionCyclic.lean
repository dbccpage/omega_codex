import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.PadicLimit

noncomputable section

namespace PadicSections
namespace G

theorem pow_nsmul_pruferInvPow (l : ℕ) [Fact l.Prime] (c : ℕ) : (l ^ c) • pruferInvPow l c = 0 := by
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  rw [pruferInvPow, padicQuotientInt_nsmul_mk, padicQuotientInt_mk_eq_zero_iff_exists]
  refine ⟨1, ?_⟩
  push_cast
  rw [mul_inv_cancel₀ (pow_ne_zero _ hl0)]

theorem sub_toZModPow_val_mem_span_pow (l : ℕ) [Fact l.Prime] (c : ℕ) (a : ℤ_[l]) :
    a - ((PadicInt.toZModPow c a).val : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ c} := by
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
    sub_self]

theorem smul_pruferInvPow_eq_toZModPow_val_nsmul (l : ℕ) [Fact l.Prime] (c : ℕ) (a : ℤ_[l]) :
    a • pruferInvPow l c = (PadicInt.toZModPow c a).val • pruferInvPow l c := by
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (sub_toZModPow_val_mem_span_pow l c a)
  have ha : a = ((PadicInt.toZModPow c a).val : ℤ_[l]) + e * (l : ℤ_[l]) ^ c := by
    rw [he]; ring
  conv_lhs => rw [ha]
  rw [add_smul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ_[l] (l ^ c), pow_nsmul_pruferInvPow,
    smul_zero, add_zero, Nat.cast_smul_eq_nsmul]

theorem eq_zero_of_smul_padicQuotientInt_eq_zero (l : ℕ) [Fact l.Prime] (a : ℤ_[l]) (h : ∀ d : PadicQuotientInt l, a • d = 0) :
    a = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro c
  have h1 := h (pruferInvPow l c)
  rw [smul_pruferInvPow_eq_toZModPow_val_nsmul] at h1
  rw [map_zero]
  have h2 : (PadicInt.toZModPow c a).val • pruferInvPow l c = 0 := h1
  rw [pruferInvPow, padicQuotientInt_nsmul_mk, padicQuotientInt_mk_eq_zero_iff_exists] at h2
  obtain ⟨b, hb⟩ := h2
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hlc : (l : ℚ_[l]) ^ c ≠ 0 := pow_ne_zero _ hl0
  have e : ((PadicInt.toZModPow c a).val : ℤ_[l]) = b * (l : ℤ_[l]) ^ c := by
    apply Subtype.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
    rw [hb, mul_assoc, inv_mul_cancel₀ hlc, mul_one]
  have : ((PadicInt.toZModPow c a).val : ℤ_[l]) ∈ RingHom.ker (PadicInt.toZModPow (p := l) c) := by
    rw [PadicInt.ker_toZModPow]
    exact Ideal.mem_span_singleton'.mpr ⟨b, e.symm⟩
  rw [RingHom.mem_ker, map_natCast, ZMod.natCast_zmod_val] at this
  exact this

theorem eq_zero_of_val_nsmul_pruferInvPow_eq_zero (l : ℕ) [Fact l.Prime] (c : ℕ) (k : ZMod (l ^ c))
    (h : k.val • pruferInvPow l c = 0) : k = 0 := by
  rw [pruferInvPow, padicQuotientInt_nsmul_mk, padicQuotientInt_mk_eq_zero_iff_exists] at h
  obtain ⟨b, hb⟩ := h
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hlc : (l : ℚ_[l]) ^ c ≠ 0 := pow_ne_zero _ hl0
  have e : ((k.val : ℕ) : ℤ_[l]) = b * (l : ℤ_[l]) ^ c := by
    apply Subtype.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
    rw [hb, mul_assoc, inv_mul_cancel₀ hlc, mul_one]
  have : ((k.val : ℕ) : ℤ_[l]) ∈ RingHom.ker (PadicInt.toZModPow (p := l) c) := by
    rw [PadicInt.ker_toZModPow]
    exact Ideal.mem_span_singleton'.mpr ⟨b, e.symm⟩
  rw [RingHom.mem_ker, map_natCast, ZMod.natCast_zmod_val] at this
  exact this

theorem exists_eq_nsmul_pruferInvPow_of_pow_nsmul_eq_zero (l : ℕ) [Fact l.Prime] (c : ℕ) (d : PadicQuotientInt l) (hd : (l ^ c) • d = 0) :
    ∃ n : ℕ, d = n • pruferInvPow l c := by
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hlc : (l : ℚ_[l]) ^ c ≠ 0 := pow_ne_zero _ hl0
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  rw [padicQuotientInt_nsmul_mk, padicQuotientInt_mk_eq_zero_iff_exists] at hd
  obtain ⟨b, hb⟩ := hd
  refine ⟨(PadicInt.toZModPow c b).val, ?_⟩
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (sub_toZModPow_val_mem_span_pow l c b)
  rw [pruferInvPow, padicQuotientInt_nsmul_mk, padicQuotientInt_mk_eq_mk_iff]
  refine ⟨e, ?_⟩
  have he' : (e : ℚ_[l]) * (l : ℚ_[l]) ^ c = (b : ℚ_[l]) - ((PadicInt.toZModPow c b).val : ℚ_[l]) := by
    have := congrArg (fun t : ℤ_[l] => (t : ℚ_[l])) he
    simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_natCast] at this
    exact this
  rw [hb] at he'
  push_cast at he'
  field_simp
  linear_combination he'

end G
end PadicSections
