import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.PadicLimit

noncomputable section

namespace PadicSections
namespace G

theorem prufer_end_eq_smul : PruferEndEqSmul := by
  intro l _ f
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  choose y hy using fun c => Submodule.Quotient.mk_surjective _ (f (pruferInvPow l c))
  have hint : ∀ c, ∃ b : ℤ_[l], (b : ℚ_[l]) = (l : ℚ_[l]) ^ c * y c := by
    intro c
    rw [← padicQuotientInt_mk_eq_zero_iff_exists]
    have h0 : (l ^ c : ℕ) • pruferInvPow l c = 0 := by
      rw [pruferInvPow, padicQuotientInt_nsmul_mk, padicQuotientInt_mk_eq_zero_iff_exists]
      refine ⟨1, ?_⟩
      have hlc : (l : ℚ_[l]) ^ c ≠ 0 := pow_ne_zero _ hl0
      push_cast
      rw [mul_inv_cancel₀ hlc]
    have e : ((l : ℚ_[l]) ^ c) = ((l ^ c : ℕ) : ℚ_[l]) := by push_cast; rfl
    rw [e, ← padicQuotientInt_nsmul_mk, hy, ← map_nsmul, h0, map_zero]
  choose a ha using hint
  have hstep : ∀ c, a (c + 1) - a c ∈ Ideal.span {(l : ℤ_[l]) ^ c} := by
    intro c
    have h1 : l • pruferInvPow l (c + 1) = pruferInvPow l c := by
      rw [pruferInvPow, padicQuotientInt_nsmul_mk, pruferInvPow]
      congr 1
      field_simp
      ring
    have h2 : (Submodule.Quotient.mk ((l : ℚ_[l]) * y (c + 1)) : PadicQuotientInt l) =
        Submodule.Quotient.mk (y c) := by
      rw [← padicQuotientInt_nsmul_mk, hy, hy, ← map_nsmul, h1]
    obtain ⟨β, hβ⟩ := (padicQuotientInt_mk_eq_mk_iff l _ _).1 h2
    rw [Ideal.mem_span_singleton']
    refine ⟨β, ?_⟩
    apply Subtype.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_natCast]
    rw [hβ, ha, ha]
    ring
  obtain ⟨A, hA⟩ := padicInt_exists_limit_sub_mem_span_pow l a hstep
  refine ⟨A, fun x => ?_⟩
  obtain ⟨c, n, rfl⟩ := exists_eq_nsmul_pruferInvPow l x
  rw [map_nsmul, smul_comm]
  congr 1
  rw [← hy, pruferInvPow, ← Submodule.Quotient.mk_smul, padicQuotientInt_mk_eq_mk_iff]
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (hA c)
  refine ⟨-e, ?_⟩
  have he' : (e : ℚ_[l]) * (l : ℚ_[l]) ^ c = (A : ℚ_[l]) - (a c : ℚ_[l]) := by
    have := congrArg (fun t : ℤ_[l] => (t : ℚ_[l])) he
    simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_natCast] at this
    exact this
  have hlc : (l : ℚ_[l]) ^ c ≠ 0 := pow_ne_zero _ hl0
  have hy' : y c = (a c : ℚ_[l]) * ((l : ℚ_[l]) ^ c)⁻¹ := by
    rw [ha c, mul_comm, ← mul_assoc, inv_mul_cancel₀ hlc, one_mul]
  rw [hy', Algebra.smul_def]
  show -(e : ℚ_[l]) = (a c : ℚ_[l]) * ((l : ℚ_[l]) ^ c)⁻¹ - (A : ℚ_[l]) * ((l : ℚ_[l]) ^ c)⁻¹
  rw [← sub_mul, show (a c : ℚ_[l]) - A = -((e : ℚ_[l]) * (l : ℚ_[l]) ^ c) by linear_combination he',
    neg_mul, mul_assoc, mul_inv_cancel₀ hlc, mul_one]

end G
end PadicSections
