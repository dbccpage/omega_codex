import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.MahlerDivisibility
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem pow_dvd_of_norm_algebraMap_le {z : NormalClosureIntegers K} {d : ℕ} (h : ‖algebraMap (NormalClosureIntegers K) ℂ_[p] z‖ ≤ (p : ℝ)⁻¹ ^ d) : (p : NormalClosureIntegers K) ^ d ∣ z := by
  have p0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨(z : PadicAlgCl p) / (p : PadicAlgCl p) ^ d, Subring.mem_inf.2 ⟨?_, ?_⟩⟩, ?_⟩
  · exact IntermediateField.div_mem _ (Subring.mem_inf.1 z.2).1
      (pow_mem (natCast_mem _ p) d)
  · rw [Subring.mem_comap, C.Rec.mem_integers_iff_norm_le_one₅, map_div₀, map_pow, map_natCast, norm_div, norm_pow, Pow.norm_p,
      div_le_one (pow_pos (Pow.inv_p_pos p) d)]
    exact h
  · apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, Subring.coe_natCast]
    rw [mul_div_cancel₀ _ (pow_ne_zero d p0)]

end ArtinAllFieldsProofs.AnalyticPairing
