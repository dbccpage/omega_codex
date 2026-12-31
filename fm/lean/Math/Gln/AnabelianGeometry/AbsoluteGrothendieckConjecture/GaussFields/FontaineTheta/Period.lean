import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.Naturality

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

theorem periodGeneratesKernelModSq_holds : periodGeneratesKernelModSq R p := by
  intro ξ ε hT hξ hε hζ hω0 hωgen
  set ε₁ := (_root_.frobeniusEquiv (PreTilt R p) p).symm ε with hε₁
  set ω := ∑ i ∈ Finset.range p, teichmuller p ε₁ ^ i with hω
  have hpow : teichmuller p ε₁ ^ p = teichmuller p ε := by
    rw [← map_pow]
    congr 1
    have := (_root_.frobeniusEquiv (PreTilt R p) p).apply_symm_apply ε
    rwa [_root_.frobeniusEquiv_apply, frobenius_def] at this
  have ht : teichmuller p ε - 1 = (teichmuller p ε₁ - 1) * ω := by
    rw [hω, mul_comm, geom_sum_mul, hpow]
  have hθt : fontaineTheta R p (teichmuller p ε - 1) = 0 := by
    rw [map_sub, fontaineTheta_teichmuller, hε, map_one, sub_self]
  have hθω : fontaineTheta R p ω = 0 := by
    have h1 : fontaineTheta R p (teichmuller p ε₁ - 1) * fontaineTheta R p ω = 0 := by
      rw [← map_mul, ← ht, hθt]
    rw [map_sub, fontaineTheta_teichmuller, map_one] at h1
    exact (mem_nonZeroDivisors_iff.mp hζ).1 _ h1
  have hωg : af1_IsKerGen R p ω := ⟨hθω, hωgen⟩
  have hkω := af1_KerTheta_thm R p ω hT hωg
  have hkξ := af1_KerTheta_thm R p ξ hT hξ
  obtain ⟨c, hc⟩ : ∃ c, c * ξ = ω :=
    Ideal.mem_span_singleton'.mp (by rw [← hkξ, RingHom.mem_ker]; exact hθω)
  obtain ⟨d, hd⟩ : ∃ d, d * ω = ξ :=
    Ideal.mem_span_singleton'.mp (by rw [← hkω, RingHom.mem_ker]; exact hξ.1)
  have hnzd := wittVector_mem_nonZeroDivisors_of_coeff_zero R p ω hω0
  have hcd : c * d = 1 := by
    have h2 : (1 - c * d) * ω = 0 := by linear_combination (-1) * hc - c * hd
    exact (sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hnzd).2 _ h2)).symm
  refine ⟨hθt, c * (teichmuller p ε₁ - 1), by linear_combination ht - (teichmuller p ε₁ - 1) * hc, ?_⟩
  have hu : fontaineTheta R p c * fontaineTheta R p d = 1 := by rw [← map_mul, hcd, map_one]
  refine ⟨⟨fontaineTheta R p c, fontaineTheta R p d, hu, by rw [mul_comm]; exact hu⟩, ?_⟩
  rw [map_mul, map_sub, fontaineTheta_teichmuller, map_one]

end

end AbsoluteGrothendieck.GaussFields.H1
