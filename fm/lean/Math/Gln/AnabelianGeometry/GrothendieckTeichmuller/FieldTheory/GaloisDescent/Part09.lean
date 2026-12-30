import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

open Polynomial

private theorem mem_kk_iff_isAlgebraic (x : ℂ) : x ∈ kk ↔ IsAlgebraic ℚ x :=
  mem_algebraicClosure_iff

private theorem ex_one_div_pow_eq_one (N : ℕ) (hN : 0 < N) : ex (1 / N) ^ N = 1 := by
  unfold ex
  rw [← Complex.exp_nat_mul]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℂ) * (2 * Real.pi * Complex.I * ((1 / (N : ℝ) : ℝ) : ℂ)) = 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [this, Complex.exp_two_pi_mul_I]

theorem galoisAlgebraFact6_holds : GaloisAlgebraFact6 := by
  intro S T T0 b N k w i R o hP hS
  have hb : b ∈ kk := hS hP.mem
  have hTk : T ⊆ kk := by
    intro z hz
    rw [hP.hT] at hz
    have h1 : z ^ N ∈ kk := by
      have := kk.sub_mem (hS hz) hb
      simpa using this
    rw [mem_kk_iff_isAlgebraic] at h1
    show z ∈ kk
    rw [mem_kk_iff_isAlgebraic]
    exact IsAlgebraic.of_pow hP.pos h1
  have hTf : T.Finite := by
    refine Set.Finite.subset (hP.fin.biUnion fun s _ =>
      (Multiset.toFinset (nthRoots N (s - b))).finite_toSet) ?_
    intro z hz
    rw [hP.hT] at hz
    simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
    refine ⟨b + z ^ N, hz, ?_⟩
    rw [mem_nthRoots hP.pos]
    ring
  refine ⟨⟨hTf, hTk⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hP.hT0]; exact hTf.sdiff
  · rw [hP.hT0]; exact fun z hz => hTk hz.1
  · apply kk.pow_mem
    rw [mem_kk_iff_isAlgebraic, isAlgebraic_iff_isIntegral]
    refine IsIntegral.of_pow hP.pos ?_
    rw [ex_one_div_pow_eq_one N hP.pos]
    exact isIntegral_one

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
