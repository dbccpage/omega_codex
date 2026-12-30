import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdditiveCharacterNonzeroConstants
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

theorem archAddChar_half_inv_finrank_eq_neg_one (k : Type) [Field k] [NumberField k] :
    ee (algebraMap ℝ (EE k) (1 / (2 * (Module.finrank ℚ k : ℝ)))) = -1 := by
  have hd : (Module.finrank ℚ k : ℝ) ≠ 0 := by
    have : 0 < Module.finrank ℚ k := Module.finrank_pos
    positivity
  unfold ee
  rw [Algebra.trace_algebraMap, mixedEmbedding.finrank, nsmul_eq_mul]
  have e : (Module.finrank ℚ k : ℝ) * (1 / (2 * (Module.finrank ℚ k : ℝ))) = 1 / 2 := by field_simp
  rw [e]
  have e2 : 2 * (Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = Real.pi * I := by push_cast; ring
  rw [e2, Complex.exp_pi_mul_I]

theorem main : GeneralLinearForms.AdelicAnalysis.St_bas → GeneralLinearForms.AdelicAnalysis.St_psi → DatumConstantsNeZero := by
  intro hbas hpsi k k' _ _ _ _ _ X
  have key : X.c * X.θ ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ : ∃ x : Ad k, x = infiniteInclusion (algebraMap ℝ (EE k) (1 / (2 * (Module.finrank ℚ k : ℝ)))) := ⟨_, rfl⟩
    have h1 := X.hψ x
    rw [h0, map_zero, zero_mul] at h1
    have h2 : psi (0 : Ad k') = 1 := by
      have := (hpsi k').2.2.2.1 0
      rwa [map_zero] at this
    have hI : IsIntegralAdele₂ x := by
      intro v
      rw [hx, ((hbas k).infiniteEmbeddingComponents _).2 v]
      simp
    have h3 := (hpsi k).2.2.2.2 x hI
    rw [← h1, h2, hx, ((hbas k).infiniteEmbeddingComponents _).1, archAddChar_half_inv_finrank_eq_neg_one] at h3
    norm_num at h3
  exact ⟨left_ne_zero_of_mul key, right_ne_zero_of_mul key⟩

end GeneralLinearForms.Proofs₂.AdditiveCharacterNonzeroConstants
