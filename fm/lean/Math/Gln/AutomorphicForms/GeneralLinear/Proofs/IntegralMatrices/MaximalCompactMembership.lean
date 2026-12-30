import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaximalCompactMembership₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

variable {k : Type} [Field k] [NumberField k] (v : Pl k)

theorem le_exp_neg_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le'
  · rw [← WithZero.exp_log hx] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

theorem exp_neg_one_lt : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem valued_entry_le_one_and_det_of_mem_maximalCompact {n : ℕ} {g : GL (Fin n) (v.adicCompletion k)} (hg : g ∈ KO v n) :
    (∀ i j, Valued.v (g.val i j) ≤ 1) ∧ Valued.v g.val.det = 1 := by
  obtain ⟨h, rfl⟩ := hg
  refine ⟨fun i j => ?_, ?_⟩
  · have := (h.val i j).2
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at this
    simpa using this
  · have h1 : (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype h).val.det
        = ((h.val.det : v.adicCompletionIntegers k) : v.adicCompletion k) := by
      have := (RingHom.map_det (v.adicCompletionIntegers k).subtype h.val)
      rw [ValuationSubring.subtype_apply] at this
      rw [this]; rfl
    have h2 : (h.val.det) * (h⁻¹.val.det) = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    have h3 : Valued.v ((h.val.det : v.adicCompletionIntegers k) : v.adicCompletion k) *
        Valued.v ((h⁻¹.val.det : v.adicCompletionIntegers k) : v.adicCompletion k) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, h2]; simp
    have a1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (h.val.det).2
    have a2 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (h⁻¹.val.det).2
    rw [h1]
    by_contra hne
    have : Valued.v ((h.val.det : v.adicCompletionIntegers k) : v.adicCompletion k) < 1 := lt_of_le_of_ne a1 hne
    have := mul_lt_one_of_lt_of_le this a2
    rw [h3] at this
    exact lt_irrefl _ this

theorem mem_maximalCompact_of_valued_entry_le_one {n : ℕ} {g : GL (Fin n) (v.adicCompletion k)} (h1 : ∀ i j, Valued.v (g.val i j) ≤ 1)
    (h2 : Valued.v g.val.det = 1) : g ∈ KO v n := by
  let M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) := fun i j =>
    ⟨g.val i j, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h1 i j)⟩
  have hM : M.map (v.adicCompletionIntegers k).subtype = g.val := by ext i j; rfl
  have hd : ((M.det : v.adicCompletionIntegers k) : v.adicCompletion k) = g.val.det := by
    have := (RingHom.map_det (v.adicCompletionIntegers k).subtype M)
    rw [ValuationSubring.subtype_apply] at this
    rw [this]; exact congrArg _ hM
  have hne : g.val.det ≠ 0 := by
    intro h0; rw [h0, map_zero] at h2; exact zero_ne_one h2
  have hu : IsUnit M.det := by
    refine IsUnit.of_mul_eq_one (⟨(g.val.det)⁻¹, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by rw [map_inv₀, h2, inv_one])⟩) ?_
    apply Subtype.ext
    rw [MulMemClass.coe_mul, hd]
    exact mul_inv_cancel₀ hne
  refine ⟨Matrix.nonsingInvUnit M hu, ?_⟩
  apply Units.ext
  ext i j
  rfl

end GeneralLinearForms.Proofs₂.MaximalCompactMembership₂
