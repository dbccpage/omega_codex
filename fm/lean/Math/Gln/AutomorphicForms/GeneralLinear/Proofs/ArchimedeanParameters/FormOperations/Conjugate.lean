import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.SquareIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.ConjugateCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.WhittakerComplexConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem conj_addChar₂ {𝕜 : Type} [RCLike 𝕜] (x : 𝕜) : conj (ek x) = ek (-x) := by
  unfold ek
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_neg, Complex.conj_natCast, Complex.ofReal_neg]
  rw [show (starRingEnd ℂ) (2 : ℂ) = 2 from Complex.conj_ofNat 2]
  ring

theorem wt_conj {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {c : 𝕜} {W : GL (Fin n) 𝕜 → ℂ} (h : IsWhittakerTypeWithGauges c W) : IsWhittakerTypeWithGauges (-c) fun g => conj (W g) := by
  obtain ⟨h1, h2, r, B, M, h3⟩ := h
  refine ⟨Complex.continuous_conj.comp h1, fun y g hy => ?_, r, B, M, fun g C hC hg N y t o hy ho => ?_⟩
  · show conj (W (y * g)) = ek (-c * sup 0 y) * conj (W g)
    rw [h2 y g hy, map_mul, conj_addChar₂, neg_mul]
  · have := h3 g C hC hg N y t o hy ho
    simpa [RCLike.norm_conj] using this

theorem main : AdelicAnalysis.St_psi → ConjugateVectorFactored := by
  intro hp k _ _ _ 𝕜 _ ι _ A n c v κ W h
  refine ⟨star v, fun g => rfl, ⟨h.pos, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun u a ha => GeneralLinearForms.Proofs₂.ConjugateCuspForms.sat_conj u _ a ha⟩
  · exact GeneralLinearForms.Proofs₂.ConjugateCuspForms.cusp_conj _ h.cusp
  · exact h.eig.mono fun u ⟨a, ha⟩ => ⟨_, GeneralLinearForms.Proofs₂.ConjugateCuspForms.sat_conj u _ a ha⟩
  · obtain ⟨M, h1, h2⟩ := h.lev
    exact ⟨M, h1, fun y g hy => congrArg conj (h2 y g hy)⟩
  · have e : orb (star v) = fun y => star (orb v y) := by
      funext y
      unfold orb
      split_ifs
      · rfl
      · simp
    show ContDiffOn ℝ ∞ (orb (star v)) _
    rw [e]
    exact (starL' ℝ : AdelicBoundedContinuous k n ≃L[ℝ] AdelicBoundedContinuous k n).contDiff.comp_contDiffOn h.sm
  · obtain ⟨⟨y₀, hy₀, hκ⟩, hco⟩ := h.fct
    refine ⟨⟨y₀, hy₀, (map_ne_zero _).2 hκ⟩, fun y x hy => ?_⟩
    have := GeneralLinearForms.Proofs₂.FourierCoefficientConjugate.coC hp (c : k) 0 (v : G k n → ℂ) (y * jE x)
    rw [Int.cast_neg]
    show co (-(c : k)) 0 (fun g => conj (v g)) (y * jE x) = _
    rw [this, hco y x hy, map_mul, map_prod]
  · intro i
    rw [Int.cast_neg]
    exact wt_conj (h.wt i)

end GeneralLinearForms.Proofs₂.WhittakerComplexConjugation
