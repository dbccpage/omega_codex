import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.Fubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.DualWeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.ConjugationScaling

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section

namespace GeneralLinearForms.GodementJacquet.BlockPairingZetaBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {i l : ℕ}
theorem cont_bl2 : Continuous (fun p : GL (Fin i) R × GL (Fin l) R => bl p.1 p.2) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun p : GL (Fin i) R × GL (Fin l) R => reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1.val 0 0 p.2.val)
    exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks (Units.continuous_val.comp continuous_fst) continuous_const
      continuous_const (Units.continuous_val.comp continuous_snd)) _ _
  · show Continuous fun p : GL (Fin i) R × GL (Fin l) R => reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1.inv 0 0 p.2.inv)
    exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks (Units.continuous_coe_inv.comp continuous_fst) continuous_const
      continuous_const (Units.continuous_coe_inv.comp continuous_snd)) _ _
end

section
variable {K : Type} [NormedField K] [MeasurableSpace K] {n : ℕ}
lemma meas_tr : Measurable (fun x : Mx n K => fun a b => x b a) :=
  measurable_pi_lambda fun a => measurable_pi_lambda fun b =>
    ((measurable_pi_apply a).comp (measurable_pi_apply b) : Measurable fun x : Mx n K => x b a)
def trE : Mx n K ≃ᵐ Mx n K where
  toFun x a b := x b a
  invFun x a b := x b a
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := meas_tr
  measurable_invFun := meas_tr
end

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}

theorem firstBlock_integrand_bound (hb : ConverseTheoremPreliminaries.St_base) (hW : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) (hht : St_ht) (hbl : AllBlockMatrixIdentities) (hrd : RapidDecayStability) (r : ℕ) (z : (Ad k)ˣ) (c : ℂ)
    (w : ℝ) (ω : (Ad k)ˣ →* ℂ) (hω : ∀ t, ‖ω t‖ = 1) (e : G k i → ℂ) (he : IsRapidlyDecreasingOnBands e) (hz : ∀ t g, e (blockScalarDiagonal i t * g) = ω t * e g)
    (hi : 0 < i) : ∃ (c0 : ℕ) (C0 : ℝ), ∀ (Θ : G k (i + l) → ℂ) (CΘ : ℝ), (∀ g, ‖Θ g‖ ≤ CΘ * hh g ^ r) → PP z c Θ →
      ∀ d (a : G k i), lnd a ∈ Set.Icc 0 w → ∀ (X : G k (i + l)) (h : G k i),
        ‖Θ (bl a d * X)‖ * ‖e (transposeInverse₃ a * h)‖ ≤ CΘ * ((i + 1) * hh d * hh X) ^ r * (C0 * hh h ^ c0) := by
  have hnorm : ∀ t g, ‖e (blockScalarDiagonal i t * g)‖ = ‖e g‖ := by
    intro t g
    rw [hz, norm_mul, hω, one_mul]
  obtain ⟨c0, hc0⟩ := ((hrd k i e he).2.2.2 hi hnorm).2 r
  obtain ⟨C0, hC0⟩ := hc0 (-w) 0
  refine ⟨c0, C0, fun Θ CΘ hΘ hPP d a ha X h => ?_⟩
  have hta : lnd (transposeInverse₃ a) ∈ Set.Icc (-w) 0 := by
    rw [GeneralLinearForms.Proofs₂.UnipotentMeasureConjugation.logNormDet_invTranspose (hb.ln k)]
    constructor <;> linarith [ha.1, ha.2]
  obtain ⟨γ, hγ⟩ := hC0 (transposeInverse₃ a) hta
  have hγh := hγ h
  have hCΘ : 0 ≤ CΘ := by
    have h1 := hΘ 1
    have h2 : 0 < hh (1 : G k (i + l)) ^ r := pow_pos (lt_of_lt_of_le one_pos ((hht k (i + l)).one 1).1) r
    by_contra hneg
    replace hneg := not_le.1 hneg
    have : CΘ * hh (1 : G k (i + l)) ^ r < 0 := mul_neg_of_neg_of_pos hneg h2
    linarith [norm_nonneg (Θ 1)]
  have e2 : rat (transposeInverse₃ γ) * a = transposeInverse₃ (rat γ * transposeInverse₃ a) := by
    rw [GeneralLinearForms.Proofs₂.DualWhittakerFunction.invTranspose_mul_eq hW, GeneralLinearForms.Proofs₂.DualWhittakerFunction.invTranspose_involutive₂ hW]
    congr 1
  have e1 : Θ (bl a d * X) = Θ (bl (transposeInverse₃ (rat γ * transposeInverse₃ a)) d * X) := by
    have := hPP.2.1 (transposeInverse₃ γ) 1 (bl a d * X)
    rw [← this, map_one, ← mul_assoc, ← (hbl (Ad k) i l).mul.2, one_mul, e2]
  set H := hh (rat γ * transposeInverse₃ a)
  have hH : 1 ≤ H := ((hht k i).one _).1
  have hd : 1 ≤ hh d := ((hht k l).one _).1
  have hX : 1 ≤ hh X := ((hht k (i + l)).one _).1
  have hTh : ‖Θ (bl a d * X)‖ ≤ CΘ * ((i + 1) * hh d * hh X) ^ r * H ^ r := by
    rw [e1]
    refine (hΘ _).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [((hht k (i + l)).one (bl (transposeInverse₃ (rat γ * transposeInverse₃ a)) d * X)).1]) ?_ r) hCΘ
    calc hh (bl (transposeInverse₃ (rat γ * transposeInverse₃ a)) d * X) ≤ hh (bl (transposeInverse₃ (rat γ * transposeInverse₃ a)) d) * hh X := ((hht k (i + l)).one _).2.2.2 _
      _ ≤ (hh (transposeInverse₃ (rat γ * transposeInverse₃ a)) * hh d) * hh X := by
          gcongr
          exact (hht k i).bl l _ _
      _ ≤ (((i : ℝ) + 1) * H * hh d) * hh X := by
          gcongr
          exact ((hht k i).one _).2.2.1
      _ = (i + 1) * hh d * hh X * H := by ring
  calc ‖Θ (bl a d * X)‖ * ‖e (transposeInverse₃ a * h)‖ ≤ (CΘ * ((i + 1) * hh d * hh X) ^ r * H ^ r) * ‖e (transposeInverse₃ a * h)‖ :=
        mul_le_mul_of_nonneg_right hTh (norm_nonneg _)
    _ = CΘ * ((i + 1) * hh d * hh X) ^ r * (‖e (transposeInverse₃ a * h)‖ * H ^ r) := by ring
    _ ≤ CΘ * ((i + 1) * hh d * hh X) ^ r * (C0 * hh h ^ c0) := by
        refine mul_le_mul_of_nonneg_left hγh (mul_nonneg hCΘ (pow_nonneg (by positivity) r))
end

end GeneralLinearForms.GodementJacquet.BlockPairingZetaBound
