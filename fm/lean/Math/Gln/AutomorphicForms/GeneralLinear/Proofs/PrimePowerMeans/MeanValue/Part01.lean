import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.Means

open NumberField IsDedekindDomain RamanujanSelberg Polynomial Filter Topology Set
open scoped Classical NNReal ENNReal ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerMeanValueFirst
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.LargePlaceSets GeneralLinearForms.PrimePowerMeans

theorem main : NumberFieldPlaces.St_q1 → DirichletAnalysis.DirichletMeanRules → DirichletAnalysis.St_mean → PrimePowerMeanLinearCombination := by
  intro hq1 h6 hmean F _ _ S
  have hq : ∀ v : Pl F, 2 ≤ q v := (hq1 F).1
  have hQ : ∀ p : PlaceExponentPair F, 1 < Qp p := fun p =>
    one_lt_pow₀ (by linarith [hq p.1]) p.2.pos.ne'
  have hadd := (h6 (PlaceExponentPair F) Qp hQ).1
  have hWS : ∀ p : PlaceExponentPair F, p.1 ∈ S → ‖lw S (fun _ => 1) p‖₊ = 0 := by
    intro p hp; simp [lw, hp]
  refine ⟨?_, ?_, ?_⟩
  · intro a g g'
    unfold M1
    rw [← hadd]
    congr 1; funext p; ring
  · intro g g' hle
    unfold M1
    have : (fun p : PlaceExponentPair F => ‖lw S (fun _ => 1) p‖₊ * g' p) =
        fun p => (1 : ℝ≥0) * (‖lw S (fun _ => 1) p‖₊ * g p) + ‖lw S (fun _ => 1) p‖₊ * (g' p - g p) := by
      funext p
      by_cases hp : p.1 ∈ S
      · simp [hWS p hp]
      · rw [one_mul, ← mul_add, add_tsub_cancel_of_le (hle p hp)]
    rw [this, hadd]
    simp
  · intro g r hpo
    unfold M1
    refine hmean (PlaceExponentPair F) Qp _ r hQ ?_
    have : (fun p : PlaceExponentPair F => (((‖lw S (fun _ => 1) p‖₊ * g p : ℝ≥0) : ℝ) : ℂ)) = lw S (fun p => ((g p : ℝ) : ℂ)) := by
      funext p
      by_cases hp : p.1 ∈ S
      · simp [lw, hp]
      · have hl : 0 ≤ Real.log (q p.1) := Real.log_nonneg (by linarith [hq p.1])
        simp [lw, hp, abs_of_nonneg hl, mul_comm]
    rw [this]; exact hpo

end GeneralLinearForms.Proofs₂.PrimePowerMeanValueFirst
