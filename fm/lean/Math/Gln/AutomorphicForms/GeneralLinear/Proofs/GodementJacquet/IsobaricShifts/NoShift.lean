import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankinSelbergConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IsobaricShifts.NoPositiveShift
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.ShiftsAndLevels
import Gln.AutomorphicForms.GeneralLinear.Proofs.IsobaricUniqueness.MaximalExponentMatching

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical NNReal

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CuspidalSumNoShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.EulerProductShiftBound

theorem main : DirichletAnalysis.St_pole → DirichletAnalysis.St_mean → NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_ok0 → RankinSelbergIntegrals.SatakeTheoryBasicProperties → EulerProductPoles.St_ps → EulerProductPoles.St_pair → CuspidalSumHasNoShift := by
  intro hpole _ hq1 hok hapi _ hpair k _ _ S m hc hsq hdet
  have hq := (hq1 k).1
  have hQ : ∀ p : PlaceExponentPair k, 1 < Qp p := GeneralLinearForms.Proofs₂.IsobaricSumUniqueness.one_lt_placeNorm₄ hq1
  have hP := hpole (PlaceExponentPair k) Qp hQ
  have hle : ∀ x ∈ m, x.1 ≤ 0 := by
    apply GeneralLinearForms.GodementJacquet.CuspidalSumNoShift.key Qp hQ hP (LogResidueWeight S) (fun (e : Sys k) p => ps 1 e p) (fun e e' => EqOff S e e') (fun e v _ => rfl) m ?_
      (ps 1 (IsobaricUniqueness.ev m)) ?_ ?_
    · intro x hx x' hx'
      exact poleOn_congr _ _ _ _ _ (hpair satakeSystemTheory hok k S x.2 x'.2 (hc x hx) (hc x' hx')) (fun p => lwW S _ p)
    · intro p _
      exact GeneralLinearForms.Proofs₂.IsobaricSumUniqueness.ps_ev hq1 m p
    · intro s hs
      refine (hsq s hs).congr (fun p => ?_)
      rw [lwW]
  haveI := (hq1 k).2.1
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  have hqv : 1 < q v := by linarith [hq v]
  have hd := det_pure (fun a : Sys k => a v) (q v) (by linarith) m (fun x hx => ((hapi k).nrm S x.2 (hc x hx) v hv).1)
  have h1 := hdet v hv
  unfold IsobaricUniqueness.ev at h1
  rw [hd] at h1
  have hs : (m.map fun x => x.1 * (((x.2 v).card : ℕ) : ℝ)).sum = 0 := by
    have := congrArg Real.log h1
    rw [Real.log_rpow (by linarith), Real.log_one] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (Real.log_pos hqv).ne'
  have hz := zero_of_sum m (fun x => x.1 * (((x.2 v).card : ℕ) : ℝ))
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg (hle x hx) (Nat.cast_nonneg _)) hs
  intro x hx
  obtain ⟨n, hn, hcard⟩ := (hapi k).card S x.2 (hc x hx)
  have h2 := hz x hx
  simp only [hcard v hv] at h2
  rcases mul_eq_zero.1 h2 with h | h
  · exact h
  · exact absurd h (Nat.cast_ne_zero.2 hn.ne')

end GeneralLinearForms.GodementJacquet.CuspidalSumNoShift
