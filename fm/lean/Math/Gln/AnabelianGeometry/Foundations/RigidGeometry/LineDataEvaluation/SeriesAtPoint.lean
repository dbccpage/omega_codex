import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineDataEvaluation.PointOnCurve
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'} (W : DoubleSeries S S')

theorem doubleSeries_eval_at_point_sub (x y : W.K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    PT_ev W (x - y) j z = PT_ev W x j z - PT_ev W y j z := by
  have := partialEval_add W (x - y) y j hz
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem coeff_termDenominator_and_g_at_point (hL1 : L1) (T : Tm E S S') (hG : TermHasIntegralCoeffs T W) (i : Fin 3) (hi : i ≠ 0) (j : Fin (r + 1)) {z : ℂ_[l]}
    (hz : ‖z‖ < 1) :
    (T.x - S'.C.c (S.C.ev (T.p i).1 j z)) * PT_ev W (Ring.inverse (TermDenominator T W i)) j z = 1 ∧
    PT_ev W (T.g W i) j z = (T.y + S'.C.c (S.C.ev (T.p i).2 j z)) * PT_ev W (Ring.inverse (TermDenominator T W i)) j z ∧
    (∀ j n, W.C.co (Ring.inverse (TermDenominator T W i)) j n ∈ S.C.B ∧ S.CoverSeriesCondition (W.C.co (Ring.inverse (TermDenominator T W i)) j n)) ∧
    ∀ j n, W.C.co (T.g W i) j n ∈ S.C.B := by
  obtain ⟨hU, -, hi1, hi2, -, -, hxB, hyB, -, -, hpB, -⟩ := hG
  have hinv : ∀ j n, W.C.co (Ring.inverse (TermDenominator T W i)) j n ∈ S.C.B ∧ S.CoverSeriesCondition (W.C.co (Ring.inverse (TermDenominator T W i)) j n) := by
    rcases (show i = 1 ∨ i = 2 by fin_cases i <;> simp_all) with h | h <;> subst h
    · exact hi1
    · exact hi2
  have hdn : ∀ j n, W.C.co (TermDenominator T W i) j n ∈ S.C.B := by
    intro j n; unfold TermDenominator; rw [map_sub]; exact sub_mem (hxB j n).1 ((hpB i hi).1 j n).1
  have hnum : ∀ j n, W.C.co (W.ψ T.y + W.C.c (T.p i).2) j n ∈ S.C.B := by
    intro j n; rw [map_add]; exact add_mem (hyB j n).1 ((hpB i hi).2 j n).1
  have hd : PT_ev W (TermDenominator T W i) j z = T.x - S'.C.c (S.C.ev (T.p i).1 j z) := by
    unfold TermDenominator; rw [doubleSeries_eval_at_point_sub W _ _ j hz, partialEval_psi W _ j hz, partialEval_const W _ j hz]
  refine ⟨?_, ?_, hinv, ?_⟩
  · rw [← hd, ← partialEval_mul_of_coeff_mem_B W hL1 hdn (fun j n => (hinv j n).1) j hz, Ring.mul_inverse_cancel _ (hU i), partialEval_one W j hz]
  · show PT_ev W ((W.ψ T.y + W.C.c (T.p i).2) * Ring.inverse (TermDenominator T W i)) j z = _
    rw [partialEval_mul_of_coeff_mem_B W hL1 hnum (fun j n => (hinv j n).1) j hz, partialEval_add W _ _ j hz, partialEval_psi W _ j hz,
      partialEval_const W _ j hz]
  · intro j' n
    show W.C.co ((W.ψ T.y + W.C.c (T.p i).2) * Ring.inverse (TermDenominator T W i)) j' n ∈ _
    have hK := (CoeffSubringSeries W.C S.C.B S.C.um.2.2.2).mul_mem (x := W.ψ T.y + W.C.c (T.p i).2) (y := Ring.inverse (TermDenominator T W i))
      (fun j n => hnum j n) (fun j n => (hinv j n).1)
    exact hK j' n

end D
end PadicSections.G.LocalCurveModels.Q
