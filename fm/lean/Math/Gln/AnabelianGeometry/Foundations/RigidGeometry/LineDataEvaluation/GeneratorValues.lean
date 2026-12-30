import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineDataEvaluation.ClassOfProduct
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineDataEvaluation.SpanProducts
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'} (W : DoubleSeries S S')

theorem pointEval_prod (hL1 : L1) {ι : Type} (s : Finset ι) (x : ι → W.K) (hx : ∀ i, ∀ j n, W.C.co (x i) j n ∈ S.C.B)
    (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : PT_ev W (∏ i ∈ s, x i) j z = ∏ i ∈ s, PT_ev W (x i) j z := by
  induction s using Finset.induction_on with
  | empty => simpa using partialEval_one W j hz
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
    exact partialEval_mul_of_coeff_mem_B W hL1 (hx a) ((CoeffSubringSeries W.C S.C.B S.C.um.2.2.2).prod_mem (fun i _ => hx i)) j hz

theorem doubleSeries_eval_factorProducts (hL1 : L1) {n : ℕ} (N : ℕ) (F : Fin n → Fin 4 → W.K) (hF : ∀ i q, ∀ j n, W.C.co (F i q) j n ∈ S.C.B)
    (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) (q : Fin (Fintype.card (Fin n × Fin N → Fin 4) + 1)) :
    PT_ev W (FactorProducts N F q) j z = FactorProducts N (fun i q => PT_ev W (F i q) j z) q := by
  refine Fin.cases ?_ (fun q => ?_) q
  · simp only [FactorProducts, Fin.cons_zero]; exact partialEval_one W j hz
  · simp only [FactorProducts, Fin.cons_succ]
    exact pointEval_prod W hL1 _ _ (fun p => hF _ _) j hz

theorem coeff_sourceFactorsQuadruple_mem_B (hL1 : L1) {n : ℕ} (T : Fin n → Tm E S S') (hG : ∀ i, TermHasIntegralCoeffs (T i) W) (i : Fin n) (q : Fin 4) :
    ∀ j n, W.C.co (SourceFactorsQuadruple T W i q) j n ∈ S.C.B := by
  have hj : ∀ j : Fin (r + 1), ‖(0 : ℂ_[l])‖ < 1 := fun _ => by simp
  have h1 := (coeff_termDenominator_and_g_at_point W hL1 (T i) (hG i) 1 (by decide) 0 (hj 0)).2.2.2
  have h2 := (coeff_termDenominator_and_g_at_point W hL1 (T i) (hG i) 2 (by decide) 0 (hj 0)).2.2.2
  fin_cases q
  · exact (CoeffSubringSeries W.C S.C.B S.C.um.2.2.2).one_mem
  · exact h1
  · exact h2
  · exact (CoeffSubringSeries W.C S.C.B S.C.um.2.2.2).mul_mem (x := (T i).g W 1) (y := (T i).g W 2) h1 h2

theorem eval_term_generators_eq_vec (hL1 : L1) {n : ℕ} (T : Fin n → Tm E S S') (hG : ∀ i, TermHasIntegralCoeffs (T i) W) (i : Fin n) (j : Fin (r + 1))
    {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    (fun q => PT_ev W (SourceFactorsQuadruple T W i q) j z) =
      ![1, PT_ev W ((T i).g W 1) j z, PT_ev W ((T i).g W 2) j z, PT_ev W ((T i).g W 1) j z * PT_ev W ((T i).g W 2) j z] := by
  funext q
  fin_cases q
  · exact partialEval_one W j hz
  · rfl
  · rfl
  · exact partialEval_mul_of_coeff_mem_B W hL1 (coeff_sourceFactorsQuadruple_mem_B W hL1 T hG i 1) (coeff_sourceFactorsQuadruple_mem_B W hL1 T hG i 2) j hz

end D
end PadicSections.G.LocalCurveModels.Q
