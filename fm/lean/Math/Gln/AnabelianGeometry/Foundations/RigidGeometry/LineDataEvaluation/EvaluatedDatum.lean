import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineDataEvaluation.CoefficientField
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'} (W : DoubleSeries S S')

theorem isLineDatum_eval_factorProducts (hL1 : L1) {n : ℕ} (T : Fin n → Tm E S S') (hG : ∀ i, TermHasIntegralCoeffs (T i) W) (N : ℕ)
    {ν : Fin (r' + 1) → ℤ} {u₂ v₂ : W.K} (hLv : LineDatumUnitPart W.C {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} ρ u₂ v₂ ν) (j : Fin (r + 1))
    {w : ℂ_[l]} (hw : ‖w‖ < 1) (k' : FinitePadicSubfield l) (hk : k.1 ≤ k'.1) (hwk : w ∈ k'.1) :
    IsLineDatum S'.C k'.1 ρ (fun i => PT_ev W (FactorProducts N (SourceFactorsQuadruple T W) i) j w) (PT_ev W u₂ j w) ν := by
  obtain ⟨hv, hvn, huv, hcf⟩ := hLv
  have hB := coeff_sourceFactorsQuadruple_mem_B W hL1 T hG
  have hF : (fun i q => PT_ev W (SourceFactorsQuadruple T W i q) j w) = fun i => ![1, PT_ev W ((T i).g W 1) j w,
      PT_ev W ((T i).g W 2) j w, PT_ev W ((T i).g W 1) j w * PT_ev W ((T i).g W 2) j w] :=
    funext fun i => eval_term_generators_eq_vec W hL1 T hG i j hw
  have htt : ∀ q, PT_ev W (FactorProducts N (SourceFactorsQuadruple T W) q) j w = FactorProducts N (fun i => ![1, PT_ev W ((T i).g W 1) j w,
      PT_ev W ((T i).g W 2) j w, PT_ev W ((T i).g W 1) j w * PT_ev W ((T i).g W 2) j w]) q :=
    fun q => (doubleSeries_eval_factorProducts W hL1 N _ hB j hw q).trans (by rw [hF])
  have g1 := fun i => coeff_termDenominator_and_g_at_point W hL1 (T i) (hG i) 1 (by decide) j hw
  have g2 := fun i => coeff_termDenominator_and_g_at_point W hL1 (T i) (hG i) 2 (by decide) j hw
  have hD : ∀ i (m : Fin 3), (T i).x - S'.C.c (S.C.ev ((T i).p m).1 j w) ∈ S'.C.A := fun i m =>
    sub_mem (T i).sh.1.1 (const_series_mem_A S'.C _)
  have hYm : ∀ i (m : Fin 3), (T i).y + S'.C.c (S.C.ev ((T i).p m).2 j w) ∈ S'.C.A := fun i m =>
    add_mem (T i).sh.1.2.1 (const_series_mem_A S'.C _)
  have hfac : ∀ i (m : Fin 4), ((T i).x - S'.C.c (S.C.ev ((T i).p 1).1 j w)) * ((T i).x - S'.C.c (S.C.ev ((T i).p 2).1 j w)) *
      ![1, PT_ev W ((T i).g W 1) j w, PT_ev W ((T i).g W 2) j w, PT_ev W ((T i).g W 1) j w * PT_ev W ((T i).g W 2) j w] m ∈ S'.C.A := by
    intro i m
    obtain ⟨d1, e1, -, -⟩ := g1 i
    obtain ⟨d2, e2, -, -⟩ := g2 i
    fin_cases m
    · simpa using mul_mem (hD i 1) (hD i 2)
    · change _ * _ * PT_ev W ((T i).g W 1) j w ∈ S'.C.A
      rw [e1, show ∀ x y z t : S'.K, x * y * (z * t) = y * z * (x * t) from fun _ _ _ _ => by ring, d1, mul_one]
      exact mul_mem (hD i 2) (hYm i 1)
    · change _ * _ * PT_ev W ((T i).g W 2) j w ∈ S'.C.A
      rw [e2, show ∀ x y z t : S'.K, x * y * (z * t) = x * z * (y * t) from fun _ _ _ _ => by ring, d2, mul_one]
      exact mul_mem (hD i 1) (hYm i 2)
    · change _ * _ * (PT_ev W ((T i).g W 1) j w * PT_ev W ((T i).g W 2) j w) ∈ S'.C.A
      rw [e1, e2, show ∀ x y z t u v : S'.K, x * y * (z * t * (u * v)) = z * u * ((x * t) * (y * v)) from
        fun _ _ _ _ _ _ => by ring, d1, d2, mul_one, mul_one]
      exact mul_mem (hYm i 1) (hYm i 2)
  have e0 : PT_ev W v₂ j w - 1 = PT_ev W (v₂ - 1) j w := by rw [doubleSeries_eval_at_point_sub W _ _ j hw, partialEval_one W j hw]
  refine ⟨?_, PT_ev W v₂ j w, ∏ p : Fin n × Fin N, ((T p.1).x - S'.C.c (S.C.ev ((T p.1).p 1).1 j w)) *
      ((T p.1).x - S'.C.c (S.C.ev ((T p.1).p 2).1 j w)), ?_, ?_, ?_, ?_, ?_, fun j' m => ⟨?_, ?_, ?_, fun i => ?_⟩⟩
  · simp only [FactorProducts, Fin.cons_zero]; exact partialEval_one W j hw
  · rw [e0]; exact h_doubleSeries_eval_of_fixed W _ hv j hw
  · rw [e0]; exact (norm_partialEval_le W _ j hw).trans hvn
  · rw [← partialEval_mul_of_coeff_mem_B W hL1 (fun j n => (hcf j n).1.1) (fun j n => (hcf j n).2.1) j hw, huv, doubleSeries_eval_monomial W ν j hw]
  · refine isUnit_iff_exists_inv.2 ⟨∏ p : Fin n × Fin N, PT_ev W (Ring.inverse (TermDenominator (T p.1) W 1)) j w *
      PT_ev W (Ring.inverse (TermDenominator (T p.1) W 2)) j w, ?_⟩
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p _ => ?_
    rw [show ∀ x y z t : S'.K, x * y * (z * t) = (x * z) * (y * t) from fun _ _ _ _ => by ring, (g1 p.1).1, (g2 p.1).1, one_mul]
  · intro q
    beta_reduce
    rw [htt q]
    refine Fin.cases ?_ (fun q => ?_) q
    · simp only [FactorProducts, Fin.cons_zero, mul_one]
      exact prod_mem fun p _ => mul_mem (hD p.1 1) (hD p.1 2)
    · simp only [FactorProducts, Fin.cons_succ]
      rw [← Finset.prod_mul_distrib]
      exact prod_mem fun p _ => hfac p.1 _
  · exact coeff_doubleSeries_eval_mem_field W k' hk (fun a b => (hcf a b).1.2.2) j hw hwk j' m
  · exact coeff_doubleSeries_eval_mem_field W k' hk (fun a b => (hcf a b).2.2.2) j hw hwk j' m
  · have hK : ∀ i (m : Fin 3), (T i).x - S'.C.c (S.C.ev ((T i).p m).1 j w) ∈
        CoeffSubringSeries S'.C k'.1.toSubalgebra.toSubring (isClosed_field_toSubring k') := fun i m =>
      sub_mem (fun a b => hk ((((T i).sh.1.2.2.2.2.2 a).1 b).1))
        (const_mem_rational_series k' (laurent_eval_mem_finiteExtension S.C.toLr k' (fun a b => hk (((T i).on m).1.2 a b)) hwk hw j))
    have hYK : (∏ p : Fin n × Fin N, ((T p.1).x - S'.C.c (S.C.ev ((T p.1).p 1).1 j w)) *
        ((T p.1).x - S'.C.c (S.C.ev ((T p.1).p 2).1 j w))) ∈ CoeffSubringSeries S'.C k'.1.toSubalgebra.toSubring (isClosed_field_toSubring k') :=
      prod_mem (fun p _ => mul_mem (hK p.1 1) (hK p.1 2))
    exact hYK j' m
  · exact coeff_doubleSeries_eval_mem_field W k' hk (factorProducts_mem_subring W N _ (sourceFactorsQuadruple_mem_rational W T hG) i) j hw hwk j' m

end D
end PadicSections.G.LocalCurveModels.Q
