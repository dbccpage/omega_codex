import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineDataEvaluation.GeneratorValues
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'} (W : DoubleSeries S S')

theorem ringInverse_eq_of_mul_eq_one₄ {K : Type} [CommRing K] {x a : K} (h : x * a = 1) : Ring.inverse x = a := by
  have hu : IsUnit x := isUnit_iff_exists_inv.2 ⟨a, h⟩
  calc Ring.inverse x = Ring.inverse x * (x * a) := by rw [h, mul_one]
    _ = (Ring.inverse x * x) * a := by ring
    _ = a := by rw [Ring.inverse_mul_cancel x hu, one_mul]

theorem span_singleton_mul_span_one_pair {K : Type} [CommRing K] (A : Subring K) (e g : K) :
    Submodule.span A {e} * Submodule.span A (Set.range ![1, g]) = Submodule.span A (Set.range ![e, e * g]) := by
  rw [Submodule.span_mul_span, Set.singleton_mul, ← Set.range_comp]
  congr 2
  funext q; fin_cases q <;> simp

theorem term_generator_module_change_of_point (hL1 : L1) (T : Tm E S S') (hG : TermHasIntegralCoeffs T W) (j : Fin (r + 1)) {w : ℂ_[l]} (hw : ‖w‖ < 1) :
    Submodule.span S'.C.A (Set.range ![1, PT_ev W (T.g W 1) j 0, PT_ev W (T.g W 2) j 0, PT_ev W (T.g W 1) j 0 * PT_ev W (T.g W 2) j 0]) =
      Submodule.span S'.C.A {ep S' T.x T.y (S.C.ev (T.p 1).1 j 0) (S.C.ev (T.p 1).2 j 0) (S.C.ev (T.p 1).1 j w) (S.C.ev (T.p 1).2 j w)} *
      Submodule.span S'.C.A (Set.range ![1, PT_ev W (T.g W 1) j w, PT_ev W (T.g W 2) j w, PT_ev W (T.g W 1) j w * PT_ev W (T.g W 2) j w]) ∧
    U1 (ep S' T.x T.y (S.C.ev (T.p 1).1 j 0) (S.C.ev (T.p 1).2 j 0) (S.C.ev (T.p 1).1 j w) (S.C.ev (T.p 1).2 j w)) := by
  have h00 : ‖(0 : ℂ_[l])‖ < 1 := by simp
  obtain ⟨hd0, hg0, hi0, -⟩ := coeff_termDenominator_and_g_at_point W hL1 T hG 1 (by decide) j h00
  obtain ⟨hdw, hgw, -, -⟩ := coeff_termDenominator_and_g_at_point W hL1 T hG 1 (by decide) j hw
  obtain ⟨e20, hg20, -, -⟩ := coeff_termDenominator_and_g_at_point W hL1 T hG 2 (by decide) j h00
  obtain ⟨e2w, hg2w, -, -⟩ := coeff_termDenominator_and_g_at_point W hL1 T hG 2 (by decide) j hw
  obtain ⟨⟨hxA, hyA, hxn, hyn, hc, -⟩, -, -, hp11B, hUn, hp12B, ⟨s1, hs1⟩, ⟨s2, hs2⟩⟩ := T.sh
  obtain ⟨hR1, hR2, hcur, -⟩ := T.on 1
  rw [← hs1, laurentEval_const] at e20 e2w
  rw [← hs2, laurentEval_const] at hg20 hg2w
  have hA : PT_ev W (Ring.inverse (TermDenominator T W 2)) j 0 = PT_ev W (Ring.inverse (TermDenominator T W 2)) j w := by
    calc _ = PT_ev W (Ring.inverse (TermDenominator T W 2)) j 0 * ((T.x - S'.C.c s1) * PT_ev W (Ring.inverse (TermDenominator T W 2)) j w) := by
            rw [e2w, mul_one]
      _ = ((T.x - S'.C.c s1) * PT_ev W (Ring.inverse (TermDenominator T W 2)) j 0) * PT_ev W (Ring.inverse (TermDenominator T W 2)) j w := by ring
      _ = _ := by rw [e20, one_mul]
  have hG2 : PT_ev W (T.g W 2) j 0 = PT_ev W (T.g W 2) j w := by rw [hg20, hg2w, hA]
  have h0 := ev_satisfies_legendre_equation S.C hL1 hp11B hp12B hcur j h00
  have h1 := ev_satisfies_legendre_equation S.C hL1 hp11B hp12B hcur j hw
  have hy0 : ‖S.C.ev (T.p 1).2 j 0‖ = 1 := by
    obtain ⟨v, hvB, hv1, hvn⟩ := hUn
    have hB : ∀ u ∈ S.C.B, po (S.C.co u) = 0 := fun u hu => (S.C.ft u).2.1.1 hu
    have hm := laurent_eval_mul_of_polar_eq_zero S.C.toLr hL1 (hB _ hp12B) (hB v hvB) j h00
    rw [hv1, ← map_one S.C.c, laurentEval_const] at hm
    have n1 := (norm_laurentEval_le S.C.toLr (T.p 1).2 j h00).trans hR2.1
    have n2 := (norm_laurentEval_le S.C.toLr v j h00).trans hvn
    have n3 : ‖S.C.ev (T.p 1).2 j 0‖ * ‖S.C.ev v j 0‖ = 1 := by rw [← norm_mul, ← hm, norm_one]
    nlinarith [norm_nonneg (S.C.ev (T.p 1).2 j 0), norm_nonneg (S.C.ev v j 0)]
  have hdy : ‖S.C.ev (T.p 1).2 j w - S.C.ev (T.p 1).2 j 0‖ < 1 := by
    rw [laurent_eval_at_zero]; exact norm_eval_sub_coeff_zero_lt_one S.C.toLr hR2.1 j hw
  have hdx : ‖S.C.ev (T.p 1).1 j w - S.C.ev (T.p 1).1 j 0‖ < 1 := by
    rw [laurent_eval_at_zero]; exact norm_eval_sub_coeff_zero_lt_one S.C.toLr hR1.1 j hw
  have hyy := norm_add_eq_one_of_norm_sub_lt_one E.ok.1 hy0 hdy
  have hx0 := (norm_laurentEval_le S.C.toLr (T.p 1).1 j h00).trans hR1.1
  have hx1 := (norm_laurentEval_le S.C.toLr (T.p 1).1 j hw).trans hR1.1
  have hsp := span_changeOfPoint_mul_generators S'.C hxA hxn hc h0 h1 hyy hdx hx0 hx1 (norm_integerSubring_le_one₂ k E.la) hd0 hdw
  have hinv := ringInverse_eq_of_mul_eq_one₄ hd0
  unfold ep
  rw [hinv]
  refine ⟨?_, ?_⟩
  · rw [span_four_eq_span_pair_mul_span_pair _ (PT_ev W (T.g W 1) j 0), span_four_eq_span_pair_mul_span_pair _ (PT_ev W (T.g W 1) j w), hG2, hg0, hgw, ← hsp,
      ← span_singleton_mul_span_one_pair, mul_assoc]
  · refine principalUnit_changeOfPoint S'.C hyy hdx ?_
    have : IsUltrametricDist S'.K := S'.C.um.1
    have hn1 : ‖T.y + S'.C.c (S.C.ev (T.p 1).2 j 0)‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hyn ((norm_const_series_le S'.C _).trans hy0.le))
    have hn2 : ‖PT_ev W (Ring.inverse (TermDenominator T W 1)) j 0‖ ≤ 1 :=
      (norm_partialEval_le W _ j h00).trans ((W.C.nr _ 1 zero_le_one).2 fun j n => (hi0 j n).2.1)
    exact (norm_mul_le _ _).trans (mul_le_one₀ hn1 (norm_nonneg _) hn2)

end D
end PadicSections.G.LocalCurveModels.Q
