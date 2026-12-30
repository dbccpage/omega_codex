import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.Class.DirichletSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.Class.EulerProductOverPrimes
import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.Class.FunctionalEquation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_cls
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SelbergMembership

lemma ident (m : ℕ) (F G : ℂ → ℂ) (a : ℕ → ℂ) (hd : Differentiable ℂ G) (hG : ∀ s ≠ 1, G s = (s - 1) ^ m * F s) (ra : Ram a)
    (h : ∀ s : ℂ, 2 < s.re → F s = LSeries a s) (s : ℂ) (hs : 1 < s.re) : F s = LSeries a s := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have ab : LSeries.abscissaOfAbsConv a ≤ (1 : ℝ) := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ra.sum (by simpa using hy)
  have d1 : DifferentiableOn ℂ (LSeries a) {s : ℂ | 1 < s.re} := (LSeries_differentiableOn a).mono fun z hz => ab.trans_lt (EReal.coe_lt_coe_iff.2 hz)
  have d2 : DifferentiableOn ℂ (fun s => (s - 1) ^ m * LSeries a s) {s : ℂ | 1 < s.re} := DifferentiableOn.mul (by fun_prop) d1
  have ne : ∀ z : ℂ, 1 < z.re → z ≠ 1 := by rintro z hz rfl; simp at hz
  have e := (hd.differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (d2.analyticOnNhd hU) (convex_halfSpace_re_gt 1).isPreconnected (z₀ := 3) (by simp)
    (by filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show (3 : ℂ) ∈ {s : ℂ | 2 < s.re} by simp; norm_num)] with z hz
        have hz' : 2 < z.re := hz
        rw [hG z (ne z (by linarith)), h z hz']) hs
  simp only at e
  rw [hG s (ne s hs)] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 (ne s hs))) e

lemma strip (G : ℂ → ℂ) (hd : Differentiable ℂ G) (h3 : G 3 ≠ 0) : ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ G s ≠ 0 := by
  by_contra h
  push Not at h
  have e := (hd.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (z₀ := 1 / 2) trivial
    (by filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show (1 / 2 : ℂ) ∈ {s : ℂ | 0 < s.re} by simp),
          (isOpen_lt continuous_re continuous_const).mem_nhds (show (1 / 2 : ℂ) ∈ {s : ℂ | s.re < 1} by simp; norm_num)] with z h1 h2
        exact h z h1 h2) (Set.mem_univ 3)
  exact h3 e

theorem main : WhittakerExponentBound.St_cL → RecurrencesAndSeparation.St_fs → RationalPlaces.RationalPlacesAndJacobiSymbol → EulerProductPoles.St_eul → SelbergMembership.FiniteOrderOfFiniteOrderInStrips → SelbergMembership.St_cls := by
  intro cL fs pl eu fo k _ _ d β F ⟨⟨n, hc⟩, hz, hE, nz, m, G, hF, hG, hq⟩
  obtain ⟨D, γ, g1, g2, g3⟩ := down cL fs pl k β F n hc hz hE
  obtain ⟨a, b, a1, ra, b0, bD, hs⟩ := dir D γ g1 g2
  have ser := ident m F G a hF.1 hG ra fun s h => (g3 s h).unique (hs s (by linarith)).2
  obtain ⟨C, hC⟩ := eu k n
  have q1 : ∀ v : Pl k, (1 : ℝ) ≤ q v := fun v => by
    unfold q
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)
  obtain ⟨ρ, hρ⟩ := fo d m F G C hF hG hq fun s h => ((hC ∅ β F (fun v _ => ⟨hc v, fun z h => (hz v z h).trans (q1 v)⟩) hE).2 s h).2
  refine ⟨a, a1, ra, ser, ⟨m, G, ρ, hρ, hG⟩, fe d m F G hG hq (strip G hF.1 ?_), b, 0, D, by norm_num, b0, fun n => by simpa using bD n,
    fun s h => ⟨(Ram.of_le bD).sum h, by rw [(hs s h).1, ser s h]⟩⟩
  rw [hG 3 (by norm_num)]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (nz 3 (by simp) (by norm_num))

end GeneralLinearForms.Proofs₂.SelbergMembership_cls
