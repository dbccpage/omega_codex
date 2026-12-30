import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.ThreeLinesBanachRepresentations
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalStrips.HolomorphicIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.OneStep
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.FundamentalDomain

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.HolomorphicFourierStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.FourierCoefficientOneStep

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem hcol (hbx : AdelicAnalysis.St_box) (hh' : GodementJacquet.St_ht) (p : ℕ) :
    ∃ K : ℝ, ∀ x ∈ (Set.univ.pi fun _ : Fin p => D0 k), hh (RankinSelbergDefinitions.col p x : G k n) ≤ K := by
  obtain ⟨R, hR⟩ := GeneralLinearForms.Proofs₂.AdelicStrongApproximation.bdd (k := k)
  have hc : IsCompact (Set.univ.pi fun _ : Fin p => box (k := k) R) := isCompact_univ_pi fun _ => hbx k R
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn
    (f := fun x => hh (RankinSelbergDefinitions.col p x : G k n)) (((hh' k n).cont.comp (cont_col p)).continuousOn)
  refine ⟨K, fun x hx => ?_⟩
  exact (le_abs_self _).trans (hK x fun i hi => hR (hx i hi))

theorem cont_chi (hp : AdelicAnalysis.St_psi) (c : k) (p : ℕ) :
    Continuous fun x : Fin p → Ad k => conj (psi (algebraMap k _ c * lastEntry x)) :=
  continuous_conj.comp ((hp k).2.2.1.comp (continuous_const.mul (continuous_lastEntry p)))

variable [AdeleTopologyProperties k]

theorem one_step (hp : AdelicAnalysis.St_psi) (hbx : AdelicAnalysis.St_box) (ha : AdelicAnalysis.St_avg) (hh' : GodementJacquet.St_ht) (R : ℝ) (Θ : G k n → ℂ → ℂ)
    (c : k) (p : ℕ) (hR : 0 < R) (h : IsHolomorphicStripFamily R Θ) : IsHolomorphicStripFamily R fun g z => step c p (fun y => Θ y z) g := by
  obtain ⟨K, hK⟩ := hcol (k := k) (n := n) hbx hh' p
  obtain ⟨C, r, hC⟩ := h.mg
  have A := ha k (Fin p)
  have := A.prob
  have hmem : ∀ᵐ x ∂((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)), x ∈ (Set.univ.pi fun _ : Fin p => D0 k) :=
    ae_restrict_mem₀ A.dom.nullMeasurableSet
  have hC0 : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hC 1 0 (by simpa using hR.le))
    have h2 : 0 < hh (1 : G k n) ^ r := pow_pos (lt_of_lt_of_le one_pos ((hh' k n).one 1).1) _
    exact nonneg_of_mul_nonneg_left h1 h2
  have hbd : ∀ g (z : ℂ), |z.re| ≤ R → ∀ x ∈ (Set.univ.pi fun _ : Fin p => D0 k),
      ‖Θ (RankinSelbergDefinitions.col p x * g) z * conj (psi (algebraMap k _ c * lastEntry x))‖ ≤ C * K ^ r * hh g ^ r := by
    intro g z hz x hx
    rw [norm_mul, RCLike.norm_conj, (hp k).2.1, mul_one]
    refine (hC _ z hz).trans ?_
    rw [mul_assoc, ← mul_pow]
    have h0 : 0 ≤ hh (RankinSelbergDefinitions.col p x * g) := le_trans zero_le_one ((hh' k n).one _).1
    have h1 : 0 ≤ hh g := le_trans zero_le_one ((hh' k n).one _).1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0
      ((((hh' k n).one _).2.2.2 g).trans (mul_le_mul_of_nonneg_right (hK x hx) h1)) _) hC0
  have hcx : ∀ g (z : ℂ), |z.re| ≤ R →
      Continuous fun x : Fin p → Ad k => Θ (RankinSelbergDefinitions.col p x * g) z * conj (psi (algebraMap k _ c * lastEntry x)) := by
    intro g z hz
    refine Continuous.mul ?_ (cont_chi hp c p)
    exact h.cont.comp_continuous (f := fun x : Fin p → Ad k => ((RankinSelbergDefinitions.col p x * g, z) : G k n × ℂ))
      (((cont_col p).mul continuous_const).prodMk continuous_const) (fun x => hz)
  refine ⟨?_, ?_, ⟨C * K ^ r, r, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine A.cont {q : G k n × ℂ | |q.2.re| ≤ R}
      (fun q x => Θ (RankinSelbergDefinitions.col p x * q.1.1) q.1.2 * conj (psi (algebraMap k _ c * lastEntry x))) ?_
    refine Continuous.mul ?_ ((cont_chi hp c p).comp continuous_snd)
    exact h.cont.comp_continuous
      (f := fun w : {q : G k n × ℂ | |q.2.re| ≤ R} × (Fin p → Ad k) => ((RankinSelbergDefinitions.col p w.2 * w.1.1.1, w.1.1.2) : G k n × ℂ))
      ((((cont_col p).comp continuous_snd).mul (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))) (fun w => w.1.2)
  · intro g
    have hU : IsOpen {z : ℂ | |z.re| < R} := isOpen_lt (continuous_abs.comp continuous_re) continuous_const
    exact hol_int _ _ hU (fun z x => Θ (RankinSelbergDefinitions.col p x * g) z * conj (psi (algebraMap k _ c * lastEntry x))) (C * K ^ r * hh g ^ r)
      (fun z hz => (A.int _ (hcx g z (le_of_lt hz))).aestronglyMeasurable)
      (hmem.mono fun x hx z hz => hbd g z (le_of_lt hz) x hx)
      (fun x => (h.hol _).mul_const _)
  · intro g z hz
    have := norm_integral_le_of_norm_le_const (hmem.mono fun x hx => hbd g z hz x hx)
    simpa [step, avg] using this

end GeneralLinearForms.Proofs₂.HolomorphicFourierStep
