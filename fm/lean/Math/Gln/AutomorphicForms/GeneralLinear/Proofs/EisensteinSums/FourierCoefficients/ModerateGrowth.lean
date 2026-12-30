import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalStrips.StripFamilyStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierCoefficientModerateGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem moderateGrowth_step₂ (hbx : St_box) (hp : St_psi) (ha : St_avg) (ht : St_ht) (c : k) (p r : ℕ) (F : G k n → ℂ) (h : HasModerateGrowthOfOrder r F) : HasModerateGrowthOfOrder r (step c p F) := by
  have hψ := ps_of hp k
  obtain ⟨K, hK⟩ := GeneralLinearForms.Proofs₂.HolomorphicFourierStep.hcol (k := k) (n := n) hbx ht p
  obtain ⟨C, hC⟩ := h.2
  have A := ha k (Fin p)
  haveI := A.prob
  have H := ht k n
  refine ⟨GeneralLinearForms.Proofs₂.FourierCoefficientContinuity.step_cont' hp ha c p h.1, |C| * |K| ^ r, fun g => ?_⟩
  have g0 : 0 ≤ hh g := zero_le_one.trans (H.one g).1
  have := norm_integral_le_of_norm_le_const (μ := (muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)) (f := fun x : Fin p → Ad k => F (RankinSelbergDefinitions.col p x * g) * conj (psi (algebraMap k _ c * lastEntry x)))
    (C := |C| * |K| ^ r * hh g ^ r) ((ae_restrict_iff'₀ A.dom.nullMeasurableSet).2 (Eventually.of_forall fun x hx => by
      rw [norm_mul, RCLike.norm_conj, hψ.nrm, mul_one]
      have h1 : hh (RankinSelbergDefinitions.col p x * g) ≤ |K| * hh g := ((H.one _).2.2.2 g).trans (mul_le_mul_of_nonneg_right ((hK x hx).trans (le_abs_self _)) g0)
      calc _ ≤ C * hh (RankinSelbergDefinitions.col p x * g) ^ r := hC _
        _ ≤ |C| * (|K| * hh g) ^ r := mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (zero_le_one.trans (H.one _).1) h1 r) (pow_nonneg (zero_le_one.trans (H.one _).1) _) (abs_nonneg _)
        _ = _ := by rw [mul_pow]; ring))
  have e1 : ((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)).real Set.univ = 1 := by simp [Measure.real]
  rw [e1, mul_one] at this
  exact this

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → FourierCoefficientSlowlyIncreasing := by
  intro _ hbx _ hp ha _ h1 ht k _ _ _ n r c Φ p hΦ
  refine ⟨?_, fun M hM => GeneralLinearForms.Proofs₂.SectionWhittakerCoefficient.co_lev h1 c p M hM⟩
  have : ∀ j, HasModerateGrowthOfOrder r (coF c Φ j) := by
    intro j
    induction j with
    | zero => exact hΦ
    | succ j ih => exact moderateGrowth_step₂ hbx hp ha ht c _ r _ ih
  exact this _

end GeneralLinearForms.Proofs₂.FourierCoefficientModerateGrowth
