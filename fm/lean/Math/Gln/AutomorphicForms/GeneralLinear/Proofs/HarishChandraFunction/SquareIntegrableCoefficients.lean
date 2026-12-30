import Gln.AutomorphicForms.GeneralLinear.HarishChandraFunction.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IdeleNorms.ScalarsAndRationalElements
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SpectralBounds.MatrixCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_l2c
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions
open GeneralLinearForms.GodementJacquet.ScalarRationalMembership (dia_mem_ZG rat_mem)
open GeneralLinearForms.GodementJacquet.MatrixCoefficientContinuity (MatrixCoefficientIntegrand matrixCoefficientIntegrand_mk continuous_matrixCoefficientIntegrand)

theorem prob (slz : ConverseTheoremPreliminaries.SliceMeasureIntegration) (sa2 : KernelsHeckeCharacters.St_sa2) (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (hn : 0 < n) :
    ∃ (μ : Measure (G k n ⧸ RationalTimesCentre k n)) (c : ℝ), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G k n) _ μ ∧
      ∀ F : G k n ⧸ RationalTimesCentre k n → ℂ, Continuous F → ∫ y, F y ∂μ = c * ∫ g, F (g⁻¹ : G k n) ∂mu0 k n := by
  have : BorelSpace (G k n ⧸ RationalTimesCentre k n) := ⟨rfl⟩
  obtain ⟨fin, hs⟩ := slz k n hn
  have htop : mu0 k n Set.univ ≠ ⊤ := measure_ne_top _ _
  have hpos : mu0 k n Set.univ ≠ 0 := fun h0 => by
    have h1 := (sa2 k n (fun _ => 0) 1 hn continuous_const (fun _ _ _ => rfl) (fun _ _ => rfl) (integrable_zero _ _ _) (fun _ _ _ => rfl) (fun _ _ => rfl)).2.1
      (by rw [Measure.measure_univ_eq_zero.1 h0, integral_zero_measure])
    have h2 := congrArg (fun f : AdelicBoundedContinuous k n => f 1) h1
    simp at h2
  let φ : G k n → G k n ⧸ RationalTimesCentre k n := fun g => ((g⁻¹ : G k n) : G k n ⧸ RationalTimesCentre k n)
  have hφ : Measurable φ := (QuotientGroup.continuous_mk.comp continuous_inv).measurable
  have hφl : ∀ h ∈ RationalTimesCentre k n, ∀ g, φ (h * g) = φ g := by
    intro h hh g
    show (((h * g)⁻¹ : G k n) : G k n ⧸ RationalTimesCentre k n) = ((g⁻¹ : G k n) : G k n ⧸ RationalTimesCentre k n)
    rw [_root_.mul_inv_rev]
    exact QuotientGroup.mk_mul_of_mem _ (inv_mem hh)
  have hφr : ∀ (c g : G k n), φ (g * c⁻¹) = c • φ g := by
    intro c g
    show (((g * c⁻¹)⁻¹ : G k n) : G k n ⧸ RationalTimesCentre k n) = c • ((g⁻¹ : G k n) : G k n ⧸ RationalTimesCentre k n)
    rw [_root_.mul_inv_rev, inv_inv, MulAction.Quotient.smul_mk, smul_eq_mul]
  refine ⟨(mu0 k n Set.univ)⁻¹ • (mu0 k n).map φ, ((mu0 k n Set.univ)⁻¹).toReal, ⟨?_⟩, ⟨fun c s hs' => ?_⟩, fun F hF => ?_⟩
  · rw [Measure.smul_apply, Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos htop]
  · have hs2 : MeasurableSet ((fun x => c • x) ⁻¹' s) := (continuous_const_smul c).measurable hs'
    simp only [Measure.smul_apply, smul_eq_mul]
    congr 1
    rw [Measure.map_apply hφ hs2, Measure.map_apply hφ hs', ← lintegral_indicator_one (hφ hs2), ← lintegral_indicator_one (hφ hs')]
    have hl : ∀ h ∈ RationalTimesCentre k n, ∀ g, (φ ⁻¹' s).indicator (1 : G k n → ℝ≥0∞) (h * g) = (φ ⁻¹' s).indicator 1 g := fun h hh g => by
      simp only [Set.indicator, Set.mem_preimage, hφl h hh g, Pi.one_apply]
    rw [← ((hs _ (measurable_one.indicator (hφ hs')) fun γ g _ => hl _ (rat_mem n γ) g).1 fun x g => hl _ (dia_mem_ZG n _) g).2 c⁻¹]
    refine lintegral_congr fun g => ?_
    simp only [Set.indicator, Set.mem_preimage, hφr c g, Pi.one_apply]
  · rw [integral_smul_measure, integral_map hφ.aemeasurable hF.aestronglyMeasurable, Complex.real_smul]

theorem main : ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.St_sa2 → GodementJacquet.St_coef → HarishChandraFunction.CuspFormCoefficientBoundedByXi := by
  intro slz sa2 hcoef k _ _ _ K _ m d j Ξ ψ hj hP hψ hX
  obtain ⟨μ, c, hμ1, hμ2, hμ⟩ := prob slz sa2 k (m + 1) m.succ_pos
  obtain ⟨l, hl1, hl2, -⟩ := hcoef k (m + 1) ψ μ hψ hμ1 hμ2
  refine ⟨μ, hμ1, hμ2, fun ν hν p hp => ?_⟩
  obtain ⟨ε, hε, hL⟩ := hP.lp p hp
  obtain ⟨C, hC⟩ := hX ε hε
  have : BorelSpace (GeneralLinearGroup.det : GL (Fin (m + 1)) K →* _).ker := ⟨rfl⟩
  have e : ∀ h : G k (m + 1), ∫ y, ψ (y.out⁻¹ * h) * star (ψ y.out⁻¹) ∂μ = c * ip (fun g => ψ (g * h)) ψ := fun h => by
    have := hμ (MatrixCoefficientIntegrand ψ h) (continuous_matrixCoefficientIntegrand hψ h)
    simp only [matrixCoefficientIntegrand_mk hψ, inv_inv] at this
    exact this
  refine (hL ν hν).of_le_mul (c := |c| * |C|) ?_ (ae_of_all _ fun h => ?_)
  · simp only [← hl1]
    exact (hl2.comp (hj.comp continuous_subtype_val)).aestronglyMeasurable
  · rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc, Real.norm_eq_abs, ← abs_mul]
    exact mul_le_mul_of_nonneg_left ((hC h.1).trans (le_abs_self _)) (abs_nonneg _)

end GeneralLinearForms.Proofs₂.HarishChandraFunction_l2c
