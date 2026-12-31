import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MirabolicFourierCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part04

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierExpansionOneStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.FourierCoefficientFourthPart

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → AdelicAnalysis.St_four → ReductionTheory.St_mat → ReductionTheory.St_rep → MirabolicExpansion.St_co1 → MirabolicCoefficientProperties → St_exp1 := by
  intro hp _ hf hm hr _ hC k _ _ _ n c Φ j p h g hc hΦ hQ h0 hpj hz hs
  obtain ⟨cc, iq, -, hcf⟩ := hC k n c Φ j hΦ hQ p hpj
  set F : (Fin p → Ad k) → ℂ := fun x => co c p Φ (col p x * g) with hF
  have cF : Continuous F := cc.comp (cont_col.mul continuous_const)
  have pF : Per F := by
    intro ξ x
    have e : (col p (ra ξ) : G k n) = rat (col p ξ) := (((hm k n).map (Ad k) (algebraMap k (Ad k))).1 p ξ).symm
    have q : IsUnipotentFromRow p (col p ξ : GL (Fin n) k) := ((hm k n).qz p h.le _).2 ⟨_, 1, ((hm k n).col p ξ ξ).1, by simp⟩
    simp only [hF]
    rw [((hm (Ad k) n).col p (ra ξ) x).2.1, e, mul_assoc, iq _ _ q]
  have c0 : cf F 0 = 0 := by
    have : ∀ x : Fin p → Ad k, ra (0 : Fin p → k) ⬝ᵥ x = 0 := fun x => by simp [ra, dotProduct]
    simp only [cf, this, psi_zero hp, map_one, mul_one]
    exact hz
  have c1 : ∀ ξ : NonzeroVector k p, cf F (c • ξ.1) = co c (p - 1) Φ (rat (up h.le (rep ξ.1)) * g) := by
    intro ξ
    rw [← hcf h (rep ξ.1) g h0, ((hr k n p h.le h0).1 ξ.1 ξ.2)]
    simp only [cf, ra_smul_dotProduct, hF]
  have inj : Function.Injective (fun ξ : NonzeroVector k p => c • ξ.1) := fun a b e => Subtype.ext (smul_right_injective _ hc e)
  have out : ∀ ξ ∉ Set.range (fun ξ : NonzeroVector k p => c • ξ.1), cf F ξ = 0 := by
    intro ξ hξ
    by_cases z : ξ = 0
    · rw [z, c0]
    · exact absurd ⟨⟨c⁻¹ • ξ, smul_ne_zero (inv_ne_zero hc) z⟩, by simp [smul_smul, hc]⟩ hξ
  have sm : Summable fun ξ => ‖cf F ξ‖ := by
    rw [← inj.summable_iff (fun ξ hξ => by rw [out ξ hξ, norm_zero])]
    simpa only [Function.comp_def, c1] using hs
  have := hf k (Fin p) F cF pF sm 0
  simp only [dotProduct_zero, psi_zero hp, mul_one] at this
  rw [← inj.hasSum_iff out] at this
  simp only [Function.comp_def, c1] at this
  simpa only [hF, col_zero (hm (Ad k) n), one_mul] using this

end GeneralLinearForms.Proofs₂.FourierExpansionOneStep
