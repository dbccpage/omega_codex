import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.WhittakerFunctionalInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.InnerBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerStepLinearity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates (inn_eq_integral_fourierCharacter T_int FourierCharacter hh)

variable {n l : ℕ}

theorem inn_smul_add (hl : 0 < l) (hln : l < n) {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) {Φ Φ' : GL (Fin n) ℝ → ℂ}
    (hΦ : IsSmoothOnRealGroup Φ) (hΦ' : IsSmoothOnRealGroup Φ') (a : ℂ) (x y : Fin l → ℝ) (g : GL (Fin n) ℝ) :
    inn l F (a • Φ + Φ') x y g = a * inn l F Φ x y g + inn l F Φ' x y g := by
  have hL : (⟨l - 1, by omega⟩ : Fin n).val + 1 = l := by show l - 1 + 1 = l; omega
  have hp : (⟨l - 1, by omega⟩ : Fin l).val + 1 = l := by show l - 1 + 1 = l; omega
  have i1 := T_int _ hL _ hp x y g hF hΦ
  have i2 := T_int _ hL _ hp x y g hF hΦ'
  rw [inn_eq_integral_fourierCharacter, inn_eq_integral_fourierCharacter, inn_eq_integral_fourierCharacter, ← integral_const_mul, ← integral_add (i1.const_mul a) i2]
  congr 1
  funext ξ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem osc_smul_add (hl : 0 < l) (hln : l < n) {F : (Fin l → ℝ) → ℂ} (hF : Bump l F) {Φ Φ' : GL (Fin n) ℝ → ℂ}
    (hΦ : IsSmoothOnRealGroup Φ) (hΦ' : IsSmoothOnRealGroup Φ') (a : ℂ) (g : GL (Fin n) ℝ)
    (i1 : Integrable fun x => inn l F Φ x x g) (i2 : Integrable fun x => inn l F Φ' x x g) :
    osc l F (a • Φ + Φ') g = a * osc l F Φ g + osc l F Φ' g := by
  simp only [osc]
  rw [← integral_const_mul, ← integral_add (i1.const_mul a) i2]
  congr 1
  funext x
  exact inn_smul_add hl hln hF hΦ hΦ' a x x g

theorem main : ReductionTheory.St_mat → ConverseTheoremPreliminaries.St_r1 → St_ext → OscillatoryIntegralModerateGrowth → OscillatoryIntegralEquivariance → WhittakerFunctionalPartialInductionStep := by
  intro _ _ _ h2 h3 n l c T F _ hl hln hF hI
  obtain ⟨r, M, hb⟩ := hI.bd
  obtain ⟨r', M', A', ho⟩ := h2 n l r F hl hln hF
  have hUM : ∀ f ∈ SmoothRealPrincipalSeries n c, HasUniformModerateGrowth₂ r (T f) := fun f hf => by
    obtain ⟨A, hA⟩ := hb 0
    exact (hA f hf).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf f' hf' a
    rw [hI.lin f hf f' hf' a]
    funext g
    exact osc_smul_add hl hln hF (hUM f hf).1 (hUM f' hf').1 a g ((ho _ (hUM f hf)).1 g) ((ho _ (hUM f' hf')).1 g)
  · intro f y g
    have e : T (fun x => f (x * y)) = fun g => T f (g * y) := funext fun g => hI.rt f y g
    rw [e]
    simp only [osc, inn, mul_assoc]
  · refine ⟨r', M' + M, fun N => ?_⟩
    obtain ⟨A, hA⟩ := hb (N + M')
    refine ⟨A' * A, fun f hf => ⟨(ho _ (hUM f hf)).2.1, fun B hB => ?_⟩⟩
    have h4 := (hA f hf).2 B (by rwa [add_assoc])
    have h5 := (ho _ (hUM f hf)).2.2.2.1 N _ h4
    rwa [mul_assoc]
  · intro f hf
    exact h3 n l r F _ hl hln hF (hUM f hf) (hI.eq f hf)

end GeneralLinearForms.GodementJacquet.WhittakerStepLinearity
