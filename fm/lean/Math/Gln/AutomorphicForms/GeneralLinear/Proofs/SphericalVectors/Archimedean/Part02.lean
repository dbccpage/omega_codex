import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanGlobal
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.Coefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanSphericalSecondPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SphericalVectors

theorem main : ConverseTheoremPreliminaries.SliceMeasureIntegration → ClassAdmissibility.ClassInnerProductProperties → AdelicAnalysis.St_cmp → JacquetFunctionals.St_k2 → CompactWeightProperties → WeightedMeanScalarProduct := by
  intro hs hT _ hk hb k _ _ _ _ 𝕜 _ ι _ A f ν i v φ x hν hv hφ hfx
  obtain ⟨cb, bb, _, _⟩ := hb 𝕜 f.n ν hν
  obtain ⟨hprob, hUK, _⟩ := hν
  have := (hs k f.n f.pos).1
  obtain ⟨hv1, _⟩ := id hv
  obtain ⟨hφ1, _⟩ := id hφ
  obtain ⟨Cv, hCv⟩ := hv1.bdd
  obtain ⟨Cφ, hCφ⟩ := hφ1.bdd
  have cj : Continuous (jA A i : GL (Fin f.n) 𝕜 → G k f.n) := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A i
  let F : G k f.n → GL (Fin f.n) 𝕜 → ℂ := fun g o => bK o * v (g * jA A i o * x) * conj (φ g)
  have cF : Continuous (Function.uncurry F) := by
    refine ((cb.comp continuous_snd).mul (hv1.cont.comp ((continuous_fst.mul (cj.comp continuous_snd)).mul continuous_const))).mul
      (continuous_conj.comp (hφ1.cont.comp continuous_fst))
  have hi : Integrable (Function.uncurry F) ((mu0 k f.n).prod ν) := by
    refine Integrable.of_bound cF.measurable.aestronglyMeasurable (2 * Cv * Cφ) ?_
    have h1 : ∀ᵐ p ∂((mu0 k f.n).prod ν), IsUnitaryGL p.2 := Measure.quasiMeasurePreserving_snd.ae hUK
    refine h1.mono fun p hp => ?_
    show ‖bK p.2 * v (p.1 * jA A i p.2 * x) * conj (φ p.1)‖ ≤ _
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have a1 := (bb p.2 hp).1
    have a2 := hCv (p.1 * jA A i p.2 * x)
    have a3 := hCφ p.1
    have := norm_nonneg (bK p.2)
    have := norm_nonneg (v (p.1 * jA A i p.2 * x))
    have := norm_nonneg (φ p.1)
    exact mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3 (by positivity) (by nlinarith)
  have key : ∀ o : GL (Fin f.n) 𝕜, IsUnitaryGL o → bK o * ip (fun g => v (g * (jA A i o * x))) φ = bK o * ip (fun g => v (g * x)) φ := by
    intro o ho
    by_cases h0 : bK o = 0
    · rw [h0, zero_mul, zero_mul]
    congr 1
    have hT' := (hT k f v φ hv hφ).2.1
    rw [hT', hT']
    congr 1; funext g
    have hu : IsUnitaryGL o⁻¹ := ((hk 𝕜 f.n).2.1 o o ho ho).2.1
    have hd : dd 𝕜 = 1 → (o⁻¹).val.det = 1 := by
      intro h
      have e1 := (bb o ho).2 h0 h
      have e2 : (o⁻¹).val.det * o.val.det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul]; simp
      rwa [e1, mul_one] at e2
    have := hfx o⁻¹ hu hd (g * x⁻¹)
    rw [_root_.mul_inv_rev, ← map_inv, ← mul_assoc, this]
  calc ip (mK ν (jA A i) fun g => v (g * x)) φ
      = ∫ g, ∫ o, F g o ∂ν ∂(mu0 k f.n) := by
        unfold ip mK
        exact integral_congr_ae (Eventually.of_forall fun g => (integral_mul_const _ _).symm)
    _ = ∫ o, ∫ g, F g o ∂(mu0 k f.n) ∂ν := integral_integral_swap hi
    _ = ∫ o, bK o * ip (fun g => v (g * x)) φ ∂ν := by
        refine integral_congr_ae (hUK.mono fun o ho => ?_)
        show ∫ g, F g o ∂(mu0 k f.n) = bK o * ip (fun g => v (g * x)) φ
        rw [← key o ho]
        unfold ip
        rw [← integral_const_mul]
        congr 1; funext g
        simp only [F]
        rw [mul_assoc g, mul_assoc]
    _ = _ := integral_mul_const _ _

end GeneralLinearForms.Proofs₂.ArchimedeanSphericalSecondPart
