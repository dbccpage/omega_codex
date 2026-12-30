import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.Continuity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem main {m r' : ℕ} (hmr : 2 * (r' + 1) < m + 1) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (hT : Q.Test ω Φ)
    (a₁ a₂ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) (h₁ : a₁.det ≠ 0) (h₂ : a₂.det ≠ 0) :
    (∫⁻ b, ∫⁻ y, (‖Q.SplitUnfoldingIntegrand (m + 1) (r' + 1) Φ ((-(2 * Q.dv)) • a₁) ((2 * Q.dv) • a₂) b y‖₊ : ENNReal)
        ∂Q.SplitSliceProductMeasure (m + 1) (r' + 1) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) =
      ENNReal.ofReal ((‖a₁.det‖ * ‖a₂.det‖) ^ (-((m + 1 : ℝ) - (r' + 1) - 1))) *
      (∫⁻ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K), ∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
          (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) a₁ a₂ p‖₊ : ENNReal)
        ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) ∧
    ((∫⁻ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K), ∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
          (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) a₁ a₂ p‖₊ : ENNReal)
        ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) < ⊤ →
      ∫ b, ∫ y, Q.SplitUnfoldingIntegrand (m + 1) (r' + 1) Φ ((-(2 * Q.dv)) • a₁) ((2 * Q.dv) • a₂) b y
          ∂Q.SplitSliceProductMeasure (m + 1) (r' + 1) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)) =
        ((‖a₁.det‖ * ‖a₂.det‖ : ℝ) : ℂ) ^ (-((m + 1 : ℂ) - (r' + 1) - 1)) *
        ∫ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K),
          (∫ p, Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
            (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) a₁ a₂ p ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1)) *
          (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) := by
  have := Q.D.haar
  have u₁ : IsUnit a₁.det := isUnit_iff_ne_zero.2 h₁
  have u₂ : IsUnit a₂.det := isUnit_iff_ne_zero.2 h₂
  have t0 : (2 : Q.x.K) * Q.dv ≠ 0 := mul_ne_zero two_ne_zero (splitDelta_ne_zero Q)
  have hc₁ : ((-(2 * Q.dv)) • a₁).det ≠ 0 := by
    rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 t0)) h₁
  have hc₂ : ((2 * Q.dv) • a₂).det ≠ 0 := by
    rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ t0) h₂
  obtain ⟨hφm, hφ⟩ := phi_map Q hmr a₁ a₂ u₁ u₂
  have sc : SecondCountableTopology Q.x.K := inferInstance
  have sq : SigmaFinite (Measure.pi fun _ : QL.TA (m + 1) (r' + 1) => Q.splitQuotientMeasure) := inferInstance
  have sq' : SigmaFinite (Measure.pi fun _ : QL.InertMiddleCoordinates (m + 1) (r' + 1) => Q.splitQuotientMeasure) := inferInstance
  have s1 : SigmaFinite ((Measure.pi fun _ : QL.UpperTriangularTailIndex (m + 1) (r' + 1) => Q.D.dx).prod
    (Measure.pi fun _ : Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) => Q.D.dx)) := inferInstance
  have s2 : SigmaFinite (((Measure.pi fun _ : QL.UpperTriangularTailIndex (m + 1) (r' + 1) => Q.D.dx).prod
    (Measure.pi fun _ : Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) => Q.D.dx)).prod
    ((Measure.pi fun _ : QL.UpperTriangularTailIndex (m + 1) (r' + 1) => Q.D.dx).prod
    (Measure.pi fun _ : Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) => Q.D.dx))) := inferInstance
  have : SigmaFinite (Q.SplitOrbitalMeasure (m + 1) (r' + 1)) := by unfold QS.SplitOrbitalMeasure; infer_instance
  have s3 : SigmaFinite ((Measure.pi fun _ : QL.InertMiddleCoordinates (m + 1) (r' + 1) => Q.splitQuotientMeasure).prod
    (Measure.pi fun _ : QL.OffBlockIndex (m + 1) (r' + 1) => Q.D.dx)) := inferInstance
  have : SigmaFinite (Q.SplitSliceProductMeasure (m + 1) (r' + 1)) := by unfold QS.SplitSliceProductMeasure; infer_instance
  have hx : 0 < ‖a₁.det‖ * ‖a₂.det‖ := mul_pos (norm_pos_iff.2 h₁) (norm_pos_iff.2 h₂)
  have bo0 : BorelSpace (QL.Tri (r' + 1) → Q.x.K) := inferInstance
  have sc0 : SecondCountableTopology (QL.Tri (r' + 1) → Q.x.K) := inferInstance
  have bo1 : BorelSpace (QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) := inferInstance
  have sc1 : SecondCountableTopology (QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) := inferInstance
  have bo2 : BorelSpace (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K) := inferInstance
  have sc2 : SecondCountableTopology (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K) := inferInstance
  have bo3 : BorelSpace (Fin (r' + 1) → Q.x.K) := inferInstance
  have sc3 : SecondCountableTopology (Fin (r' + 1) → Q.x.K) := inferInstance
  have bo4 : BorelSpace (QL.TA (m + 1) (r' + 1) → Q.x.K) := inferInstance
  have sc4 : SecondCountableTopology (QL.TA (m + 1) (r' + 1) → Q.x.K) := inferInstance
  have bo5 : BorelSpace (QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) := inferInstance
  have sc5 : SecondCountableTopology (QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) := inferInstance
  have bo6 : BorelSpace (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K) := inferInstance
  have sc6 : SecondCountableTopology (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K) := inferInstance
  have pb0 : BorelSpace ((QL.Tri (r' + 1) → Q.x.K) × (QL.Tri (r' + 1) → Q.x.K)) := inferInstance
  have ps0 : SecondCountableTopology ((QL.Tri (r' + 1) → Q.x.K) × (QL.Tri (r' + 1) → Q.x.K)) := inferInstance
  have pb1 : BorelSpace ((QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) := inferInstance
  have ps1 : SecondCountableTopology ((QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) := inferInstance
  have pb2 : BorelSpace (((QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) := inferInstance
  have ps2 : SecondCountableTopology (((QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) := inferInstance
  have pb3 : BorelSpace (((QL.Tri (r' + 1) → Q.x.K) × (QL.Tri (r' + 1) → Q.x.K)) × (((QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K))) := inferInstance
  have ps3 : SecondCountableTopology (((QL.Tri (r' + 1) → Q.x.K) × (QL.Tri (r' + 1) → Q.x.K)) × (((QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K))) := inferInstance
  have pb4 : BorelSpace ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) := inferInstance
  have ps4 : SecondCountableTopology ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) := inferInstance
  have pb5 : BorelSpace ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) := inferInstance
  have ps5 : SecondCountableTopology ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) := inferInstance
  have pb6 : BorelSpace (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) × ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K))) := inferInstance
  have ps6 : SecondCountableTopology (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) × ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K))) := inferInstance
  have pb7 : BorelSpace ((QL.TA (m + 1) (r' + 1) → Q.x.K) × (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) × ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)))) := inferInstance
  have ps7 : SecondCountableTopology ((QL.TA (m + 1) (r' + 1) → Q.x.K) × (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) × ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)))) := inferInstance
  have pb8 : BorelSpace (((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) × ((QL.TA (m + 1) (r' + 1) → Q.x.K) × (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) × ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K))))) := inferInstance
  have ps8 : SecondCountableTopology (((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) × ((QL.TA (m + 1) (r' + 1) → Q.x.K) × (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) × ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K))))) := inferInstance
  have hχc : Continuous fun z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) =>
      (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ) :=
    continuous_subtype_val.comp (Q.D.cont.comp ((continuous_apply _).comp continuous_snd |>.sub
      ((continuous_apply _).comp continuous_fst)))
  obtain ⟨k1, k2⟩ := assemble2 (unfoldingChangeOfVariables Q hmr a₁ a₂) hφm _ (pow_pos hx (m + 1 - (r' + 1) - 1)) hφ
    (fun q => Q.SplitUnfoldingIntegrand (m + 1) (r' + 1) Φ ((-(2 * Q.dv)) • a₁) ((2 * Q.dv) • a₂) q.1 q.2)
    (fun q => Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) q.1.1)
      (Q.nUp (m + 1) (r' + 1) (r' + 1) q.1.2) Φ) a₁ a₂ q.2)
    (fun z => (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ)) (fun z => Circle.norm_coe _)
    (fun q => unfolding_integrand_pointwise_eq Q hmr Φ a₁ a₂ u₁ u₂ q)
    (f_cont Q hmr hT _ _ hc₁ hc₂).aestronglyMeasurable (g_cont Q hmr hT a₁ a₂ h₁ h₂).aestronglyMeasurable
    (hχc.comp continuous_fst).aestronglyMeasurable
  have hN : (((m + 1 - (r' + 1) - 1 : ℕ)) : ℝ) = (m + 1 : ℝ) - (r' + 1) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have e1 : ((‖a₁.det‖ * ‖a₂.det‖) ^ (m + 1 - (r' + 1) - 1))⁻¹ =
      (‖a₁.det‖ * ‖a₂.det‖) ^ (-((m + 1 : ℝ) - (r' + 1) - 1)) := by
    rw [Real.rpow_neg hx.le, ← hN, Real.rpow_natCast]
  have e2 : ((((‖a₁.det‖ * ‖a₂.det‖) ^ (m + 1 - (r' + 1) - 1) : ℝ) : ℂ))⁻¹ =
      ((‖a₁.det‖ * ‖a₂.det‖ : ℝ) : ℂ) ^ (-((m + 1 : ℂ) - (r' + 1) - 1)) := by
    rw [← Complex.ofReal_inv, e1, Complex.ofReal_cpow hx.le]
    congr 1
    push_cast; ring
  refine ⟨?_, fun hfin => ?_⟩
  · rw [← e1]; exact k1
  · rw [← e2]; exact k2 hfin

end ArtinGaloisProofs.SplitUnfolding

theorem ArtinGalois.EllipticWhittakerLocal.splitPointwiseUnfoldingAllFields_holds : ArtinGalois.EllipticWhittakerLocal.SplitPointwiseUnfoldingAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitPointwiseUnfoldingAllFields ArtinGalois.EllipticWhittakerLocal.SplitPointwiseUnfolding
  intro F k _ _ _ _ _ G m r' hmr Q _ _ ω Φ hT a₁ a₂ h₁ h₂
  exact ArtinGaloisProofs.SplitUnfolding.main Q hmr hT a₁ a₂ h₁ h₂
