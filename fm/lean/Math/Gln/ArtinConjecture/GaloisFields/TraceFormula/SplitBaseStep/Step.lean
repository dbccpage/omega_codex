import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitBaseStep.PointwiseSides
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepZero
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

set_option maxHeartbeats 800000 in
theorem step (hcore : SplitFibrewiseChangeOfVariables (F := F) (k := k)) (hint : SplitOrbitalIntegrable (F := F) (k := k)) :
    SplitFactoredStepZero (F := F) (k := k) := by
  intro G m r' hmr Q a εf rr _hL _hD _hDy j hj1 hj2 hP
  refine ⟨1, fun ω Φ hΦ η h1 h2 g₁ g₂ => ?_⟩
  have hDh : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  obtain ⟨T, hT1, hTf, hT, hid⟩ := hcore G Q (m + 1) (r' + 1) j hmr hj1 hP (Phg Q Φ g₁ g₂)
  simp only [Units.val_one, map_one, norm_one, mul_one, Complex.ofReal_one, Complex.one_cpow, one_mul]
  rw [split_orbital_eq_integral_factoredOrbitalMeasure Q (show j - 1 + (r' + 1) ≤ m + 1 by omega), split_orbital_eq_integral_factoredOrbitalMeasure Q hP]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun p => integrand_eq_norm_det_mul_integral Q (by omega) hj1 Φ η g₁ g₂ p)]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun q => eq_integral_integral_mul_levelRightIntegrand Q (by omega) (by omega) Φ η g₁ g₂ q)]
  rw [integral_const_mul]
  congr 1
  have he : ∀ (y : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) (w : ((Fin (j - (r' + 1)) × Fin (r' + 1) → Q.x.K) × ((QL.TYd (m + 1) (r' + 1) j → Q.x.K) × (((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K)) × ((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K))))) × ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K))),
      ‖ee Q (r' + 1) y w‖ = 1 := fun y w => Circle.norm_coe _
  have hem : Measurable (Function.uncurry (ee Q (r' + 1) (W := ((Fin (j - (r' + 1)) × Fin (r' + 1) → Q.x.K) × ((QL.TYd (m + 1) (r' + 1) j → Q.x.K) × (((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K)) × ((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K)))))))) := by
    have hcont : Measurable (fun z : ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) × (((Fin (j - (r' + 1)) × Fin (r' + 1) → Q.x.K) × ((QL.TYd (m + 1) (r' + 1) j → Q.x.K) × (((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K)) × ((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K))))) × ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K))) =>
        -(∑ i, z.1.1 i * z.2.2.1 i) + ∑ i, z.1.2 i * z.2.2.2 i) := by fun_prop
    have hψ : Measurable (fun a : Q.x.K => (Q.D.ψ a : ℂ)) := (continuous_subtype_val.comp Q.D.cont).measurable
    exact hψ.comp hcont
  have he0 : ∀ w : ((Fin (j - (r' + 1)) × Fin (r' + 1) → Q.x.K) × ((QL.TYd (m + 1) (r' + 1) j → Q.x.K) × (((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K)) × ((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K))))) × ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)), ee Q (r' + 1) (W := ((Fin (j - (r' + 1)) × Fin (r' + 1) → Q.x.K) × ((QL.TYd (m + 1) (r' + 1) j → Q.x.K) × (((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K)) × ((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K)))))) 0 w = 1 := fun w => by
    simp [ee]
  have hid' : ∀ y w, LowerLevelEtaIntegrand Q (m + 1) (r' + 1) j (Phg Q Φ g₁ g₂) y (T (y, w)).2 =
      ee Q (r' + 1) y w * LevelRightIntegrand Q (m + 1) (r' + 1) j (Phg Q Φ g₁ g₂) w := fun y w => hid y w.1 w.2
  have hL0 : Integrable (LowerLevelEtaIntegrand Q (m + 1) (r' + 1) j (Phg Q Φ g₁ g₂) 0) (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) (j - 1)) := by
    have hI := (hint G m r' hmr Q ω Φ hΦ (j - 1) (by omega) (by omega) g₁ g₂).1 (fun _ => 0)
    refine hI.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [QS.FactoredOrbitalIntegrand, LowerLevelEtaIntegrand, Phg, Prod.fst_zero, Prod.snd_zero, nRow_zero, inv_one, one_mul, mul_one]
    rw [emb_one Q (by omega), one_mul, pull_g]
  have hηt : Integrable (fun y : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) => η (y.1 ᵥ* g₁.val, y.2 ᵥ* g₂.val))
      (mu2 Q.D (r' + 1)) := by
    let φ := (SymplecticTransfer.vecMulH g₁).prodCongr (SymplecticTransfer.vecMulH g₂)
    have hc : Continuous (η ∘ φ) := h1.continuous.comp φ.continuous
    exact hc.integrable_of_hasCompactSupport (h2.comp_homeomorph φ)
  rw [fubini_integral_swap_transfer (mu2 Q.D (r' + 1)) (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) (j - 1))
    ((Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j).prod (mu2 Q.D (r' + 1))) T hT1 hTf hT _ _ _ he hem 0 he0 hid' hL0 _ hηt]
  rw [integral_prod _ (fubini_integrable_integral_mul_levelRightIntegrand (mu2 Q.D (r' + 1)) (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) (j - 1))
    ((Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j).prod (mu2 Q.D (r' + 1))) T hTf _ _ _ he hem 0 he0 hid' hL0 _ hηt)]

end ArtinGaloisProofs.SplitOrbitStepZero
