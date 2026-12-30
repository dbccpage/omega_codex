import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.RightReduction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal

def StepLeftSideProductForm {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] : Prop :=
  SplitOrbitalIntegrable (F := F) (k := k) → SplitOrbitalJointIntegrable (F := F) (k := k) → ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ), 2 * r < n → 0 < r →
  r < j → j < n → n < j + r →
  IsCompactMeasureNormalized Q.D → ∃ e : ℤ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ), Q.Test ω Φ →
  ∀ η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ g₁ g₂ : Q.x.G r,
  ∀ (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K),
    (∫ q, η q.2 * (Φ ((lowerUnipotentRow n r j q.2.1)⁻¹ *
        ((Q.factoredUnipotentSection n r (j - 1) q.1.1 q.1.2.1 q.1.2.2.1.1 q.1.2.2.1.2 *
          upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j - 1 + r - n + 1) r (Q.uT U) * g₁.val))⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) *
          (Q.factoredUnipotentSection n r (j - 1) 0 0 q.1.2.2.2.1 q.1.2.2.2.2 * upperLeftBlockEmbed n g₂.val)) * lowerUnipotentRow n r j q.2.2) *
        (conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) q.1.1 q.1.2.1 q.1.2.2.1.1 q.1.2.2.1.2)) *
          Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) 0 0 q.1.2.2.2.1 q.1.2.2.2.2)))
      ∂((Q.FactoredOrbitalMeasure n r (j - 1)).prod (muP Q.D r))) =
      ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) * ((‖(2 : Q.x.K) * Q.dv‖ ^ ((e : ℝ) + (r + n - j : ℕ) / 2) : ℝ) : ℂ) *
      ∫ q, MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U) q *
        SL Q n r j η g₁.val g₂.val U (lastRow Q q.1) (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) ∂MixedParameterMeasure Q n r j

theorem continuous_unipotentRow {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r < j) : Continuous (fun z : Fin r → x.K => lowerUnipotentRow n r j z) := by
  have e : (fun z : Fin r → x.K => lowerUnipotentRow n r j z) = fun z => 1 + vecMulVec (ev n (j - 1)) (padZeroVec n z) :=
    funext fun z => unipotentRow_eq_one_add_vecMulVec n r j hrj z
  rw [e]
  refine continuous_const.add ?_
  refine continuous_pi fun i => continuous_pi fun c => ?_
  simp only [vecMulVec_apply]
  exact continuous_const.mul ((continuous_apply c).comp (continuous_padZeroVec n r))

theorem isUnit_det_unipotentRow {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r < j) (z : Fin r → x.K) : IsUnit (lowerUnipotentRow n r j z).det := by
  have h := unipotentRow_mul_unipotentRow n r j hrj z (-z)
  rw [add_neg_cancel, unipotentRow_zero n r j hrj] at h
  exact IsUnit.of_mul_eq_one (lowerUnipotentRow n r j (-z)).det (by rw [← det_mul, h, det_one])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem redL_of {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
    (hLP : StepLeftSideProductForm (F := F) (k := k)) : RedLSt (F := F) (k := k) := by
  intro hI hJI G Q n r j h2r hr0 hrj hjn hl hD
  obtain ⟨e, he⟩ := hLP hI hJI G Q n r j h2r hr0 hrj hjn hl hD
  refine ⟨e, fun ω Φ hΦ η h1 h2 g₁ g₂ hh U => ?_⟩
  rw [← he ω Φ hΦ η h1 h2 g₁ g₂ hh U]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar Q
  have : SigmaFinite Q.D.dx := inferInstance
  have : SigmaFinite Q.splitQuotientMeasure := inferInstance
  have : SigmaFinite (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) (j - 1)) := by unfold QS.FactoredOrbitalMeasure; infer_instance
  have : SigmaFinite (muP Q.D (r' + 1)) := by unfold muP; infer_instance
  obtain ⟨V, hV, hinv⟩ := hΦ.1
  have hJ := joint_int2 Q (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) (j - 1)) (muP Q.D (r' + 1)) Φ V hV hinv
    (fun p => (Q.factoredUnipotentSection (m + 1) (r' + 1) (j - 1) p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 *
          upperLeftBlockEmbed (m + 1) (Q.upperLeftEmbedSplit (j - 1 + (r' + 1) - (m + 1) + 1) (r' + 1) (Q.uT U) * g₁.val))⁻¹ *
        Q.sX (m + 1) (r' + 1) (Q.shiftedIndicatorMatrix (m + 1) (r' + 1) (j - 1)) *
          (Q.factoredUnipotentSection (m + 1) (r' + 1) (j - 1) 0 0 p.2.2.2.1 p.2.2.2.2 * upperLeftBlockEmbed (m + 1) g₂.val))
    (fun p => conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection (m + 1) (r' + 1) (j - 1) p.1 p.2.1 p.2.2.1.1 p.2.2.1.2)) *
          Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection (m + 1) (r' + 1) (j - 1) 0 0 p.2.2.2.1 p.2.2.2.2))
    (fun x => lowerUnipotentRow (m + 1) (r' + 1) j x.1) (fun x => lowerUnipotentRow (m + 1) (r' + 1) j x.2)
    ((continuous_unipotentRow _ _ _ hrj).comp continuous_fst) ((continuous_unipotentRow _ _ _ hrj).comp continuous_snd)
    (fun _ => isUnit_det_unipotentRow _ _ _ hrj _) (fun _ => isUnit_det_unipotentRow _ _ _ hrj _) η
    (h1.continuous.integrable_of_hasCompactSupport h2) h2 (fun b => by
      have ht := test_translate Q ω Φ hΦ (lowerUnipotentRow (m + 1) (r' + 1) j b.1) (lowerUnipotentRow (m + 1) (r' + 1) j b.2)
        (isUnit_det_unipotentRow _ _ _ hrj _) (isUnit_det_unipotentRow _ _ _ hrj _)
      have := (hI G m r' h2r Q ω _ ht (j - 1) (by omega) (by omega) g₁ g₂).1 U
      refine this.congr (Filter.Eventually.of_forall fun p => ?_)
      simp only [QS.FactoredOrbitalIntegrand]
      ring)
  rw [integral_prod _ hJ]
  unfold QS.FactoredOrbitalIntegrand PhiEta
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only
  rw [← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring

end ArtinGaloisProofs.SplitOrbitStepPositive
