import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.PairFourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal

section
variable {x : LocalCorrespondence.LF}

theorem continuous_padZeroVec (n r : ℕ) : Continuous (fun z : Fin r → x.K => padZeroVec n z) := by
  refine continuous_pi fun c => ?_
  by_cases h : c.val < r
  · simp only [padZeroVec, dif_pos h]; exact continuous_apply _
  · simp only [padZeroVec, dif_neg h]; exact continuous_const

theorem continuous_colUnipotent (n r j : ℕ) (hrj : r ≤ j) : Continuous (fun z : Fin r → x.K => upperUnipotentColumn n r j z) := by
  have e : (fun z : Fin r → x.K => upperUnipotentColumn n r j z) = fun z => 1 + vecMulVec (padZeroVec n z) (ev n j) :=
    funext fun z => unipotentCol_eq_one_add_vecMulVec n r j hrj z
  rw [e]
  refine continuous_const.add ?_
  refine continuous_pi fun i => continuous_pi fun c => ?_
  simp only [vecMulVec_apply]
  exact ((continuous_apply i).comp (continuous_padZeroVec n r)).mul continuous_const

theorem isUnit_det_colUnipotent (n r j : ℕ) (hrj : r ≤ j) (z : Fin r → x.K) : IsUnit (upperUnipotentColumn n r j z).det := by
  have h := unipotentCol_mul_unipotentCol n r j hrj z (-z)
  rw [add_neg_cancel, unipotentCol_zero n r j hrj] at h
  exact IsUnit.of_mul_eq_one (upperUnipotentColumn n r j (-z)).det (by rw [← det_mul, h, det_one])

def pairVecMulHomeo (r : ℕ) (a b : x.G r) : (Fin r → x.K) × (Fin r → x.K) ≃ₜ (Fin r → x.K) × (Fin r → x.K) where
  toFun y := (y.1 ᵥ* a.val, y.2 ᵥ* b.val)
  invFun y := (y.1 ᵥ* (a⁻¹).val, y.2 ᵥ* (b⁻¹).val)
  left_inv y := by simp [vecMul_vecMul]
  right_inv y := by simp [vecMul_vecMul]
  continuous_toFun := (continuous_fst.matrix_vecMul continuous_const).prodMk (continuous_snd.matrix_vecMul continuous_const)
  continuous_invFun := (continuous_fst.matrix_vecMul continuous_const).prodMk (continuous_snd.matrix_vecMul continuous_const)

end

section
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem firstColumn_columnMerge {n r j : ℕ} (h0 : 0 < n - (j - 1) - 1) (z : Fin r × Fin (n - j - 1) → Q.x.K) (ζ : Fin r → Q.x.K) :
    firstColumn Q (mergeZ Q z ζ) = ζ := by
  funext i
  simp only [firstColumn]
  rw [dif_pos h0]
  simp [mergeZ]

end

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem redR_holds {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] :
    RedRSt (F := F) (k := k) := by
  intro hI _ G Q n r j h2r hr0 hrj hjn hl hD ω Φ hΦ η h1 h2 g₁ g₂ U
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar Q
  have : SigmaFinite Q.D.dx := inferInstance
  have : SigmaFinite Q.splitQuotientMeasure := inferInstance
  let A := cornerG Q (j + (r' + 1) - (m + 1) + 1) (r' + 1) U g₁
  let M := fun p : (Fin (j - (r' + 1)) × Fin (r' + 1) → Q.x.K) × ((QL.TYd (m + 1) (r' + 1) j → Q.x.K) ×
      (((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K)) ×
        ((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K)))) =>
    (Q.factoredUnipotentSection (m + 1) (r' + 1) j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 *
      upperLeftBlockEmbed (m + 1) (Q.upperLeftEmbedSplit (j + (r' + 1) - (m + 1) + 1) (r' + 1) (Q.uT U) * g₁.val))⁻¹ *
      Q.sX (m + 1) (r' + 1) (Q.shiftedIndicatorMatrix (m + 1) (r' + 1) j) * (Q.factoredUnipotentSection (m + 1) (r' + 1) j 0 0 p.2.2.2.1 p.2.2.2.2 * upperLeftBlockEmbed (m + 1) g₂.val)
  let χ := fun p : (Fin (j - (r' + 1)) × Fin (r' + 1) → Q.x.K) × ((QL.TYd (m + 1) (r' + 1) j → Q.x.K) ×
      (((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K)) ×
        ((QL.TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K)))) =>
    conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection (m + 1) (r' + 1) j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2)) *
      Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection (m + 1) (r' + 1) j 0 0 p.2.2.2.1 p.2.2.2.2)
  let gf := fun ζ : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) => upperUnipotentColumn (m + 1) (r' + 1) j ((A⁻¹).val *ᵥ ζ.1)
  let hf := fun ζ : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) => upperUnipotentColumn (m + 1) (r' + 1) j ((g₂⁻¹).val *ᵥ ζ.2)
  let w := fun ζ : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) => SR Q (m + 1) (r' + 1) j η g₁.val g₂.val U ζ.1 ζ.2
  have hid : ∀ p ζ, MixedIntegrand Q (m + 1) (r' + 1) j Φ g₁.val g₂.val U (mergeP Q p ζ) = Φ ((gf ζ)⁻¹ * M p * hf ζ) * χ p := by
    intro p ζ
    have e1 : (Q.upperLeftEmbedSplit (j + (r' + 1) - (m + 1) + 1) (r' + 1) (Q.uT U) * g₁.val) *ᵥ ((A⁻¹).val *ᵥ ζ.1) = ζ.1 := by
      rw [mulVec_mulVec, show Q.upperLeftEmbedSplit (j + (r' + 1) - (m + 1) + 1) (r' + 1) (Q.uT U) * g₁.val = A.val from rfl,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    have e2 : g₂.val *ᵥ ((g₂⁻¹).val *ᵥ ζ.2) = ζ.2 := by
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    simp only [MixedIntegrand, mergeP, gf, hf, M, χ]
    rw [redR_matrix Q (m + 1) (r' + 1) j hrj hjn, psiS_factoredUnipotentSection Q _ _ j hrj, psiS_factoredUnipotentSection Q _ _ j hrj, e1, e2]
    ring
  have hgc : Continuous gf := (continuous_colUnipotent (m + 1) (r' + 1) j hrj.le).comp (continuous_const.matrix_mulVec continuous_fst)
  have hhc : Continuous hf := (continuous_colUnipotent (m + 1) (r' + 1) j hrj.le).comp (continuous_const.matrix_mulVec continuous_snd)
  have hw : Integrable w (muP Q.D (r' + 1)) ∧ HasCompactSupport w := by
    obtain ⟨k1, k2⟩ := pairHat_lc_cs Q.D (φ := fun y => η ((pairVecMulHomeo (r' + 1) A g₂) y))
      (h1.comp_continuous (pairVecMulHomeo (r' + 1) A g₂).continuous) (h2.comp_homeomorph (pairVecMulHomeo (r' + 1) A g₂))
    exact ⟨k1.continuous.integrable_of_hasCompactSupport k2, k2⟩
  have hF : ∀ b, Integrable (fun p => Φ ((gf b)⁻¹ * M p * hf b) * χ p) (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j) := by
    intro b
    have ht := test_translate Q ω Φ hΦ (gf b) (hf b) (isUnit_det_colUnipotent _ _ _ hrj.le _) (isUnit_det_colUnipotent _ _ _ hrj.le _)
    have := (hI G m r' h2r Q ω _ ht j hrj.le hjn g₁ g₂).1 U
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [QS.FactoredOrbitalIntegrand, M, χ]
    ring
  obtain ⟨V, hV, hinv⟩ := hΦ.1
  have : SigmaFinite (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j) := by unfold QS.FactoredOrbitalMeasure; infer_instance
  have : SigmaFinite (muP Q.D (r' + 1)) := by unfold muP; infer_instance
  have hJ0 := joint_int2 Q (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j) (muP Q.D (r' + 1)) Φ V hV hinv M χ gf hf hgc hhc
    (fun _ => isUnit_det_colUnipotent _ _ _ hrj.le _) (fun _ => isUnit_det_colUnipotent _ _ _ hrj.le _) w hw.1 hw.2 hF
  have hJ : Integrable (fun q => w q.2 * MixedIntegrand Q (m + 1) (r' + 1) j Φ g₁.val g₂.val U (mergeP Q q.1 q.2))
      ((Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j).prod (muP Q.D (r' + 1))) :=
    hJ0.congr (Filter.Eventually.of_forall fun q => by simp only [hid])
  rw [integral_congr_ae (Filter.Eventually.of_forall fun p => redR_fibre Q (m + 1) (r' + 1) j hrj hjn Φ η g₁ g₂ U p)]
  have hP := integral_prod _ hJ
  simp only at hP
  rw [← hP]
  have hm : m + 1 - (j - 1) - 1 = m + 1 - j - 1 + 1 := by omega
  have hmp : MeasurePreserving (mergeE Q (m + 1) (r' + 1) j hm) ((Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j).prod (muP Q.D (r' + 1)))
      (MixedParameterMeasure Q (m + 1) (r' + 1) j) := by
    have := mergeP_mp Q (m + 1) (r' + 1) j (by omega) hjn
    convert this using 1
    funext q
    exact mergeE_apply Q _ _ _ hm q
  rw [← hmp.integral_comp' (fun q => MixedIntegrand Q (m + 1) (r' + 1) j Φ g₁.val g₂.val U q *
    SR Q (m + 1) (r' + 1) j η g₁.val g₂.val U (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [mergeE_apply, mergeP, w]
  rw [firstColumn_columnMerge Q (by omega), firstColumn_columnMerge Q (by omega)]
  ring

end ArtinGaloisProofs.SplitOrbitStepPositive
