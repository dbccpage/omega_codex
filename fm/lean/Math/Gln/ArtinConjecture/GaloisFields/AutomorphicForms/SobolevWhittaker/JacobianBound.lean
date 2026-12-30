import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.HaarCoordinates
set_option autoImplicit false
open NumberField Matrix MeasureTheory IsDedekindDomain Set
open scoped Classical Matrix.Norms.Operator ENNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicAnalyticInputs
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

theorem continuous_Ea (a : LieAlgebraBasisIndex k r) : Continuous (OneParameterSubgroup a) := by
  refine continuous_pi fun w => ?_
  by_cases h : a.1 = w.1
  · have e1 : (fun s : ℝ => OneParameterSubgroup a s w) = fun s => NormedSpace.exp (s • a.X) := funext fun s => by simp [OneParameterSubgroup, h]
    rw [e1]
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  · have e1 : (fun s : ℝ => OneParameterSubgroup a s w) = fun _ => 1 := funext fun s => by simp [OneParameterSubgroup, h]
    rw [e1]; exact continuous_const

theorem Gl_cont : ∀ l : List (LieAlgebraBasisIndex k r), Continuous (OneParameterProduct l)
  | [] => continuous_const
  | a :: l => ((continuous_Ea a).comp (continuous_apply a)).mul (Gl_cont l)

theorem continuous_exponentialCoordinateMap : Continuous (ExponentialCoordinateMap (k := k) (r := r)) := ιC.continuous.comp (Gl_cont lets)

def InvertibleAtComplexPlaces (k : Type) [Field k] [NumberField k] (r : ℕ) : Set (InfinitePlaceMatrices k r) := {m | ∀ w, (of (m.2 w)).det ≠ 0}

theorem isOpen_invertibleAtComplexPlaces : IsOpen (InvertibleAtComplexPlaces k r) := by
  have : InvertibleAtComplexPlaces k r = ⋂ w, (fun m : InfinitePlaceMatrices k r => m.2 w) ⁻¹' {x | (of x).det ≠ 0} := by
    ext m; simp [InvertibleAtComplexPlaces]
  rw [this]
  exact isOpen_iInter_of_finite fun w => LocalHarmonicAnalysis.Lr.Z.det_open.preimage ((continuous_apply w).comp continuous_snd)

theorem Pc_subset (δ : ℝ) : ExponentialCube (k := k) (r := r) δ ⊆ InvertibleAtComplexPlaces k r := by
  rintro _ ⟨t, -, rfl⟩ w
  have e1 : of ((ExponentialCoordinateMap (k := k) (r := r) (δ • t)).2 w) = ((eG (P δ t)).1.2 w).val := by rw [complexPart_eq_oneParameterProduct]; rfl
  rw [e1]; exact ((eG (P δ t)).1.2 w).det_ne_zero

theorem isCompact_Pc (δ : ℝ) : IsCompact (ExponentialCube (k := k) (r := r) δ) :=
  isCompact_Icc.image (continuous_exponentialCoordinateMap.comp (continuous_const_smul δ))

theorem continuousOn_eX_invertibleAtComplexPlaces : ContinuousOn (fun m : InfinitePlaceMatrices k r => RankinSelbergTheory.E5.eX ((m, 1) : InfinitePlaceMatrices k r × GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k))) (InvertibleAtComplexPlaces k r) := by
  refine ContinuousOn.prodMk (ContinuousOn.prodMk (continuous_pi fun w => isEmptyElim w).continuousOn ?_)
    continuousOn_const
  refine continuousOn_pi.2 fun w => ?_
  exact LocalHarmonicAnalysis.Lr.Z.continuousOn_un.comp ((continuous_apply w).comp continuous_snd).continuousOn fun m hm => hm w

theorem jacobianFactor_continuousOn : ContinuousOn (RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r)) (InvertibleAtComplexPlaces k r) := by
  unfold RankinSelbergTheory.GodementJacquetTestFunction₂.RR
  refine ContinuousOn.mul ?_ ?_
  · rw [Finset.univ_eq_empty]; exact continuousOn_const
  · refine continuousOn_finset_prod _ fun w _ => ?_
    refine ContinuousOn.inv₀ ?_ fun m hm => pow_ne_zero _ (norm_ne_zero_iff.2 (hm w))
    exact ((LocalHarmonicAnalysis.Lr.Z.det_cont.comp ((continuous_apply w).comp continuous_snd)).norm.pow _).continuousOn

theorem jacobianFactor_pos (m : InfinitePlaceMatrices k r) (hm : m ∈ InvertibleAtComplexPlaces k r) : 0 < RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m := by
  unfold RankinSelbergTheory.GodementJacquetTestFunction₂.RR
  rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  exact Finset.prod_pos fun w _ => inv_pos.2 (pow_pos (norm_pos_iff.2 (hm w)) _)

theorem cube_ball : Icc (0 : LieAlgebraBasisIndex k r → ℝ) 1 ⊆ Metric.closedBall 0 1 := by
  intro t ht
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_
  rw [Real.norm_eq_abs, abs_le]
  have h0 : (0 : ℝ) ≤ t a := ht.1 a
  exact ⟨by linarith, ht.2 a⟩

instance volC_haar : (volume : Measure (AutomorphicRepresentationsGL.CP k → Fin r → Fin r → ℂ)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure _
instance volR_haar : (volume : Measure (AutomorphicRepresentationsGL.RP k → Fin r → Fin r → ℝ)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure _
instance volW_haar : (volume : Measure (InfinitePlaceMatrices k r)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

theorem jac_cube : ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    volume (Icc (0 : LieAlgebraBasisIndex k r → ℝ) 1) ≤ K * volume (ExponentialCube (k := k) (r := r) δ) ∧
    ∀ Φ : InfinitePlaceMatrices k r → ℝ≥0∞, Measurable Φ →
      ∫⁻ t in Icc (0 : LieAlgebraBasisIndex k r → ℝ) 1, Φ (ExponentialCoordinateMap (δ • t)) ≤ K * ∫⁻ m in ExponentialCube (k := k) (r := r) δ, Φ m := by
  obtain ⟨δ, hδ, K, hK, H⟩ := jac_push (volume : Measure (LieAlgebraBasisIndex k r → ℝ)) (volume : Measure (InfinitePlaceMatrices k r)) ExponentialCoordinateMap cwE hasStrictFDerivAt_Fm
  refine ⟨δ, hδ, K, hK, H _ cube_ball, fun Φ hΦ => ?_⟩
  have hF : Measurable fun t : LieAlgebraBasisIndex k r → ℝ => ExponentialCoordinateMap (k := k) (r := r) (δ • t) :=
    (continuous_exponentialCoordinateMap.comp (continuous_const_smul δ)).measurable
  have hle : (volume.restrict (Icc (0 : LieAlgebraBasisIndex k r → ℝ) 1)).map (fun t => ExponentialCoordinateMap (k := k) (r := r) (δ • t)) ≤
      K • volume.restrict (ExponentialCube (k := k) (r := r) δ) := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.map_apply hF hs, Measure.restrict_apply (hF hs), Measure.smul_apply, Measure.restrict_apply hs,
      smul_eq_mul]
    refine (H _ (inter_subset_right.trans cube_ball)).trans (mul_le_mul_of_nonneg_left (measure_mono ?_) (by positivity))
    rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, t, h2, rfl⟩
  calc ∫⁻ t in Icc (0 : LieAlgebraBasisIndex k r → ℝ) 1, Φ (ExponentialCoordinateMap (δ • t))
      = ∫⁻ m, Φ m ∂(volume.restrict (Icc (0 : LieAlgebraBasisIndex k r → ℝ) 1)).map (fun t => ExponentialCoordinateMap (k := k) (r := r) (δ • t)) :=
        (lintegral_map hΦ hF).symm
    _ ≤ ∫⁻ m, Φ m ∂(K • volume.restrict (ExponentialCube (k := k) (r := r) δ)) := lintegral_mono' hle le_rfl
    _ = K * ∫⁻ m in ExponentialCube (k := k) (r := r) δ, Φ m := lintegral_smul_measure _ _

end ArtinGaloisProofs.WhittakerSobolevBound
