import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.HessenbergFourier.MeasurePreservingMaps
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix
open scoped Classical NNReal
noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
namespace ArtinGaloisProofs.HessenbergFourierIdentity
variable {x : LocalCorrespondence.LF} {n : ℕ}

instance bK (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩

example : SecondCountableTopology x.K := inferInstance
example (S : Type) [Fintype S] : BorelSpace (S → x.K) := inferInstance
example (S : Type) [Fintype S] : BorelSpace (S → S → x.K) := inferInstance

abbrev muM (D : LocalCorrespondence.Ms x) (n : ℕ) : Measure (Fin n → Fin n → x.K) :=
  Measure.pi fun _ => Measure.pi fun _ => D.dx

theorem pi_smul_nn {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (c : ℝ≥0) : Measure.pi (fun _ : ι => c • ν) = c ^ Fintype.card ι • Measure.pi fun _ : ι => ν := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  simp [ENNReal.coe_pow]

theorem mat_map (D : LocalCorrespondence.Ms x) (g : GL (Fin n) x.K) :
    (muM D n).map (fun m i => m i ᵥ* g.val) = ENNReal.ofReal (‖g.val.det‖⁻¹ ^ n) • muM D n := by
  have := D.haar
  have hrow : (Measure.pi fun _ : Fin n => D.dx).map (fun y : Fin n → x.K => y ᵥ* g.val) =
      (Real.toNNReal ‖g.val.det‖⁻¹) • Measure.pi fun _ : Fin n => D.dx := by
    have h := SymplecticTransfer.vec_map_vecMul (Measure.pi fun _ : Fin n => D.dx) g
    have e1 : ENNReal.ofReal ‖g.val.det‖⁻¹ = ((Real.toNNReal ‖g.val.det‖⁻¹ : ℝ≥0) : ENNReal) := rfl
    rw [e1, ← ENNReal.smul_def] at h
    exact h
  have hsf : ∀ i : Fin n, SigmaFinite ((Measure.pi fun _ : Fin n => D.dx).map (fun y : Fin n → x.K => y ᵥ* g.val)) :=
    fun _ => by rw [hrow]; infer_instance
  rw [Measure.pi_map_pi (hμ := hsf) (f := fun _ (y : Fin n → x.K) => y ᵥ* g.val)
    (fun _ => (continuous_id.matrix_vecMul continuous_const).measurable.aemeasurable)]
  simp only [hrow]
  rw [pi_smul_nn, Fintype.card_fin, ENNReal.smul_def]
  congr 1
  rw [ENNReal.ofReal_pow (inv_nonneg.2 (norm_nonneg _))]
  simp [ENNReal.ofReal, ENNReal.coe_pow]

def rmul (g : GL (Fin n) x.K) : (Fin n → Fin n → x.K) ≃ₜ (Fin n → Fin n → x.K) where
  toFun m i := m i ᵥ* g.val
  invFun m i := m i ᵥ* (g⁻¹).val
  left_inv m := by funext i; simp
  right_inv m := by funext i; simp
  continuous_toFun := continuous_pi fun i => (continuous_apply i).matrix_vecMul continuous_const
  continuous_invFun := continuous_pi fun i => (continuous_apply i).matrix_vecMul continuous_const

theorem integral_rmul (D : LocalCorrespondence.Ms x) (g : GL (Fin n) x.K) (F : (Fin n → Fin n → x.K) → ℂ) :
    ∫ m, F m ∂muM D n = ((‖g.val.det‖ ^ n : ℝ) : ℂ) * ∫ m, F (fun i => m i ᵥ* g.val) ∂muM D n := by
  have h := SymplecticTransfer.integral_of_map (μ := muM D n) (rmul g) (by positivity) (mat_map D g) F
  change ∫ m, F (fun i => m i ᵥ* g.val) ∂muM D n = _ at h
  rw [h, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 g.det_ne_zero)]
  simp

theorem unif_lc {E : Type} [SeminormedAddCommGroup E] {f : E → ℂ} (h1 : IsLocallyConstant f)
    (h2 : HasCompactSupport f) : ∃ δ > 0, ∀ z z', ‖z - z'‖ < δ → f z = f z' := by
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (s := tsupport f) (c := fun c : ℂ => f ⁻¹' {c}) h2
    (fun c => h1.isOpen_fiber c) (fun x _ => Set.mem_iUnion.2 ⟨f x, rfl⟩)
  have key : ∀ z ∈ tsupport f, ∀ z', ‖z' - z‖ < δ → f z' = f z := fun z hz z' e => by
    obtain ⟨c, hc⟩ := hδ z hz
    have a : f z = c := hc (Metric.mem_ball_self δ0)
    have b : f z' = c := hc (by rw [Metric.mem_ball, dist_eq_norm]; exact e)
    rw [a, b]
  refine ⟨δ, δ0, fun z z' e => ?_⟩
  by_cases a : z ∈ tsupport f
  · exact (key z a z' (by rwa [norm_sub_rev])).symm
  by_cases b : z' ∈ tsupport f
  · exact key z' b z e
  rw [image_eq_zero_of_notMem_tsupport a, image_eq_zero_of_notMem_tsupport b]

end ArtinGaloisProofs.HessenbergFourierIdentity
