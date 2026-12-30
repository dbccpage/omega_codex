import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.GramFormDualVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Top
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PDcAtEveryPrime p h R)

theorem Kx_le_eig_atEveryPrime : D.Kx ≤ Eig D.β (D.T.map restrictYZero) D.x := Submodule.span_mono fun _ h => h.1

theorem finiteDimensional_Kx_atEveryPrime : FiniteDimensional D.K D.Kx := by
  obtain ⟨xs, ws, he⟩ := D.eb
  have := (he.2.2.2.2 D.x).2.2.1
  exact Submodule.finiteDimensional_of_le (Kx_le_eig_atEveryPrime D)

theorem mem_KY_iff_atEveryPrime (w : Fin R → PowerSeries D.K) :
    w ∈ D.OneCuspConstantCoeffKernel ↔ w ∈ D.Kx ∧ ∀ r, PowerSeries.constantCoeff (w r) = 0 := by
  refine ⟨fun hw => ?_, fun hw => Submodule.subset_span hw⟩
  induction hw using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun r => by simp⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, fun r => by simp [hx.2 r, hy.2 r]⟩
  | smul a x _ hx => exact ⟨Submodule.smul_mem _ _ hx.1, fun r => by simp [hx.2 r]⟩

def gramSeriesBilinearAtEveryPrime : (Fin R → PowerSeries D.K) →ₗ[D.K] (Fin R → PowerSeries D.K) →ₗ[D.K] PowerSeries D.K :=
  LinearMap.mk₂ D.K (b0 D.Bm)
    (fun a b c => by simp only [b0, add_dotProduct])
    (fun a b c => by simp only [b0, smul_dotProduct])
    (fun a b c => by
      have : (fun r => PowerSeries.rescale (-1 : D.K) ((b + c) r)) =
          (fun r => PowerSeries.rescale (-1 : D.K) (b r)) + fun r => PowerSeries.rescale (-1 : D.K) (c r) := by
        funext r; simp
      simp only [b0, this, Matrix.mulVec_add, dotProduct_add])
    (fun a b c => by
      have : (fun r => PowerSeries.rescale (-1 : D.K) ((a • c) r)) =
          a • fun r => PowerSeries.rescale (-1 : D.K) (c r) := by
        funext r; ext n; simp [PowerSeries.coeff_rescale]; ring
      simp only [b0, this, Matrix.mulVec_smul, dotProduct_smul])

def gramLinearCoeffFormAtEveryPrime : LinearMap.BilinForm D.K D.Kx :=
  ((gramSeriesBilinearAtEveryPrime D).compr₂ (PowerSeries.coeff 1)).compl₁₂ D.Kx.subtype D.Kx.subtype

theorem gramForm_apply_eq_coeff_one_atEveryPrime (w w' : D.Kx) : gramLinearCoeffFormAtEveryPrime D w w' = PowerSeries.coeff 1 (b0 D.Bm w w') := rfl

theorem res0_bP_eq_b0_atEveryPrime (v v' : Fin R → IteratedPowerSeries D.K) :
    restrictYZero (bP D.Bm v v') = b0 D.Bm (fun r => restrictYZero (v r)) (fun r => restrictYZero (v' r)) := by
  simp only [bP, b0, dotProduct, Matrix.mulVec, map_sum, map_mul, restrictYZero_planeInvolution, Matrix.map_apply]
variable {n n' : ℕ} {F' : Subfield D.K} {CE : ℝ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K}
  {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}

def frameBasisKxAtEveryPrime (hf : D.Frame n n' F' CE e g) : Module.Basis (Fin D.m) D.K D.Kx :=
  haveI := finiteDimensional_Kx_atEveryPrime D
  basisOfLinearIndependentOfCardEqFinrank' (b := fun i => (⟨fun r => restrictYZero (e i r), (hf.1 i).2⟩ : D.Kx))
    (LinearIndependent.of_comp D.Kx.subtype hf.2.1) (Fintype.card_fin _)

theorem frameBasis_apply_eq_res0_atEveryPrime (hf : D.Frame n n' F' CE e g) (i : Fin D.m) :
    (frameBasisKxAtEveryPrime D hf i : Fin R → PowerSeries D.K) = fun r => restrictYZero (e i r) := by
  have := finiteDimensional_Kx_atEveryPrime D
  exact congrArg Subtype.val (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i)

theorem b0_frameBasis_eq_constantCoeff_smul_X_atEveryPrime (hf : D.Frame n n' F' CE e g) (i k : Fin D.m) :
    b0 D.Bm (frameBasisKxAtEveryPrime D hf i) (frameBasisKxAtEveryPrime D hf k) =
      PowerSeries.constantCoeff (g i k : PowerSeries D.K) • (PowerSeries.X : PowerSeries D.K) := by
  rw [frameBasis_apply_eq_res0_atEveryPrime, frameBasis_apply_eq_res0_atEveryPrime, ← res0_bP_eq_b0_atEveryPrime, hf.2.2.2.1 i k, map_mul]
  simp only [restrictYZero, PowerSeries.map_X, PowerSeries.map_C]
  rw [PowerSeries.smul_eq_C_mul, mul_comm]

theorem b0_eq_gramForm_smul_X_atEveryPrime (hf : D.Frame n n' F' CE e g) (w w' : D.Kx) :
    b0 D.Bm w w' = gramLinearCoeffFormAtEveryPrime D w w' • (PowerSeries.X : PowerSeries D.K) := by
  have : (gramSeriesBilinearAtEveryPrime D).compl₁₂ D.Kx.subtype D.Kx.subtype =
      (gramLinearCoeffFormAtEveryPrime D).compr₂ (LinearMap.toSpanSingleton D.K _ (PowerSeries.X : PowerSeries D.K)) := by
    refine LinearMap.ext_basis (frameBasisKxAtEveryPrime D hf) (frameBasisKxAtEveryPrime D hf) fun i k => ?_
    show b0 D.Bm _ _ = gramLinearCoeffFormAtEveryPrime D _ _ • _
    rw [gramForm_apply_eq_coeff_one_atEveryPrime]
    simp only [Submodule.subtype_apply, b0_frameBasis_eq_constantCoeff_smul_X_atEveryPrime]
    simp
  exact LinearMap.congr_fun₂ this w w'

theorem gramForm_Kx_symm_atEveryPrime (w w' : D.Kx) : gramLinearCoeffFormAtEveryPrime D w w' = gramLinearCoeffFormAtEveryPrime D w' w := by
  rw [gramForm_apply_eq_coeff_one_atEveryPrime, gramForm_apply_eq_coeff_one_atEveryPrime, D.pairing_symm w w.2 w' w'.2]

theorem gramForm_Kx_nondegenerate_atEveryPrime (hf : D.Frame n n' F' CE e g) : (gramLinearCoeffFormAtEveryPrime D).Nondegenerate := by
  have h : ∀ w : D.Kx, (∀ w', gramLinearCoeffFormAtEveryPrime D w w' = 0) → w = 0 := fun w hw =>
    Subtype.ext (D.pairing_nondegenerate w w.2 fun w' hw' => by
      rw [b0_eq_gramForm_smul_X_atEveryPrime D hf w ⟨w', hw'⟩, hw, zero_smul])
  exact ⟨h, fun w hw => h w fun w' => by rw [gramForm_Kx_symm_atEveryPrime, hw]⟩

theorem dual_vector_eq_sum_res0_frame_atEveryPrime (hf : D.Frame n n' F' CE e g) (r0 : Fin R) (v : D.Kx)
    (hv : ∀ w : D.Kx, gramLinearCoeffFormAtEveryPrime D w v = PowerSeries.constantCoeff ((w : Fin R → PowerSeries D.K) r0)) (r : Fin R) :
    (v : Fin R → PowerSeries D.K) r = ∑ k, PowerSeries.C (((Matrix.of fun i r => co (e i r) 0 0)ᵀ *
      (Matrix.of fun i k => PowerSeries.constantCoeff (g i k : PowerSeries D.K))⁻¹) r0 k) * restrictYZero (e k r) := by
  set Y : Matrix (Fin D.m) (Fin R) D.K := Matrix.of fun i r => co (e i r) 0 0 with hY
  set g0 : Matrix (Fin D.m) (Fin D.m) D.K :=
    Matrix.of fun i k => PowerSeries.constantCoeff (g i k : PowerSeries D.K) with hg0
  have hu : IsUnit g0.det := by
    have := hf.2.2.1.map ((PowerSeries.constantCoeff (R := D.K)).comp (TT D.K (D.ρ n)).subtype)
    rw [RingHom.map_det] at this
    exact this
  have hB : ∀ i k, gramLinearCoeffFormAtEveryPrime D (frameBasisKxAtEveryPrime D hf i) (frameBasisKxAtEveryPrime D hf k) = g0 i k := fun i k => by
    rw [gramForm_apply_eq_coeff_one_atEveryPrime, b0_frameBasis_eq_constantCoeff_smul_X_atEveryPrime]; simp [hg0]
  have hv' : v = ∑ k, (Yᵀ * g0⁻¹) r0 k • frameBasisKxAtEveryPrime D hf k := by
    rw [← sub_eq_zero]
    refine (gramForm_Kx_nondegenerate_atEveryPrime D hf).2 _ fun w => ?_
    have : LinearMap.flip (gramLinearCoeffFormAtEveryPrime D) (v - ∑ k, (Yᵀ * g0⁻¹) r0 k • frameBasisKxAtEveryPrime D hf k) = 0 := by
      refine (frameBasisKxAtEveryPrime D hf).ext fun i => ?_
      rw [LinearMap.flip_apply, map_sub, map_sum, hv, frameBasis_apply_eq_res0_atEveryPrime]
      have hB' : ∀ k, gramLinearCoeffFormAtEveryPrime D (frameBasisKxAtEveryPrime D hf i) (frameBasisKxAtEveryPrime D hf k) = g0 k i := fun k => by rw [gramForm_Kx_symm_atEveryPrime, hB]
      simp only [map_smul, smul_eq_mul, hB', LinearMap.zero_apply]
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul_cancel_right _ _ hu, sub_eq_zero]
      exact constantCoeff_restrictYZero _
    exact LinearMap.congr_fun this w
  rw [hv']
  simp only [Submodule.coe_sum, Submodule.coe_smul, frameBasis_apply_eq_res0_atEveryPrime, Finset.sum_apply, Pi.smul_apply,
    PowerSeries.smul_eq_C_mul]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
