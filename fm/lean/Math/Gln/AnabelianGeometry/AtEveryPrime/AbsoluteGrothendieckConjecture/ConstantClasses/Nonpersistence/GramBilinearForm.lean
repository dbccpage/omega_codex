import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.GramBilinearForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.Defs

namespace AbsoluteGrothendieck.ConstantClassPlane.Top
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PlaneClassDataAtEveryPrime p h R)

theorem le_eig_atEveryPrime : D.Kx ≤ Eig D.β (D.T.map restrictYZero) D.x := Submodule.span_mono fun _ h => h.1

theorem finiteDimensional_eigenspace₂_atEveryPrime : FiniteDimensional D.K D.Kx := by
  obtain ⟨xs, ws, he⟩ := D.eb
  have := (he.2.2.2.2 D.x).2.2.1
  exact Submodule.finiteDimensional_of_le (le_eig_atEveryPrime D)

theorem mem_kerY_iff_atEveryPrime (w : Fin R → PowerSeries D.K) :
    w ∈ D.KernelZeroConstantTerm ↔ w ∈ D.Kx ∧ ∀ r, PowerSeries.constantCoeff (w r) = 0 := by
  refine ⟨fun hw => ?_, fun hw => Submodule.subset_span hw⟩
  induction hw using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun r => by simp⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, fun r => by simp [hx.2 r, hy.2 r]⟩
  | smul a x _ hx => exact ⟨Submodule.smul_mem _ _ hx.1, fun r => by simp [hx.2 r]⟩

theorem eq_zero_of_coeff_zero_one_eq_zero_atEveryPrime {w : Fin R → PowerSeries D.K} (hw : w ∈ D.Kx)
    (h0 : ∀ i, PowerSeries.coeff 0 (w i) = 0 ∧ PowerSeries.coeff 1 (w i) = 0) : w = 0 := by
  obtain ⟨xs, ws, he⟩ := D.eb
  obtain ⟨C, -, hC⟩ := he.1.2.1
  exact eig_zero _ C hC D.x w (((he.2.2.2.2 D.x).2.1 w).mp (le_eig_atEveryPrime D hw)).2 h0

def seriesBilinearMapAtEveryPrime : (Fin R → PowerSeries D.K) →ₗ[D.K] (Fin R → PowerSeries D.K) →ₗ[D.K] PowerSeries D.K :=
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

def eigenspaceBilinFormAtEveryPrime : LinearMap.BilinForm D.K D.Kx :=
  ((seriesBilinearMapAtEveryPrime D).compr₂ (PowerSeries.coeff 1)).compl₁₂ D.Kx.subtype D.Kx.subtype

theorem eigenspaceBilinForm_apply_atEveryPrime (w w' : D.Kx) : eigenspaceBilinFormAtEveryPrime D w w' = PowerSeries.coeff 1 (b0 D.Bm w w') := rfl

theorem restrictYZero_b_atEveryPrime (v v' : Fin R → IteratedPowerSeries D.K) :
    restrictYZero (bP D.Bm v v') = b0 D.Bm (fun r => restrictYZero (v r)) (fun r => restrictYZero (v' r)) := by
  simp only [bP, b0, dotProduct, Matrix.mulVec, map_sum, map_mul, restrictYZero_planeInvolution, Matrix.map_apply]
variable {n n' : ℕ} {F' : Subfield D.K} {CE : ℝ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K}
  {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}

def eigenspaceFrameBasisAtEveryPrime (hf : D.Frame n n' F' CE e g) : Module.Basis (Fin D.m) D.K D.Kx :=
  haveI := finiteDimensional_eigenspace₂_atEveryPrime D
  basisOfLinearIndependentOfCardEqFinrank' (b := fun i => (⟨fun r => restrictYZero (e i r), (hf.1 i).2⟩ : D.Kx))
    (LinearIndependent.of_comp D.Kx.subtype hf.2.1) (Fintype.card_fin _)

theorem eigenspaceFrameBasis_apply_atEveryPrime (hf : D.Frame n n' F' CE e g) (i : Fin D.m) :
    (eigenspaceFrameBasisAtEveryPrime D hf i : Fin R → PowerSeries D.K) = fun r => restrictYZero (e i r) := by
  have := finiteDimensional_eigenspace₂_atEveryPrime D
  exact congrArg Subtype.val (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i)

theorem gram_eigenspaceFrameBasis_atEveryPrime (hf : D.Frame n n' F' CE e g) (i k : Fin D.m) :
    b0 D.Bm (eigenspaceFrameBasisAtEveryPrime D hf i) (eigenspaceFrameBasisAtEveryPrime D hf k) =
      PowerSeries.constantCoeff (g i k : PowerSeries D.K) • (PowerSeries.X : PowerSeries D.K) := by
  rw [eigenspaceFrameBasis_apply_atEveryPrime, eigenspaceFrameBasis_apply_atEveryPrime, ← restrictYZero_b_atEveryPrime, hf.2.2.2.1 i k, map_mul]
  simp only [restrictYZero, PowerSeries.map_X, PowerSeries.map_C]
  rw [PowerSeries.smul_eq_C_mul, mul_comm]

theorem form_eq_eigenspaceBilinForm_smul_X_atEveryPrime (hf : D.Frame n n' F' CE e g) (w w' : D.Kx) :
    b0 D.Bm w w' = eigenspaceBilinFormAtEveryPrime D w w' • (PowerSeries.X : PowerSeries D.K) := by
  have : (seriesBilinearMapAtEveryPrime D).compl₁₂ D.Kx.subtype D.Kx.subtype =
      (eigenspaceBilinFormAtEveryPrime D).compr₂ (LinearMap.toSpanSingleton D.K _ (PowerSeries.X : PowerSeries D.K)) := by
    refine LinearMap.ext_basis (eigenspaceFrameBasisAtEveryPrime D hf) (eigenspaceFrameBasisAtEveryPrime D hf) fun i k => ?_
    show b0 D.Bm _ _ = eigenspaceBilinFormAtEveryPrime D _ _ • _
    rw [eigenspaceBilinForm_apply_atEveryPrime]
    simp only [Submodule.subtype_apply, gram_eigenspaceFrameBasis_atEveryPrime]
    simp
  exact LinearMap.congr_fun₂ this w w'

theorem eigenspaceBilinForm_symm_atEveryPrime (w w' : D.Kx) : eigenspaceBilinFormAtEveryPrime D w w' = eigenspaceBilinFormAtEveryPrime D w' w := by
  rw [eigenspaceBilinForm_apply_atEveryPrime, eigenspaceBilinForm_apply_atEveryPrime, D.pairing_symm w w.2 w' w'.2]

theorem eigenspaceBilinForm_nondegenerate_atEveryPrime (hf : D.Frame n n' F' CE e g) : (eigenspaceBilinFormAtEveryPrime D).Nondegenerate := by
  have h : ∀ w : D.Kx, (∀ w', eigenspaceBilinFormAtEveryPrime D w w' = 0) → w = 0 := fun w hw =>
    Subtype.ext (D.pairing_nondegenerate w w.2 fun w' hw' => by
      rw [form_eq_eigenspaceBilinForm_smul_X_atEveryPrime D hf w ⟨w', hw'⟩, hw, zero_smul])
  exact ⟨h, fun w hw => h w fun w' => by rw [eigenspaceBilinForm_symm_atEveryPrime, hw]⟩

theorem dual_vector_eq_sum_frame_atEveryPrime (hf : D.Frame n n' F' CE e g) (r0 : Fin R) (v : D.Kx)
    (hv : ∀ w : D.Kx, eigenspaceBilinFormAtEveryPrime D w v = PowerSeries.constantCoeff ((w : Fin R → PowerSeries D.K) r0)) (r : Fin R) :
    (v : Fin R → PowerSeries D.K) r = ∑ k, PowerSeries.C (((Matrix.of fun i r => co (e i r) 0 0)ᵀ *
      (Matrix.of fun i k => PowerSeries.constantCoeff (g i k : PowerSeries D.K))⁻¹) r0 k) * restrictYZero (e k r) := by
  set Y : Matrix (Fin D.m) (Fin R) D.K := Matrix.of fun i r => co (e i r) 0 0 with hY
  set g0 : Matrix (Fin D.m) (Fin D.m) D.K :=
    Matrix.of fun i k => PowerSeries.constantCoeff (g i k : PowerSeries D.K) with hg0
  have hu : IsUnit g0.det := by
    have := hf.2.2.1.map ((PowerSeries.constantCoeff (R := D.K)).comp (TT D.K (D.ρ n)).subtype)
    rw [RingHom.map_det] at this
    exact this
  have hB : ∀ i k, eigenspaceBilinFormAtEveryPrime D (eigenspaceFrameBasisAtEveryPrime D hf i) (eigenspaceFrameBasisAtEveryPrime D hf k) = g0 i k := fun i k => by
    rw [eigenspaceBilinForm_apply_atEveryPrime, gram_eigenspaceFrameBasis_atEveryPrime]; simp [hg0]
  have hv' : v = ∑ k, (Yᵀ * g0⁻¹) r0 k • eigenspaceFrameBasisAtEveryPrime D hf k := by
    rw [← sub_eq_zero]
    refine (eigenspaceBilinForm_nondegenerate_atEveryPrime D hf).2 _ fun w => ?_
    have : LinearMap.flip (eigenspaceBilinFormAtEveryPrime D) (v - ∑ k, (Yᵀ * g0⁻¹) r0 k • eigenspaceFrameBasisAtEveryPrime D hf k) = 0 := by
      refine (eigenspaceFrameBasisAtEveryPrime D hf).ext fun i => ?_
      rw [LinearMap.flip_apply, map_sub, map_sum, hv, eigenspaceFrameBasis_apply_atEveryPrime]
      have hB' : ∀ k, eigenspaceBilinFormAtEveryPrime D (eigenspaceFrameBasisAtEveryPrime D hf i) (eigenspaceFrameBasisAtEveryPrime D hf k) = g0 k i := fun k => by rw [eigenspaceBilinForm_symm_atEveryPrime, hB]
      simp only [map_smul, smul_eq_mul, hB', LinearMap.zero_apply]
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul_cancel_right _ _ hu, sub_eq_zero]
      exact constantCoeff_restrictYZero _
    exact LinearMap.congr_fun this w
  rw [hv']
  simp only [Submodule.coe_sum, Submodule.coe_smul, eigenspaceFrameBasis_apply_atEveryPrime, Finset.sum_apply, Pi.smul_apply,
    PowerSeries.smul_eq_C_mul]

end

end AbsoluteGrothendieck.ConstantClassPlane.Top
