import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.Domination
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnitaryAverageStoneWeierstrass
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

def chi (ψ : AddChar ℂ Circle) (b : StrictUpperRealCoordinates N) : ℂ :=
  conj ((ψ (∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then ArtinGalois.EllipticWhittakerLocal.uB b i j else 0) : ℂ))

theorem chi_cont {ψ : AddChar ℂ Circle} (hψ : Continuous ψ) : Continuous (chi (N := N) ψ) := by
  have hs : Continuous (fun b : StrictUpperRealCoordinates N =>
      ∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then ArtinGalois.EllipticWhittakerLocal.uB b i j else 0) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact ArtinGaloisProofs.a5_l2i.continuous_unipotent₂.matrix_elem i j
    · exact continuous_const
  exact Complex.continuous_conj.comp (continuous_subtype_val.comp (hψ.comp hs))

theorem chi_norm (ψ : AddChar ℂ Circle) (b : StrictUpperRealCoordinates N) : ‖chi ψ b‖ = 1 := by
  simp [chi, Circle.norm_coe]

theorem W_eq (ψ : AddChar ℂ Circle) (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) :
    ArtinGalois.EllipticWhittakerLocal.WPhiInf ψ Φ = ∫ b : StrictUpperRealCoordinates N, Φ ((ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ * (ArtinGalois.EllipticWhittakerLocal.uB b).map conj) * chi ψ b := rfl

def Lam (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) (v : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (ψ : AddChar ℂ Circle) (k : UnitaryMatrixGroup N) : ℂ :=
  ∫ b, OrthogonalOrbitIntegral μ v k b * chi ψ b

theorem Lam_cont (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsFiniteMeasure μ]
    {v : Matrix (Fin N) (Fin N) ℂ → ℂ} (hv : ContinuousOn v {g | IsUnit g.det})
    {ψ : AddChar ℂ Circle} (hψ : Continuous ψ) {D : StrictUpperRealCoordinates N → ℝ} (hD : Integrable D)
    (hb : ∀ k b, ‖OrthogonalOrbitIntegral μ v k b‖ ≤ D b) : Continuous (Lam μ v ψ) := by
  refine continuous_of_dominated (bound := D) (fun k => ?_) (fun k => .of_forall fun b => ?_) hD
    (.of_forall fun b => ?_)
  · exact (((continuous_orthogonalOrbitIntegral μ hv).comp (Continuous.prodMk continuous_const continuous_id)).mul
      (chi_cont hψ)).aestronglyMeasurable
  · rw [norm_mul, chi_norm, mul_one]; exact hb k b
  · exact ((continuous_orthogonalOrbitIntegral μ hv).comp (continuous_id.prodMk continuous_const)).mul continuous_const

theorem Lam_one (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) {v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ}
    (hΦ : ArtinGalois.EllipticWhittakerLocal.PhiOf μ v Φ) (ψ : AddChar ℂ Circle) : Lam μ v ψ 1 = ArtinGalois.EllipticWhittakerLocal.WPhiInf ψ Φ := by
  rw [W_eq, Lam]
  refine integral_congr_ae (.of_forall fun b => ?_)
  show OrthogonalOrbitIntegral μ v 1 b * chi ψ b = Φ _ * chi ψ b
  rw [phi_one hΦ b]

theorem W_avg (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsFiniteMeasure μ]
    (ν : Measure (UnitaryMatrixGroup N)) [IsFiniteMeasure ν]
    {v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} (hv : ContinuousOn v {g | IsUnit g.det})
    (hΦ : ArtinGalois.EllipticWhittakerLocal.PhiOf μ v Φ) {ψ : AddChar ℂ Circle} (hψ : Continuous ψ) {D : StrictUpperRealCoordinates N → ℝ}
    (hD : Integrable D) (hb : ∀ k b, ‖OrthogonalOrbitIntegral μ v k b‖ ≤ D b) {α : UnitaryMatrixGroup N → ℂ} (hα : Continuous α) :
    ArtinGalois.EllipticWhittakerLocal.WPhiInf ψ (ArtinGalois.EllipticWhittakerLocal.PhiAvg ν α Φ) = ∫ k, α k * Lam μ v ψ k ∂ν := by
  rw [W_eq]
  have e1 : ∀ b : StrictUpperRealCoordinates N, ArtinGalois.EllipticWhittakerLocal.PhiAvg ν α Φ ((ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ * (ArtinGalois.EllipticWhittakerLocal.uB b).map conj) * chi ψ b
      = ∫ k, OrthogonalOrbitIntegral μ v k b * α k * chi ψ b ∂ν := fun b => by
    unfold ArtinGalois.EllipticWhittakerLocal.PhiAvg
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun k => ?_)
    show Φ _ * α k * chi ψ b = _
    rw [phi_eq hΦ k b]
  simp_rw [e1]
  let αc : C(UnitaryMatrixGroup N, ℂ) := ⟨α, hα⟩
  have hM : ∀ k, ‖α k‖ ≤ ‖αc‖ := fun k => αc.norm_coe_le_norm k
  have hint : Integrable (Function.uncurry fun (b : StrictUpperRealCoordinates N) (k : UnitaryMatrixGroup N) => OrthogonalOrbitIntegral μ v k b * α k * chi ψ b)
      (volume.prod ν) := by
    refine ((hD.mul_const ‖αc‖).comp_fst ν).mono' ?_ (.of_forall fun p => ?_)
    · exact ((((continuous_orthogonalOrbitIntegral μ hv).comp (continuous_snd.prodMk continuous_fst)).mul
        (hα.comp continuous_snd)).mul ((chi_cont hψ).comp continuous_fst)).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, chi_norm, mul_one]
      exact mul_le_mul (hb _ _) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (hb p.2 p.1))
  rw [integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun k => ?_)
  show _ = α k * ∫ b, OrthogonalOrbitIntegral μ v k b * chi ψ b
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  ring

end ArtinGaloisProofs.UnitaryAverageStoneWeierstrass
