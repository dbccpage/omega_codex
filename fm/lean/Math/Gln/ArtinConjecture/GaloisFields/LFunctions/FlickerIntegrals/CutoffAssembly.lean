import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.AveragedVector
import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.Assembly
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SmoothCutoff
open ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

open Classical in
def cut {N : ℕ} (v : Matrix (Fin N) (Fin N) ℂ → ℂ) : Matrix (Fin N) (Fin N) ℂ → ℂ :=
  fun g => if IsUnit g.det then v g else 0

theorem cut_eq {N : ℕ} (v : Matrix (Fin N) (Fin N) ℂ → ℂ) {g : Matrix (Fin N) (Fin N) ℂ} (hg : IsUnit g.det) :
    cut v g = v g := by
  unfold cut; rw [if_pos hg]

theorem cut_zero {N : ℕ} (v : Matrix (Fin N) (Fin N) ℂ → ℂ) (g : Matrix (Fin N) (Fin N) ℂ) (hg : ¬ IsUnit g.det) :
    cut v g = 0 := by
  unfold cut; rw [if_neg hg]

theorem PSer_cut {N : ℕ} {l : Fin N → ℤ} {v : Matrix (Fin N) (Fin N) ℂ → ℂ} (h : IsInPrincipalSeries l v) : IsInPrincipalSeries l (cut v) := by
  intro b g hbt hb hg
  rw [cut_eq v hg, cut_eq v (by rw [Matrix.det_mul]; exact hb.mul hg)]
  exact h b g hbt hb hg

theorem cut_smooth {N : ℕ} {v : Matrix (Fin N) (Fin N) ℂ → ℂ}
    (h : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det}) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cut v) {g | IsUnit g.det} :=
  h.congr fun _ hg => cut_eq v hg

theorem cut_phiOf {N : ℕ} {μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)}
    {v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} (h : PhiOf μ v Φ) : PhiOf μ (cut v) Φ := by
  intro g hg
  rw [h g hg]
  congr 1 with o
  refine (cut_eq v ?_).symm
  rw [Matrix.det_mul]
  refine IsUnit.mul ?_ hg
  have h1 : IsUnit (o : Matrix (Fin N) (Fin N) ℝ).det :=
    Matrix.isUnit_det_of_right_inverse ((Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 o.2)
  have h2 := (algebraMap ℝ ℂ).map_det (o : Matrix (Fin N) (Fin N) ℝ)
  rw [RingHom.mapMatrix_apply] at h2
  rw [← h2]
  exact h1.map _

end ArtinGaloisProofs.SmoothCutoff

open ArtinGalois.EllipticWhittakerLocal in
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
theorem ArtinGalois.EllipticWhittakerLocal.testFunctionOfAverageSupportedOnGL_holds : ArtinGalois.EllipticWhittakerLocal.TestFunctionOfAverageSupportedOnGL := by
  unfold ArtinGalois.EllipticWhittakerLocal.TestFunctionOfAverageSupportedOnGL
  intro hH hG hPh hD hWst
  unfold ArtinGalois.EllipticWhittakerLocal.ArchimedeanTestFunctionOfWeak
  intro hL
  unfold ArtinGalois.EllipticWhittakerLocal.ArchimedeanTestFunctionExists
  intro N hN
  obtain ⟨κ₁, hκ₁⟩ := hL N hN
  obtain ⟨κ₂, hκ₂⟩ := hWst N hN
  obtain ⟨ν, hν1, hνL, hνR⟩ := hH N hN
  refine ⟨max κ₁ κ₂, ?_⟩
  intro l κ hκ hκ1 hgap μ hμ hμR ψ hψc hψ1 hψR
  obtain ⟨Φ, v₀, hP₀, -, hsm₀, hPhi₀, hW, hdec⟩ :=
    hκ₁ l κ (le_trans (le_max_left _ _) hκ) hκ1 hgap μ hμ hμR ψ hψc hψ1 hψR
  have hP := ArtinGaloisProofs.SmoothCutoff.PSer_cut hP₀
  have hsm := ArtinGaloisProofs.SmoothCutoff.cut_smooth hsm₀
  have hPhi := ArtinGaloisProofs.SmoothCutoff.cut_phiOf hPhi₀
  have hz := ArtinGaloisProofs.SmoothCutoff.cut_zero v₀
  generalize ArtinGaloisProofs.SmoothCutoff.cut v₀ = v at hP hsm hPhi hz
  obtain ⟨α, hαP, hαc, hWne⟩ := hκ₂ l κ (le_trans (le_max_right _ _) hκ) hκ1 hgap μ hμ hμR ψ hψc hψ1 hψR
    ν hν1 hνL hνR v Φ hP hsm hPhi hdec hW
  obtain ⟨hP', hU', hsm'⟩ := hG N l ν α v hN hν1 hνL hνR hαP hP hsm hz
  have hPhi' := hPh N μ ν α v Φ hN hμ hν1 hαc hsm.continuousOn hPhi
  have hdec' := hD N κ μ ν α v Φ hN hμ hν1 hαc hsm hPhi hdec
  have hc0 : (WPhiInf ψ (PhiAvg ν α Φ))⁻¹ ≠ 0 := inv_ne_zero hWne
  refine ⟨fun s => (WPhiInf ψ (PhiAvg ν α Φ))⁻¹ * PhiAvg ν α Φ s,
    fun g => (WPhiInf ψ (PhiAvg ν α Φ))⁻¹ * unitaryGroupAverage ν α v g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b' g hbt hb' hg
    beta_reduce
    rw [hP' b' g hbt hb' hg]; ring
  · exact ArtinGaloisProofs.ScalarMultipleStability.unitaryFinite_smul _ _ hU'
  · exact contDiffOn_const.mul hsm'
  · intro g hg
    beta_reduce
    rw [hPhi' g hg, ← integral_const_mul]
  · rw [ArtinGaloisProofs.ScalarMultipleStability.whittakerIntegral_smul, inv_mul_cancel₀ hWne]
  · exact ArtinGaloisProofs.ScalarMultipleStability.decay_smul κ _ hc0 _ hdec'
