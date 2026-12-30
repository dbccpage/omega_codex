import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.KernelExponent
set_option autoImplicit false
open Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder MatrixOrder
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

theorem sq_sum_le {n : ℕ} (v : Fin n → ℂ) : ∑ a, ‖v a‖ ^ 2 ≤ (n + 1) * ‖v‖ ^ 2 := by
  have h : ∀ a, ‖v a‖ ^ 2 ≤ ‖v‖ ^ 2 := fun a => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v a) 2
  calc ∑ a, ‖v a‖ ^ 2 ≤ ∑ _a : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun a _ => h a
    _ = n * ‖v‖ ^ 2 := by simp
    _ ≤ (n + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]

theorem tr_ge {n : ℕ} {A Bm : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hB : ∀ v : Fin n → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ Bm *ᵥ v).re) :
    c / (n + 1) * (A.trace).re ≤ ((A * Bm).trace).re := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [star_eq_conjTranspose] at hR
  set w : Fin n → Fin n → ℂ := fun i b => star (R i b) with hw
  have k1 : (A * Bm).trace = ∑ i, star (w i) ⬝ᵥ (Bm *ᵥ w i) := by
    rw [hR, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, mulVec, hw, star_star,
      Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.star_apply, star_star]; ring
  have k2 : (A.trace).re = ∑ i, ∑ a, ‖w i a‖ ^ 2 := by
    rw [hR]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hw, norm_star,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [k1, k2, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := hB (w i)
  have h2 := sq_sum_le (w i)
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  nlinarith

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem continuousOn_un_hm_inv (σ : X.Φ) : ContinuousOn (fun y : X.H => un ((hm (y σ))⁻¹)) X.cone := by
  refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
  have h := ((contDiffOn_hm_inv_apply X σ a b).continuousOn)
  simp only [un]
  exact (Complex.continuous_re.comp_continuousOn h).add (Complex.continuous_im.comp_continuousOn h)

theorem inv_lower {B : Set X.H} (hB : IsCompact B) (hBc : B ⊆ X.cone) : ∃ c : ℝ, 0 < c ∧
    ∀ y ∈ B, ∀ σ, ∀ v : Fin N → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (hm (y σ))⁻¹ *ᵥ v).re := by
  set C' : Set (Fin N → Fin N → ℝ) := ⋃ σ : X.Φ, (fun y : X.H => un ((hm (y σ))⁻¹)) '' B
  have hC : IsCompact C' := isCompact_iUnion fun σ => hB.image_of_continuousOn ((continuousOn_un_hm_inv X σ).mono hBc)
  have hherm : ∀ (y : X.H) σ, ((hm (y σ))⁻¹).IsHermitian := fun y σ => (ArtinGaloisProofs.StabilizerFiniteness.hm_isHermitian (y σ)).inv
  have hp : ∀ z ∈ C', (hm z).PosDef := by
    intro z hz
    obtain ⟨σ, y, hy, rfl⟩ := mem_iUnion.1 hz
    rw [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_realCoords_eq (hherm y σ)]
    exact (hBc hy σ).inv
  obtain ⟨c, hc, hl⟩ := ArtinGaloisProofs.StabilizerFiniteness.lower hC hp
  refine ⟨c, hc, fun y hy σ v => ?_⟩
  have hz : un ((hm (y σ))⁻¹) ∈ C' := mem_iUnion.2 ⟨σ, y, hy, rfl⟩
  have := hl _ hz v
  rwa [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_realCoords_eq (hherm y σ)] at this

theorem tr_lower {B : Set X.H} (hB : IsCompact B) (hBc : B ⊆ X.cone) : ∃ c : ℝ, 0 < c ∧
    ∀ y ∈ B, ∀ x' ∈ X.cone, c * ∑ σ, ∑ i, x' σ i i ≤ (∑ σ, ∑ i, ∑ l, hm (x' σ) i l * (hm (y σ))⁻¹ l i).re := by
  obtain ⟨c, hc, hl⟩ := inv_lower X hB hBc
  refine ⟨c / (N + 1), by positivity, fun y hy x' hx' => ?_⟩
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  have h := tr_ge (hx' σ).posSemidef hc.le (hl y hy σ)
  have e1 : (hm (x' σ)).trace.re = ∑ i, x' σ i i := by
    simp [Matrix.trace, ArtinGaloisProofs.GindikinIntegralSplit.hm_apply_diag]
  have e2 : ((hm (x' σ) * (hm (y σ))⁻¹).trace) = ∑ i, ∑ l, hm (x' σ) i l * (hm (y σ))⁻¹ l i := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [e1, e2] at h
  exact h

end ArtinGaloisProofs.z6ker
