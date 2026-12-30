import Gln.ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.Basic
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6seg
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy

variable {N : ℕ}

lemma cs_entry {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) (v : Fin N → ℂ) (j : Fin N) :
    ‖v j‖ * ‖v j‖ ≤ (A⁻¹ j j).re * (star v ⬝ᵥ A *ᵥ v).re := by
  have hu : IsUnit A.det := (hA.det_pos).ne'.isUnit
  have hH : (A⁻¹)ᴴ = A⁻¹ := hA.isHermitian.inv.eq
  have hs : star (Pi.single j 1 : Fin N → ℂ) = Pi.single j 1 := by
    ext k; by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]
  set w : Fin N → ℂ := A⁻¹ *ᵥ Pi.single j 1 with hw
  have hAw : A *ᵥ w = Pi.single j 1 := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have e1 : (A *ᵥ v) ⬝ᵥ star w = v j := by
    rw [hw, star_mulVec, hH, hs, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ hu,
      one_mulVec]
    simp
  have ew : w j = A⁻¹ j j := by simp [hw, mulVec, dotProduct, Pi.single_apply]
  letI := A.toSeminormedAddCommGroup hA.posSemidef
  letI := A.toInnerProductSpace hA.posSemidef
  have h := inner_mul_inner_self_le (𝕜 := ℂ) w v
  have hi1 : (inner ℂ w v : ℂ) = (A *ᵥ v) ⬝ᵥ star w := rfl
  have hi2 : (inner ℂ v w : ℂ) = (A *ᵥ w) ⬝ᵥ star v := rfl
  have hi3 : (inner ℂ w w : ℂ) = (A *ᵥ w) ⬝ᵥ star w := rfl
  have hi4 : (inner ℂ v v : ℂ) = (A *ᵥ v) ⬝ᵥ star v := rfl
  rw [hi1, hi2, hi3, hi4, hAw, e1] at h
  have e2 : Pi.single j (1:ℂ) ⬝ᵥ star v = star (v j) := by simp
  have e3 : Pi.single j (1:ℂ) ⬝ᵥ star w = star (w j) := by simp
  have e4 : (A *ᵥ v) ⬝ᵥ star v = star v ⬝ᵥ A *ᵥ v := dotProduct_comm _ _
  rw [e2, e3, e4, ew, norm_star] at h
  simpa using h

lemma inv_entry {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.PosDef) {c : ℝ}
    (hq : ∀ v : Fin N → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ P *ᵥ v).re) (i j : Fin N) : c * ‖P⁻¹ i j‖ ≤ 1 := by
  have hu : IsUnit P.det := (hP.det_pos).ne'.isUnit
  set w : Fin N → ℂ := P⁻¹ *ᵥ Pi.single j 1 with hw
  have hPw : P *ᵥ w = Pi.single j 1 := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h1 := hq w
  rw [hPw] at h1
  have e : star w ⬝ᵥ Pi.single j (1:ℂ) = star (w j) := by simp
  rw [e] at h1
  have h2 : (star (w j)).re ≤ ‖w‖ := by
    rw [Complex.star_def, Complex.conj_re]
    exact (Complex.re_le_norm _).trans (norm_le_pi_norm w j)
  have hwi : ‖w i‖ ≤ ‖w‖ := norm_le_pi_norm w i
  have ewi : w i = P⁻¹ i j := by simp [hw]
  rw [← ewi]
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0] at hwi; have : ‖w i‖ = 0 := le_antisymm hwi (norm_nonneg _); rw [this]; norm_num
  · by_cases hc : c ≤ 0
    · nlinarith [norm_nonneg (w i)]
    · have hc : 0 < c := not_le.mp hc
      have : c * ‖w‖ ≤ 1 := by nlinarith
      nlinarith

variable {K : Type} [Field K] [NumberField K] (X : Setup K N)

lemma entry_le_sz (x : X.H) (σ : X.Φ) (i j : Fin N) : ‖(hm (x σ))⁻¹ i j‖ ≤ X.sz x := by
  have h1 : ‖(hm (x σ))⁻¹ i j‖ ≤ ∑ j, ‖(hm (x σ))⁻¹ i j‖ :=
    Finset.single_le_sum (f := fun j => ‖(hm (x σ))⁻¹ i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j, ‖(hm (x σ))⁻¹ i j‖ ≤ ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖(hm (x σ))⁻¹ i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  have h3 : ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ ≤ ∑ σ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ :=
    Finset.single_le_sum (f := fun σ => ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ σ)
  unfold Setup.sz; linarith [norm_nonneg x]

lemma sz_ge (x : X.H) : 1 + ‖x‖ ≤ X.sz x := by
  unfold Setup.sz
  have : 0 ≤ ∑ σ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

lemma qform_re_nonneg {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) (v : Fin N → ℂ) :
    0 ≤ (star v ⬝ᵥ A *ᵥ v).re := hA.posSemidef.re_dotProduct_nonneg v

lemma norm_sq_le_sz_mul_form {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) (v : Fin N → ℂ) :
    ‖v‖ ^ 2 ≤ X.sz x * (star v ⬝ᵥ hm (x σ) *ᵥ v).re := by
  have hq := qform_re_nonneg (hx σ) v
  have hS : 0 ≤ X.sz x * (star v ⬝ᵥ hm (x σ) *ᵥ v).re := mul_nonneg (by linarith [sz_ge X x, norm_nonneg x]) hq
  have hj : ∀ j, ‖v j‖ ≤ Real.sqrt (X.sz x * (star v ⬝ᵥ hm (x σ) *ᵥ v).re) := fun j => by
    rw [Real.le_sqrt (norm_nonneg _) hS]
    have h := cs_entry (hx σ) v j
    have h' : ((hm (x σ))⁻¹ j j).re ≤ X.sz x := (Complex.re_le_norm _).trans (entry_le_sz X x σ j j)
    nlinarith
  have := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 hj
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (X.sz x * (star v ⬝ᵥ hm (x σ) *ᵥ v).re)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := Real.sq_sqrt hS

end ArtinGaloisProofs.z6seg
