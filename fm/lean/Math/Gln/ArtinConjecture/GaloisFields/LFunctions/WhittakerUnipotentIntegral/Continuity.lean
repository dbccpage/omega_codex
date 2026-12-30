import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerUnipotentIntegral.BoundedSupport
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6int2
variable {x : LF}

theorem cm_cont (n : ℕ) : Continuous fun c : Fin n → x.K => (cm c : Matrix (Fin n) (Fin n) x.K) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [cm, Matrix.of_apply]
  split_ifs
  · exact continuous_apply i
  · exact continuous_const
  · exact continuous_const

variable {k : ℕ} {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 1)}

theorem small_of {c₀ : Fin (k + 1) → x.K} (H : (Fin (k + 1) → x.K) → Matrix (Fin (k + 1)) (Fin (k + 1)) x.K)
    (hH : ContinuousAt H c₀) (h1 : H c₀ = 1) :
    ∀ᶠ c in 𝓝 c₀, ∀ a b, ‖(H c - 1) a b‖ ≤ (x.q : ℝ) ^ (-(m : ℤ)) := by
  let φ : (Fin (k + 1) → x.K) → (Fin (k + 1) → Fin (k + 1) → x.K) := fun c a b => (H c - 1) a b
  have hφ : ContinuousAt φ c₀ := by
    have := hH.sub (continuousAt_const (y := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K)))
    exact this
  have h0 : φ c₀ = 0 := by
    funext a b; simp [φ, h1]
  have := hφ.norm.eventually (eventually_lt_nhds (show ‖φ c₀‖ < (x.q : ℝ) ^ (-(m : ℤ)) by
    rw [h0, norm_zero]; exact eps_pos x m))
  filter_upwards [this] with c hc a b
  exact ((norm_le_pi_norm (φ c a) b).trans (norm_le_pi_norm (φ c) a)).trans hc.le

theorem F_cont (hE : IsElementaryFunction D f m Φ) (M : x.G (k + 1)) :
    ContinuousOn (fun c : Fin (k + 1) → x.K => Φ (cm c * M.val)) {c | c 0 ≠ 0} := by
  intro c₀ hc₀
  apply ContinuousAt.continuousWithinAt
  have hdc : ∀ c : Fin (k + 1) → x.K, c 0 ≠ 0 → (cm c * M.val).det ≠ 0 := fun c hc => by
    rw [det_mul]
    exact mul_ne_zero (norm_ne_zero_iff.1 (by rw [cm_det]; exact norm_ne_zero_iff.2 hc)) (det_ne M)
  let g₀ : x.G (k + 1) := GeneralLinearGroup.mkOfDetNeZero (cm c₀ * M.val) (hdc c₀ hc₀)
  have hP : Continuous fun c : Fin (k + 1) → x.K => cm c * M.val := (cm_cont _).matrix_mul continuous_const
  have hopen : IsOpen {c : Fin (k + 1) → x.K | c 0 ≠ 0} := isOpen_ne_fun (continuous_apply 0) continuous_const
  have E1 := small_of (m := m) (fun c => (g₀⁻¹).val * (cm c * M.val))
    (continuous_const.matrix_mul hP).continuousAt (by
      show (g₀⁻¹).val * g₀.val = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  have hinv : ContinuousAt (fun c : Fin (k + 1) → x.K => (cm c * M.val)⁻¹ * g₀.val) c₀ := by
    have h3 : ContinuousAt (fun X : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K => X⁻¹) (cm c₀ * M.val) :=
      continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hdc c₀ hc₀))
    have h4 : ContinuousAt (fun c : Fin (k + 1) → x.K => (cm c * M.val)⁻¹) c₀ := ContinuousAt.comp_of_eq h3 hP.continuousAt rfl
    have h5 : Continuous fun X : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K => X * g₀.val :=
      continuous_id.matrix_mul continuous_const
    exact h5.continuousAt.comp h4
  have E2 := small_of (m := m) (fun c => (cm c * M.val)⁻¹ * g₀.val) hinv (by
    show (g₀.val)⁻¹ * g₀.val = 1
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 g₀.isUnit))
  refine (continuousAt_const (y := Φ g₀.val)).congr ?_
  filter_upwards [E1, E2, hopen.mem_nhds hc₀] with c h1 h2 hc
  let g : x.G (k + 1) := GeneralLinearGroup.mkOfDetNeZero (cm c * M.val) (hdc c hc)
  have hgv : g.val = cm c * M.val := rfl
  have := phi_eq hE g₀ (g₀⁻¹ * g) (by
      intro a b; rw [Units.val_mul, hgv]; exact h1 a b) (by
      intro a b
      rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.coe_units_inv, hgv]
      exact h2 a b)
  rw [mul_inv_cancel_left, hgv] at this
  exact this.symm

end ArtinGaloisProofs.z6int2
