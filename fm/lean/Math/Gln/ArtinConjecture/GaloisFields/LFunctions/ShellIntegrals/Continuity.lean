import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.ShellFunction
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerUnipotentIntegral.Integrability
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralContinuity
variable {x : LF}

instance borelSpaceIntegralPoints (n : ℕ) : BorelSpace (RamanujanSelberg.KO x.v n) := ⟨rfl⟩

theorem small' {X : Type} [TopologicalSpace X] {n : ℕ} (m : ℕ) {x₀ : X} (H : X → Matrix (Fin n) (Fin n) x.K)
    (hH : ContinuousAt H x₀) (h1 : H x₀ = 1) :
    ∀ᶠ y in 𝓝 x₀, ∀ a b, ‖(H y - 1) a b‖ ≤ (x.q : ℝ) ^ (-(m : ℤ)) := by
  let φ : X → (Fin n → Fin n → x.K) := fun y a b => (H y - 1) a b
  have hφ : ContinuousAt φ x₀ := by
    have := hH.sub (continuousAt_const (y := (1 : Matrix (Fin n) (Fin n) x.K)))
    exact this
  have h0 : φ x₀ = 0 := by
    funext a b; simp [φ, h1]
  have := hφ.norm.eventually (eventually_lt_nhds (show ‖φ x₀‖ < (x.q : ℝ) ^ (-(m : ℤ)) by
    rw [h0, norm_zero]; exact ArtinGaloisProofs.z6int2.eps_pos x m))
  filter_upwards [this] with c hc a b
  exact ((norm_le_pi_norm (φ c a) b).trans (norm_le_pi_norm (φ c) a)).trans hc.le

theorem W_cont {n m : ℕ} (W : x.G n → ℂ) (hK : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) :
    Continuous W := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  have E := small' (x := x) (x₀ := g₀) m (fun g : x.G n => (g₀⁻¹ * g).val)
    (Units.continuous_val.comp (continuous_const.mul continuous_id)).continuousAt (by
      show (g₀⁻¹ * g₀).val = 1
      rw [inv_mul_cancel, Units.val_one])
  refine (continuousAt_const (y := W g₀)).congr ?_
  filter_upwards [E] with g hg
  have := hK g₀ (g₀⁻¹ * g) hg
  rw [mul_inv_cancel_left] at this
  exact this.symm

theorem phi_contOn {n m : ℕ} {D : Ms x} {f : x.K → ℂ} {Φ : Fn x n} (hE : IsElementaryFunction D f m Φ) :
    ContinuousOn Φ {X : Matrix (Fin n) (Fin n) x.K | X.det ≠ 0} := by
  intro X₀ hX₀
  apply ContinuousAt.continuousWithinAt
  have hopen : IsOpen {X : Matrix (Fin n) (Fin n) x.K | X.det ≠ 0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const
  let g₀ : x.G n := GeneralLinearGroup.mkOfDetNeZero X₀ hX₀
  have E1 := small' (x := x) m (fun X : Matrix (Fin n) (Fin n) x.K => (g₀⁻¹).val * X)
    (continuous_const.matrix_mul continuous_id).continuousAt (by
      show (g₀⁻¹).val * g₀.val = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  have hinv : ContinuousAt (fun X : Matrix (Fin n) (Fin n) x.K => X⁻¹ * g₀.val) X₀ := by
    have h3 : ContinuousAt (fun X : Matrix (Fin n) (Fin n) x.K => X⁻¹) X₀ :=
      continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hX₀)
    exact (continuous_id.matrix_mul continuous_const).continuousAt.comp h3
  have E2 := small' (x := x) m (fun X : Matrix (Fin n) (Fin n) x.K => X⁻¹ * g₀.val) hinv (by
    show (g₀.val)⁻¹ * g₀.val = 1
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 g₀.isUnit))
  refine (continuousAt_const (y := Φ g₀.val)).congr ?_
  filter_upwards [E1, E2, hopen.mem_nhds hX₀] with X h1 h2 hX
  let g : x.G n := GeneralLinearGroup.mkOfDetNeZero X hX
  have hgv : g.val = X := rfl
  have := ArtinGaloisProofs.z6int2.phi_eq hE g₀ (g₀⁻¹ * g) (by
      intro a b; rw [Units.val_mul, hgv]; exact h1 a b) (by
      intro a b
      rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.coe_units_inv, hgv]
      exact h2 a b)
  rw [mul_inv_cancel_left, hgv] at this
  exact this.symm

end ArtinGaloisProofs.ShellIntegralContinuity
