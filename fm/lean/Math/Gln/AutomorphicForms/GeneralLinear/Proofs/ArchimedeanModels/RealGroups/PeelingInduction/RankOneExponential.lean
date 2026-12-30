import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.RankOneEigenvalues
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.Properties

open Filter Complex MeasureTheory Matrix
open scoped Topology ContDiff ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.PeelingRankOne
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet RamanujanSelberg
open GeneralLinearForms.Proofs₂.MatrixDerivatives (Sm ex)

variable {𝕜 : Type} [RCLike 𝕜]

theorem ex_val (c : 𝕜) (t : ℝ) : (ex (single (0 : Fin 1) 0 c) t).val = diagonal fun _ => NormedSpace.exp ((t : 𝕜) * c) := by
  show NormedSpace.exp ((t : 𝕜) • single (0 : Fin 1) 0 c) = _
  have : (t : 𝕜) • single (0 : Fin 1) 0 c = diagonal fun _ => (t : 𝕜) * c := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  rw [this, Matrix.exp_diagonal, Pi.exp_def]

def eY (y : 𝕜) : GL (Fin 1) 𝕜 := ex (single 0 0 1) (RCLike.re y) * ex (single 0 0 RCLike.I) (RCLike.im y)

theorem dt_eY_eq_exp (y : 𝕜) : (dt (eY y)).val = NormedSpace.exp y := by
  show (eY y).val.det = _
  unfold eY
  rw [Units.val_mul, ex_val, ex_val, diagonal_mul_diagonal, det_diagonal]
  simp only [Finset.univ_unique, Finset.prod_singleton, mul_one]
  rw [← NormedSpace.exp_add, RCLike.re_add_im]

theorem gl_one_ext_det {g h : GL (Fin 1) 𝕜} (e : (dt g).val = (dt h).val) : g = h := by
  apply Units.ext
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have e' : g.val.det = h.val.det := e
  simpa [Matrix.det_fin_one] using e'

def ccH (𝕜 : Type) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun := cc
  map_one' := (GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).2.1
  map_mul' x y := ((GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).1 x y).2.1
  map_zero' := by simp [cc]
  map_add' x y := ((GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).1 x y).1

theorem cc_exp (y : 𝕜) : cc (NormedSpace.exp y) = cexp (cc y) := by
  have := NormedSpace.map_exp (ccH 𝕜) (GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).2.2.1 y
  rw [Complex.exp_eq_exp_ℂ]; exact this

theorem cc_norm (x : 𝕜) : ‖cc x‖ = ‖x‖ := ((GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).1 x x).2.2

theorem cc_inj {x y : 𝕜} (h : cc x = cc y) : x = y := by
  have h1 : ccH 𝕜 (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.2 h
  have h2 : ‖x - y‖ = 0 := by rw [← cc_norm]; exact norm_eq_zero.2 h1
  exact sub_eq_zero.1 (norm_eq_zero.1 h2)

theorem norm_exp (y : 𝕜) : ‖NormedSpace.exp y‖ = Real.exp (RCLike.re y) := by
  rw [← cc_norm, cc_exp, Complex.norm_exp]; simp [cc]

theorem character_exp (x : CharacterEntry) (u : 𝕜ˣ) (y : 𝕜) (h : u.val = NormedSpace.exp y) :
    ch x u = cexp (I * x.1 * (RCLike.im y : ℝ) + x.2 * dd 𝕜 * (RCLike.re y : ℝ)) := by
  unfold ch md
  rw [h, norm_exp, cc_exp, Real.log_pow, Real.log_exp, Complex.exp_add]
  congr 1
  · have : cexp (cc y) / (Real.exp (RCLike.re y) : ℝ) = cexp ((RCLike.im y : ℝ) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_sub]; congr 1; simp [cc]
    rw [this, ← Complex.exp_int_mul]; congr 1; ring
  · congr 1; push_cast; ring

theorem exists_eq_exp_of_bijective (h : Function.Bijective (cc : 𝕜 → ℂ)) (t : 𝕜ˣ) : ∃ y : 𝕜, t.val = NormedSpace.exp y := by
  obtain ⟨y, hy⟩ := h.2 (Complex.log (cc t.val))
  refine ⟨y, cc_inj ?_⟩
  have h0 : cc t.val ≠ 0 := by rw [← norm_ne_zero_iff, cc_norm]; exact norm_ne_zero_iff.2 t.ne_zero
  rw [cc_exp, hy, Complex.exp_log h0]

theorem surj1 (h : ∀ x : 𝕜, RCLike.im x = 0) (t : 𝕜ˣ) : ∃ y : 𝕜, t.val = NormedSpace.exp y ∨ t.val = -NormedSpace.exp y := by
  have h0 : RCLike.re t.val ≠ 0 := fun h1 => t.ne_zero (by rw [← RCLike.re_add_im t.val, h1, h]; simp)
  have e1 : cc (NormedSpace.exp ((Real.log |RCLike.re t.val| : ℝ) : 𝕜)) = (|RCLike.re t.val| : ℝ) := by
    rw [cc_exp]; simp only [cc, RCLike.ofReal_re, RCLike.ofReal_im, Complex.ofReal_zero, zero_mul, add_zero]
    rw [← Complex.ofReal_exp, Real.exp_log (abs_pos.2 h0)]
  have e2 : cc t.val = (RCLike.re t.val : ℝ) := by simp [cc, h]
  refine ⟨((Real.log |RCLike.re t.val| : ℝ) : 𝕜), ?_⟩
  rcases abs_choice (RCLike.re t.val) with h1 | h1
  · left; apply cc_inj; rw [e1, e2, h1]
  · right; apply cc_inj
    have : cc (-NormedSpace.exp ((Real.log |RCLike.re t.val| : ℝ) : 𝕜)) = -cc (NormedSpace.exp ((Real.log |RCLike.re t.val| : ℝ) : 𝕜)) := map_neg (ccH 𝕜) _
    rw [this, e1, e2, h1]; simp

theorem feY {f : GL (Fin 1) 𝕜 → ℂ} (hf : Sm f) (α β : ℂ) (h1 : ∀ g, lie (MonoidHom.id _) (single 0 0 1) f g = α * f g)
    (h2 : ∀ g, lie (MonoidHom.id _) (single 0 0 RCLike.I) f g = β * f g) (g : GL (Fin 1) 𝕜) (y : 𝕜) :
    f (g * eY y) = cexp (α * (RCLike.re y : ℝ) + β * (RCLike.im y : ℝ)) * f g := by
  unfold eY
  rw [← mul_assoc, flow hf _ β h2, flow hf _ α h1, Complex.exp_add]; ring

end GeneralLinearForms.Proofs₂.PeelingRankOne
