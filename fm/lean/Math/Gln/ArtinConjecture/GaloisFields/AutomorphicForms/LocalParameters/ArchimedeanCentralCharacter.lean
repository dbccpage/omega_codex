import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.RealStandardModule
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.CharacterOfGL1Form
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
set_option autoImplicit false
open Matrix
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.e_comp
open ArtinGaloisProofs.HeckeCharacterOfForm (scalarMatrix_val diagonalUnit_one₃ diagonalUnit_mul₄)

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

def ex (t : ℝ) : 𝕜ˣ := Units.mk0 ((Real.exp t : ℝ) : 𝕜) (by simp)

theorem exp_smul_one_eq_scalar₂ (t : ℝ) :
    (Matrix.isUnit_exp ((t : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜))).unit = RamanujanSelberg.blockScalarDiagonal n (ex t) := by
  refine Units.ext ?_
  show NormedSpace.exp ((t : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) = _
  rw [scalarMatrix_val, Matrix.smul_one_eq_diagonal, Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.exp_def]
  show NormedSpace.exp (t : 𝕜) = _
  rw [ex, Units.val_mk0, Real.exp_eq_exp_ℝ]
  exact (NormedSpace.algebraMap_exp_comm t).symm

theorem dia_mem_Kmax_of_norm_eq_one (x : 𝕜ˣ) (hx : ‖(x : 𝕜)‖ = 1) : (RamanujanSelberg.blockScalarDiagonal n x : GL (Fin n) 𝕜) ∈ AutomorphicRepresentation.UnitaryMatrices n 𝕜 := by
  show (RamanujanSelberg.blockScalarDiagonal n x : GL (Fin n) 𝕜).val ∈ Matrix.unitaryGroup (Fin n) 𝕜
  rw [Matrix.mem_unitaryGroup_iff, scalarMatrix_val, Matrix.smul_one_eq_diagonal, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp [RCLike.mul_conj, hx]

theorem central (π : AutomorphicRepresentation.Rep F n) (hW : π.W = ⊥) (j : GL (Fin n) 𝕜 →* RamanujanSelberg.G F n)
    (sm : ∀ φ ∈ π.V, RamanujanSelberg.SmoothAt j φ) (c : 𝕜ˣ → ℂ) (hc : ∀ φ ∈ π.V, ∀ x g, φ (g * j (RamanujanSelberg.blockScalarDiagonal n x)) = c x * φ g)
    (C : 𝕜ˣ → ℂ) (hm : ∀ x y, C (x * y) = C x * C y) (s : ℂ) (he : ∀ t : ℝ, C (ex t) = Complex.exp (t * s))
    {M : Set (GL (Fin n) 𝕜 → ℂ)} (hM : ∀ f ∈ M, ∀ x g, f (g * RamanujanSelberg.blockScalarDiagonal n x) = C x * f g)
    (hR : π.Receives j M) (x : 𝕜ˣ) : c x = C x := by
  obtain ⟨T, ⟨f, hf, hTf⟩, hT⟩ := hR
  obtain ⟨hV, hk, hl⟩ := hT f hf
  rw [hW, Submodule.mem_bot] at hTf
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 hTf
  simp only [hW, Submodule.mem_bot, sub_eq_zero] at hk hl
  have cm : ∀ x y, c (x * y) = c x * c y := fun x y => by
    have e : T f (g0 * j (RamanujanSelberg.blockScalarDiagonal n (x * y))) = T f (g0 * j (RamanujanSelberg.blockScalarDiagonal n x) * j (RamanujanSelberg.blockScalarDiagonal n y)) := by
      rw [diagonalUnit_mul₄, map_mul, mul_assoc]
    rw [hc _ hV, hc _ hV, hc _ hV] at e
    exact mul_right_cancel₀ h0 (e.trans (by ring))
  have u1 : ∀ z : 𝕜ˣ, ‖(z : 𝕜)‖ = 1 → c z = C z := fun z hz => by
    have e := congrFun (hk _ (dia_mem_Kmax_of_norm_eq_one z hz)) g0
    rw [show AutomorphicRepresentation.rt (RamanujanSelberg.blockScalarDiagonal n z) f = C z • f from funext fun g => hM f hf z g, map_smul] at e
    exact mul_right_cancel₀ h0 ((hc _ hV z g0).symm.trans e.symm)
  have d0 : ∀ g, deriv (fun t : ℝ => T f (g * j (Matrix.isUnit_exp ((t : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜))).unit)) 0 = s * T f g := fun g => by
    have e := congrFun (hl 1) g
    have : RamanujanSelberg.lie (MonoidHom.id (GL (Fin n) 𝕜)) (1 : Matrix (Fin n) (Fin n) 𝕜) f = s • f := funext fun k => by
      show deriv (fun t : ℝ => f (k * (Matrix.isUnit_exp ((t : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜))).unit)) 0 = s * f k
      simp only [exp_smul_one_eq_scalar₂, hM f hf, he]
      have hd : HasDerivAt (fun t : ℝ => Complex.exp (t * s) * f k) (s * f k) 0 := by
        simpa using ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const s)).cexp).mul_const (f k)
      exact hd.deriv
    rw [this, map_smul] at e
    exact e.symm
  let h : ℝ → ℂ := fun t => T f (g0 * j (RamanujanSelberg.blockScalarDiagonal n (ex t)))
  have hd : Differentiable ℝ h := by
    obtain ⟨Φ, hΦ, hΦ'⟩ := sm _ hV g0
    have op : IsOpen {y : Fin n → Fin n → 𝕜 | (Matrix.of y).det ≠ 0} :=
      isOpen_ne_fun (Continuous.matrix_det continuous_id) continuous_const
    intro t
    show DifferentiableAt ℝ (fun t => T f (g0 * j (RamanujanSelberg.blockScalarDiagonal n (ex t)))) t
    simp only [hΦ']
    have mem : ∀ r : ℝ, ((RamanujanSelberg.blockScalarDiagonal n (ex r) : GL (Fin n) 𝕜).val : Fin n → Fin n → 𝕜) ∈ {y : Fin n → Fin n → 𝕜 | (Matrix.of y).det ≠ 0} := fun r =>
      ((Matrix.isUnit_iff_isUnit_det _).1 (RamanujanSelberg.blockScalarDiagonal n (ex r) : GL (Fin n) 𝕜).isUnit).ne_zero
    refine DifferentiableAt.comp (f := fun r : ℝ => fun a b => (RamanujanSelberg.blockScalarDiagonal n (ex r) : GL (Fin n) 𝕜).val a b) (g := Φ)
      t ((hΦ.contDiffAt (x := fun a b => (RamanujanSelberg.blockScalarDiagonal n (ex t) : GL (Fin n) 𝕜).val a b) (op.mem_nhds (mem t))).differentiableAt (by simp)) ?_
    refine differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b => ?_
    simp only [scalarMatrix_val, ex, Units.val_mk0, Matrix.smul_apply, smul_eq_mul]
    exact ((RCLike.ofRealCLM.differentiable.comp Real.differentiable_exp) t).mul_const _
  have hh : ∀ t r : ℝ, h (t + r) = c (ex t) * h r := fun t r => by
    show T f (g0 * j (RamanujanSelberg.blockScalarDiagonal n (ex (t + r)))) = _ * T f (g0 * j (RamanujanSelberg.blockScalarDiagonal n (ex r)))
    rw [hc _ hV, hc _ hV, show (ex (t + r) : 𝕜ˣ) = ex t * ex r from Units.ext (by simp [ex, Real.exp_add]), cm, mul_assoc]
  have hder : ∀ t, HasDerivAt h (s * h t) t := fun t => by
    have a := (hd 0).hasDerivAt
    have b : deriv h 0 = s * T f g0 := by
      refine Eq.trans ?_ (d0 g0)
      show _ = deriv _ 0
      simp only [exp_smul_one_eq_scalar₂]
      rfl
    rw [b] at a
    have a' : HasDerivAt (fun r => c (ex t) * h (r - t)) (c (ex t) * (s * T f g0)) t := by
      have a0 : HasDerivAt h (s * T f g0) (t - t) := by rw [sub_self]; exact a
      exact (a0.comp_sub_const t t).const_mul (c (ex t))
    have e : (fun r => c (ex t) * h (r - t)) = h := funext fun r => by rw [← hh, add_sub_cancel]
    rw [e] at a'
    refine a'.congr_deriv ?_
    show _ = s * T f (g0 * j (RamanujanSelberg.blockScalarDiagonal n (ex t)))
    rw [hc _ hV]; ring
  have hexp : ∀ t : ℝ, h t = Complex.exp (t * s) * T f g0 := by
    have q : ∀ t, HasDerivAt (fun r : ℝ => h r * Complex.exp (-(r * s))) 0 t := fun t => by
      have := (hder t).mul ((((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const s).neg).cexp)
      refine this.congr_deriv ?_
      simp
      ring
    intro t
    have k := is_const_of_deriv_eq_zero (fun r => (q r).differentiableAt) (fun r => (q r).deriv) t 0
    have e0 : h 0 = T f g0 := by
      show T f (g0 * j (RamanujanSelberg.blockScalarDiagonal n (ex 0))) = _
      rw [show (ex 0 : 𝕜ˣ) = 1 from Units.ext (by simp [ex]), diagonalUnit_one₃, map_one, mul_one]
    rw [e0] at k
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at k
    rw [← k, mul_comm, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have u2 : ∀ t, c (ex t) = C (ex t) := fun t =>
    mul_right_cancel₀ h0 (((hc _ hV _ g0).symm.trans (hexp t)).trans (by rw [he]))
  have nx : (‖(x : 𝕜)‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 x.ne_zero
  have px : 0 < ‖(x : 𝕜)‖ := norm_pos_iff.2 x.ne_zero
  obtain ⟨z, hz, hxz⟩ : ∃ z : 𝕜ˣ, ‖(z : 𝕜)‖ = 1 ∧ x = z * ex (Real.log ‖(x : 𝕜)‖) := by
    refine ⟨x * (ex (Real.log ‖(x : 𝕜)‖))⁻¹, ?_, (inv_mul_cancel_right _ _).symm⟩
    simp [ex, Real.exp_log px, nx]
  rw [hxz, cm, hm, u1 z hz, u2]

end ArtinGaloisProofs.e_comp
