import Gln.Functoriality.Statements.CentreFiniteness.AnalyticDefs
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.B
open AutomorphicRepresentation

section gen
variable {Es : Type} [NormedAddCommGroup Es] [NormedSpace ℝ Es]

theorem inf_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  simp

theorem snd_rule {Φ : Es → ℂ} {x0 : Es} (hΦ : ContDiffAt ℝ ∞ Φ x0) (m : Es →L[ℝ] Es) (v : Es) :
    fderiv ℝ (fun x => fderiv ℝ Φ x (m x)) x0 v =
      fderiv ℝ (fderiv ℝ Φ) x0 v (m x0) + fderiv ℝ Φ x0 (m v) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ Φ) x0 :=
    (hΦ.fderiv_right (m := ∞) inf_le).differentiableAt (by simp)
  have h2 := h1.hasFDerivAt.clm_apply m.hasFDerivAt
  rw [h2.fderiv]
  simp [add_comm]
end gen

section mat
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] {n : ℕ}

def mR (Y : Matrix (Fin n) (Fin n) A) : (Fin n → Fin n → A) →L[ℝ] (Fin n → Fin n → A) :=
  ⟨⟨⟨fun x a b => (Matrix.of x * Y) a b, fun x y => by
      funext a b
      simp only [Matrix.mul_apply, Matrix.of_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩,
    fun c x => by
      funext a b
      simp only [Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum,
        RingHom.id_apply]⟩,
    continuous_pi fun a => continuous_pi fun b => by
      simp only [Matrix.mul_apply, Matrix.of_apply]
      refine continuous_finsetSum _ fun c _ => ?_
      have hc : Continuous fun x : Fin n → Fin n → A => x a c :=
        (continuous_apply c).comp (continuous_apply a)
      exact hc.mul continuous_const⟩

theorem mR_mR_eq_mR_mul (Y Y' : Matrix (Fin n) (Fin n) A) (x : Fin n → Fin n → A) :
    mR Y' (mR Y x) = mR (Y * Y') x := by
  funext a b
  show (Matrix.of x * Y * Y') a b = (Matrix.of x * (Y * Y')) a b
  rw [Matrix.mul_assoc]

theorem matrixRightField_sub (Y Z : Matrix (Fin n) (Fin n) A) (x : Fin n → Fin n → A) :
    mR (Y - Z) x = mR Y x - mR Z x := by
  funext a b
  show (Matrix.of x * (Y - Z)) a b = (Matrix.of x * Y) a b - (Matrix.of x * Z) a b
  rw [Matrix.mul_sub]
  rfl

theorem comm_alg (Y Y' : Matrix (Fin n) (Fin n) A) (x : Fin n → Fin n → A)
    (L : (Fin n → Fin n → A) →L[ℝ] ℂ)
    (P : (Fin n → Fin n → A) →L[ℝ] (Fin n → Fin n → A) →L[ℝ] ℂ)
    (hs : P (mR Y x) (mR Y' x) = P (mR Y' x) (mR Y x)) :
    P (mR Y x) (mR Y' x) + L (mR Y' (mR Y x)) - (P (mR Y' x) (mR Y x) + L (mR Y (mR Y' x))) =
      L (mR (Y * Y' - Y' * Y) x) := by
  rw [hs, mR_mR_eq_mR_mul, mR_mR_eq_mR_mul, matrixRightField_sub, map_sub]
  ring
end mat

section an
variable {F : Type} [Field F] {n : ℕ}

theorem mem_units (h : GL (Fin n) (InfiniteAdeleSpace F)) :
    h.val ∈ {x : Fin n → Fin n → InfiniteAdeleSpace F | IsUnit (Matrix.of x).det} :=
  (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit

variable [NumberField F]

theorem D_at (h0 : LieDerivInCoordinates) {f : AdelicFunction F n} {g : RamanujanSelberg.G F n} {Φ : (Fin n → Fin n → InfiniteAdeleSpace F) → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ {x | IsUnit (Matrix.of x).det})
    (hf : ∀ h : GL (Fin n) (InfiniteAdeleSpace F), f (g * jArch h) = Φ h.val) (Y : InfiniteAdeleMatrix F n)
    (h : GL (Fin n) (InfiniteAdeleSpace F)) : D Y f (g * jArch h) = fderiv ℝ Φ h.val (mR Y h.val) :=
  (h0 F n).2 f g Φ hΦ hf Y h

theorem D2 (h0 : LieDerivInCoordinates) {f : AdelicFunction F n} {g : RamanujanSelberg.G F n} {Φ : (Fin n → Fin n → InfiniteAdeleSpace F) → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ {x | IsUnit (Matrix.of x).det})
    (hf : ∀ h : GL (Fin n) (InfiniteAdeleSpace F), f (g * jArch h) = Φ h.val) (Y Y' : InfiniteAdeleMatrix F n) :
    D Y (D Y' f) g =
      fderiv ℝ (fderiv ℝ Φ) (1 : GL (Fin n) (InfiniteAdeleSpace F)).val (mR Y (1 : GL (Fin n) (InfiniteAdeleSpace F)).val)
          (mR Y' (1 : GL (Fin n) (InfiniteAdeleSpace F)).val) +
        fderiv ℝ Φ (1 : GL (Fin n) (InfiniteAdeleSpace F)).val (mR Y' (mR Y (1 : GL (Fin n) (InfiniteAdeleSpace F)).val)) := by
  have hU := (h0 F n).1
  have c1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ Φ x (mR Y' x))
      {x : Fin n → Fin n → InfiniteAdeleSpace F | IsUnit (Matrix.of x).det} :=
    (hΦ.fderiv_of_isOpen hU inf_le).clm_apply (mR Y').contDiff.contDiffOn
  have e1 : ∀ h : GL (Fin n) (InfiniteAdeleSpace F), D Y' f (g * jArch h) = fderiv ℝ Φ h.val (mR Y' h.val) :=
    fun h => D_at h0 hΦ hf Y' h
  have e2 := D_at h0 c1 e1 Y 1
  rw [map_one, mul_one] at e2
  rw [e2]
  exact snd_rule (hΦ.contDiffAt (hU.mem_nhds (mem_units 1))) _ _
end an
end AutomorphicRepComparison.Z.B

namespace AutomorphicRepComparison.Z
open AutomorphicRepresentation
theorem zL2 : CommutatorFormulaOfCoordinates := by
  intro h0 F _ _ n f Y Y' sm
  funext g
  obtain ⟨Φ, hΦ, hf⟩ := sm g
  have hU := (h0 F n).1
  have hc : ContDiffAt ℝ ∞ Φ (1 : GL (Fin n) (InfiniteAdeleSpace F)).val :=
    hΦ.contDiffAt (hU.mem_nhds (B.mem_units 1))
  have s : IsSymmSndFDerivAt ℝ Φ (1 : GL (Fin n) (InfiniteAdeleSpace F)).val :=
    hc.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
  have e3 := B.D_at h0 hΦ hf (Y * Y' - Y' * Y) 1
  rw [map_one, mul_one] at e3
  rw [Pi.sub_apply, B.D2 h0 hΦ hf Y Y', B.D2 h0 hΦ hf Y' Y, e3]
  exact B.comm_alg Y Y' _ _ _ (s _ _)
end AutomorphicRepComparison.Z
end
