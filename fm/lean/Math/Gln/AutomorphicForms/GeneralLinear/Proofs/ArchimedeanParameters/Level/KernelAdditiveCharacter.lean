import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ChangeOfRing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.SuperdiagonalMap
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.UnipotentClosed
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelKernel₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def ee (A : UniformInfinitePlaces k 𝕜 Unit) : EE k ≃+* 𝕜 := A.E.trans (RingEquiv.piUnique (fun _ : Unit => 𝕜))
theorem continuous_ee₄ (A : UniformInfinitePlaces k 𝕜 Unit) : Continuous (ee A) := (continuous_apply ()).comp A.cont
theorem continuous_ee_symm (A : UniformInfinitePlaces k 𝕜 Unit) : Continuous (ee A).symm :=
  A.conti.comp (continuous_pi fun _ => continuous_id)

def GLSinglePlaceMulEquiv (A : UniformInfinitePlaces k 𝕜 Unit) : GL (Fin n) (EE k) ≃* GL (Fin n) 𝕜 where
  toFun := GeneralLinearGroup.map (ee A).toRingHom
  invFun := GeneralLinearGroup.map (ee A).symm.toRingHom
  left_inv x := by apply Units.ext; refine Matrix.ext fun a b => ?_; exact (ee A).symm_apply_apply _
  right_inv x := by apply Units.ext; refine Matrix.ext fun a b => ?_; exact (ee A).apply_symm_apply _
  map_mul' := map_mul _

theorem place_equiv_val_apply (A : UniformInfinitePlaces k 𝕜 Unit) (x : GL (Fin n) (EE k)) (a b : Fin n) : (GLSinglePlaceMulEquiv A x).val a b = ee A (x.val a b) := rfl
theorem place_equiv_inv_apply (A : UniformInfinitePlaces k 𝕜 Unit) (x : GL (Fin n) (EE k)) (a b : Fin n) : (GLSinglePlaceMulEquiv A x).inv a b = ee A (x.inv a b) := rfl
theorem continuous_place_equiv (A : UniformInfinitePlaces k 𝕜 Unit) : Continuous (GLSinglePlaceMulEquiv (n := n) A) := GeneralLinearForms.Proofs₂.AdelicGroupComponents.cont_map _ (continuous_ee₄ A)
theorem cont_Phs (A : UniformInfinitePlaces k 𝕜 Unit) : Continuous (GLSinglePlaceMulEquiv (n := n) A).symm := GeneralLinearForms.Proofs₂.AdelicGroupComponents.cont_map _ (continuous_ee_symm A)

theorem upper_bound₂ (A : UniformInfinitePlaces k 𝕜 Unit) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖ee A x‖ ≤ K * ‖x‖ :=
  ⟨‖((ee A).toRingHom.toAddMonoidHom).toRealLinearMap (continuous_ee₄ A)‖, norm_nonneg _, fun x =>
    ContinuousLinearMap.le_opNorm (((ee A).toRingHom.toAddMonoidHom).toRealLinearMap (continuous_ee₄ A)) x⟩

theorem ent (M : Matrix (Fin n) (Fin n) (EE k)) (i j : Fin n) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖M i j‖₊ ≤ ∑ j, ‖M i j‖₊ :=
    Finset.single_le_sum (f := fun j => ‖M i j‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h2 : ∑ j, ‖M i j‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖M i j‖₊ :=
    Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

theorem small (A : UniformInfinitePlaces k 𝕜 Unit) (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ x : GL (Fin n) (EE k), ‖x.val - 1‖ ≤ δ →
    ∀ i j, ‖((GLSinglePlaceMulEquiv A x).val - 1) i j‖ ≤ ε := by
  obtain ⟨K, hK, h⟩ := upper_bound₂ A
  refine ⟨ε / (K + 1), by positivity, fun x hx i j => ?_⟩
  have e : ((GLSinglePlaceMulEquiv A x).val - 1) i j = ee A ((x.val - 1) i j) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, place_equiv_val_apply, one_apply, one_apply]
    split_ifs <;> simp
  rw [e]
  calc ‖ee A ((x.val - 1) i j)‖ ≤ K * ‖(x.val - 1) i j‖ := h _
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left ((ent _ i j).trans hx) hK
    _ ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith

theorem nm_nonneg₂ (y : GL (Fin n) (EE k)) : 0 ≤ nm y := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem exists_size_le_mul_norm (A : UniformInfinitePlaces k 𝕜 Unit) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : GL (Fin (n + 1)) (EE k), bn (GLSinglePlaceMulEquiv A y) ≤ K * nm y := by
  obtain ⟨K, hK, h⟩ := upper_bound₂ A
  have hv : ∀ (y : GL (Fin (n + 1)) (EE k)) a b, ‖ee A (y.val a b)‖ ≤ K * ‖y.val‖ := fun y a b =>
    (h _).trans (mul_le_mul_of_nonneg_left (ent _ a b) hK)
  have hi : ∀ (y : GL (Fin (n + 1)) (EE k)) a b, ‖ee A (y.inv a b)‖ ≤ K * ‖y.inv‖ := fun y a b =>
    (h _).trans (mul_le_mul_of_nonneg_left (ent _ a b) hK)
  set c : ℝ := (n + 1) * K ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨(c + 1) + (n + 1) * ((n + 1) * K), by positivity, fun y => ?_⟩
  have hs := nm_nonneg₂ y
  have h1 : 1 ≤ c * nm y ^ 2 := by
    have e : (1 : 𝕜) = ∑ b, ee A (y.val 0 b) * ee A (y.inv b 0) := by
      have : (y.val * y.inv) 0 0 = 1 := by rw [y.val_inv]; simp
      rw [mul_apply] at this
      have t := congrArg (ee A) this
      rw [map_sum, map_one] at t
      simpa only [map_mul] using t.symm
    have : ‖(1 : 𝕜)‖ ≤ ∑ _b : Fin (n + 1), (K * ‖y.val‖) * (K * ‖y.inv‖) := by
      rw [e]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hv y 0 b) (hi y b 0) (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
    rw [norm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have q : ‖y.val‖ * ‖y.inv‖ ≤ nm y ^ 2 := by
      unfold nm; nlinarith [norm_nonneg y.val, norm_nonneg y.inv]
    calc (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (K * ‖y.val‖ * (K * ‖y.inv‖)) := this
      _ = c * (‖y.val‖ * ‖y.inv‖) := by rw [hc]; push_cast; ring
      _ ≤ c * nm y ^ 2 := mul_le_mul_of_nonneg_left q hc0
  have h2 : 1 ≤ (c + 1) * nm y := by
    rcases le_total 1 (nm y) with g | g
    · nlinarith
    · nlinarith
  have h3 : ∑ a, ∑ b, (‖(GLSinglePlaceMulEquiv A y).val a b‖ + ‖(GLSinglePlaceMulEquiv A y).inv a b‖) ≤ (n + 1) * ((n + 1) * K) * nm y := by
    have : ∀ a b, ‖(GLSinglePlaceMulEquiv A y).val a b‖ + ‖(GLSinglePlaceMulEquiv A y).inv a b‖ ≤ K * nm y := fun a b => by
      rw [place_equiv_val_apply, place_equiv_inv_apply]; unfold nm; rw [mul_add]; exact add_le_add (hv y a b) (hi y a b)
    calc _ ≤ ∑ _a : Fin (n + 1), ∑ _b : Fin (n + 1), K * nm y :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => this a b
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  unfold bn
  linarith

theorem psi_e (A : UniformInfinitePlaces k 𝕜 Unit) (c : ℤ) (x : EE k) :
    psi (algebraMap k _ (c : k) * infiniteInclusion x) = ek ((c : 𝕜) * ee A x) := by
  have : algebraMap k (Ad k) (c : k) * infiniteInclusion x = infiniteInclusion ((c : EE k) * x) := by
    rw [map_intCast, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
  rw [this, A.psi, Fintype.prod_unique]
  show ek (ee A ((c : EE k) * x)) = _
  rw [map_mul, map_intCast]

end GeneralLinearForms.Proofs₂.LevelKernel₂
