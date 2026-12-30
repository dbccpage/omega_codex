import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Inverse
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Derivations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open MvPowerSeries ProP.Comparison
open scoped Matrix

variable {I J σ τ K A B : Type} [Fintype J] [Field K]

section act
variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

def act (M : Matrix I J K) : (J → A) →ₗ[K] I → A := .pi fun i => ∑ j, M i j • .proj j

theorem act_apply (M : Matrix I J K) (x : J → A) (i : I) : act M x i = ∑ j, M i j • x j := by
  simp [act]

theorem map_act {F : Type} [FunLike F A B] [LinearMapClass F K A B] (φ : F) (M : Matrix I J K)
    (x : J → A) (i : I) : φ (act M x i) = act M (fun j => φ (x j)) i := by
  simp [act_apply]

theorem act_act [Fintype I] (M : Matrix σ I K) (N : Matrix I J K) (x : J → A) :
    act M (act N x) = act (M * N) x := by
  ext i
  simp only [act_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

@[simp] theorem act_one [DecidableEq J] (x : J → A) : act (1 : Matrix J J K) x = x := by
  ext i
  simp [act_apply, Matrix.one_apply]

theorem sub_act (M N : Matrix I J K) (x : J → A) : act (M - N) x = act M x - act N x := by
  ext i
  simp [act_apply, sub_smul]

theorem smul_act (c : K) (M : Matrix I J K) (x : J → A) : act (c • M) x = c • act M x := by
  ext i
  simp [act_apply, Finset.smul_sum, mul_smul]

end act

theorem act_mul (M : Matrix I J K) (x : J → MvPowerSeries σ K) (f : MvPowerSeries σ K) (i : I) :
    act M (fun j => x j * f) i = act M x i * f := (map_act (LinearMap.mulRight K f) M x i).symm

theorem constantCoeff_act_eq_zero (M : Matrix I J K) {x : J → MvPowerSeries σ K}
    (hx : ∀ j, constantCoeff (x j) = 0) (i : I) : constantCoeff (act M x i) = 0 := by
  simp [act_apply, hx]

theorem pderiv_act_eq_act_pderiv (M : Matrix I J K) (x : J → MvPowerSeries σ K) (i : I) (a : σ) :
    pderiv a (act M x i) = act M (fun j => pderiv a (x j)) i := map_act (pderiv a).toLinearMap M x i

theorem subst_act {y : σ → MvPowerSeries τ K} (hy : HasSubst y) (M : Matrix I J K)
    (x : J → MvPowerSeries σ K) (i : I) : subst y (act M x i) = act M (fun j => subst y (x j)) i := by
  simpa using map_act (substAlgHom (R := K) hy) M x i

theorem pderiv_act_X (M : Matrix I J K) (i : I) (j : J) :
    pderiv j (act M (X : J → MvPowerSeries J K) i) = M i j • 1 := by
  classical
  simp [act_apply, pderiv_X, Pi.single_apply]

theorem subst_inv_of_constantCoeff_ne_zero {x : J → MvPowerSeries σ K} (hx : ∀ j, constantCoeff (x j) = 0)
    {f : MvPowerSeries J K} (hf : constantCoeff f ≠ 0) : subst x f⁻¹ = (subst x f)⁻¹ := by
  have sub := hasSubst_of_constantCoeff_zero hx
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by rwa [Model.constantCoeff_subst_of_zero hx]),
    ← subst_mul sub, MvPowerSeries.inv_mul_cancel _ hf, ← coe_substAlgHom sub, map_one]

variable (E : Matrix J J K)

def weyl (j : J) : Module.End K (MvPowerSeries J K) :=
  (pderiv j).toLinearMap + LinearMap.mulLeft K (act E X j)

theorem weyl_apply (j : J) (f : MvPowerSeries J K) : weyl E j f = pderiv j f + act E X j * f := rfl

theorem weyl_weyl (i j : J) (f : MvPowerSeries J K) :
    weyl E i (weyl E j f) = weyl E j (weyl E i f) + (E - Eᵀ) j i • f := by
  simp only [weyl_apply, map_add, Model.pderiv_mul_eq, pderiv_act_X, Transport.pderiv_pderiv i j,
    Matrix.sub_apply, Matrix.transpose_apply, Algebra.smul_def, map_sub]
  ring

theorem act_weyl_weyl (V : Matrix I J K) (b : I) (j : J) (f : MvPowerSeries J K) :
    act V (weyl E · (weyl E j f)) b = weyl E j (act V (weyl E · f) b) + (V * (E - Eᵀ)ᵀ) b j • f := by
  simp only [act_apply, weyl_weyl E _ j, smul_add, Finset.sum_add_distrib, map_sum, map_smul,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul, mul_smul]

theorem pderiv_div {ϑ : MvPowerSeries J K} (h : constantCoeff ϑ ≠ 0) (j : J) (f : MvPowerSeries J K) :
    pderiv j (f * ϑ⁻¹) = weyl E j f * ϑ⁻¹ - weyl E j ϑ * (ϑ⁻¹ * (f * ϑ⁻¹)) := by
  rw [Model.pderiv_mul_eq, pderiv_inv', weyl_apply, weyl_apply]
  linear_combination act E X j * f * ϑ⁻¹ * MvPowerSeries.mul_inv_cancel _ h

theorem weyl_subst [Fintype I] (T : Matrix J I K) (i : I) (f : MvPowerSeries J K) :
    weyl (Tᵀ * E * T) i (subst (act T X) f) = act Tᵀ (fun j => subst (act T X) (weyl E j f)) i := by
  have zero := constantCoeff_act_eq_zero T (constantCoeff_X (R := K))
  have sub := hasSubst_of_constantCoeff_zero zero
  simp only [weyl_apply, pderiv_subst zero, pderiv_act_X, subst_add sub, subst_mul sub, subst_act sub,
    subst_X sub, ← act_act, act_apply Tᵀ, Finset.sum_mul, smul_add, Finset.sum_add_distrib]
  simp

def holomorphic (V : Matrix I J K) : Submodule K (MvPowerSeries J K) :=
  LinearMap.ker (act V ∘ₗ .pi (weyl E))

variable {E}

theorem mem_holomorphic {V : Matrix I J K} {f : MvPowerSeries J K} :
    f ∈ holomorphic E V ↔ ∀ b, act V (weyl E · f) b = 0 := funext_iff

theorem act_pderiv_div {V : Matrix I J K} {ϑ : MvPowerSeries J K} (h : constantCoeff ϑ ≠ 0)
    (hϑ : ϑ ∈ holomorphic E V) (f : MvPowerSeries J K) (b : I) :
    act V (pderiv · (f * ϑ⁻¹)) b = act V (weyl E · f) b * ϑ⁻¹ := by
  simp only [pderiv_div E h]
  rw [← Pi.sub_def, map_sub, Pi.sub_apply, act_mul, act_mul, mem_holomorphic.1 hϑ, zero_mul, sub_zero]

theorem eq_zero_of_constantCoeff_eq_zero_of_pderiv_stable [CharZero K] {P : MvPowerSeries σ K → Prop}
    (zero : ∀ f, P f → constantCoeff f = 0) (stable : ∀ f j, P f → P (pderiv j f))
    {f : MvPowerSeries σ K} (hf : P f) : f = 0 := by
  ext d
  induction d using WellFoundedLT.induction generalizing f with | _ d ih
  obtain rfl | hd := eq_or_ne d 0
  · exact zero f hf
  obtain ⟨e, j, rfl⟩ := Model.exists_eq_add_single hd
  have := ih e (lt_add_of_pos_right _ (by simp [pos_iff_ne_zero])) (stable f j hf)
  rw [coeff_pderiv] at this
  exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)

end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
