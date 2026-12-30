import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.TensorPowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.OneParameterGroups
open Matrix
open LanglandsGroupTheory.Forms (tensorPower)
open GeneralLinearForms.Link.ST (Scalar)
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
namespace GeneralLinearForms.Cuspidal.LieStep
open GeneralLinearForms.LanglandsGroupStatements
open Ten
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n k : ℕ} {ρ : Param Γ n}

theorem commSign_conjTranspose {A : TensorPowerOperator k n} (h : CommSign ρ A) : CommSign ρ Aᴴ := fun g => by
  obtain ⟨s, s2, e⟩ := h g⁻¹
  have s3 : star s ^ 2 = 1 := by rw [← star_pow, s2, star_one]
  refine ⟨star s, s3, ?_⟩
  have := congrArg conjTranspose e
  rw [map_inv, show ((ρ g)⁻¹).val = (ρ g).valᴴ from rfl, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_tensorPower, conjTranspose_conjTranspose] at this
  rw [this, smul_smul, ← sq, s3, one_smul]

variable (ρ k) in
def alg : Submodule ℂ (ComplexSquareMatrix₅ n) where
  carrier := {X | ∀ A : TensorPowerOperator k n, CommSign ρ A → Commute A (der k X)}
  add_mem' hX hY A h := der_add (k := k) _ _ ▸ (hX A h).add_right (hY A h)
  zero_mem' A _ := der_zero (k := k) (n := n) ▸ Commute.zero_right A
  smul_mem' c _ hX A h := der_smul (k := k) c _ ▸ (hX A h).smul_right c

theorem stable : Stable ρ (alg k ρ) := fun g X hX A h => by
  have u1 : (tensorPower k (ρ g).val)ᴴ * tensorPower k (ρ g).val = 1 := (tensorPower_mem_unitaryGroup (ρ g).2).1
  have u2 : tensorPower k (ρ g).val * (tensorPower k (ρ g).val)ᴴ = 1 := (tensorPower_mem_unitaryGroup (ρ g).2).2
  rw [der_conj' (ρ g).2.2]
  obtain ⟨s, s2, e⟩ := h g
  have c := (hX A h).eq
  generalize tensorPower k (ρ g).val = T at *
  have e1 : A * T = s • (T * A) := by rw [e, smul_smul, ← sq, s2, one_smul]
  have e2 : Tᴴ * A = s • (A * Tᴴ) := by
    calc Tᴴ * A = Tᴴ * (A * T) * Tᴴ := by rw [mul_assoc, mul_assoc, u2, mul_one]
      _ = _ := by rw [e1, mul_smul_comm, smul_mul_assoc, ← mul_assoc, u1, one_mul]
  change _ = _
  rw [mul_assoc _ _ A, e2, ← mul_assoc, ← mul_assoc, e1, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_assoc T A, c]
  simp only [mul_assoc]

theorem hasDerivAt_tensorPower {γ : ℝ → ComplexSquareMatrix₅ n} {X : ComplexSquareMatrix₅ n} (o : γ 0 = 1) (d : ∀ a b, HasDerivAt (fun t => γ t a b) (X a b) 0) (s t : Fin k → Fin n) :
    HasDerivAt (fun x => tensorPower k (γ x) s t) (der k X s t) 0 := by
  have := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => d (s i) (t i)
  simp only [tensorPower_apply]
  convert this using 1
  simp only [der, of_apply, o, one_apply, smul_eq_mul, mul_comm]

theorem deriv_zero {f : ℝ → ℂ} {a : ℂ} (h : HasDerivAt f a 0) (e : ∀ t, f t = 0) : a = 0 :=
  h.unique (by rw [funext e]; exact hasDerivAt_const _ _)
end LieStep
open LieStep Ten

theorem s_lie : St_lie := fun Γ _ _ n ρ hn ⟨c, cc, cm, ns⟩ k => by
  obtain ⟨X', ⟨o, d⟩, sc⟩ := Link.ST.st_der (J := Unit) (fun _ => n) (fun t _ => ρ (c t))
    ⟨continuous_pi fun _ => ρ.continuous.comp cc, fun s t => funext fun _ => by simp [cm]⟩
  set X : ComplexSquareMatrix₅ n := X' ()
  replace o : (ρ (c 0)).val = 1 := congrArg Subtype.val (congrFun o ())
  replace d : ∀ a b, HasDerivAt (fun t => (ρ (c t)).val a b) (X a b) 0 := d ()
  have nX : ¬ Link.ST.Scalar X := fun h => ns (sc () h)
  have one : 1 ∈ alg k ρ := fun A _ => der_one (k := k) (n := n) ▸ (Commute.one_right A).smul_right _
  have hX : X ∈ alg k ρ := fun A h => by
    have cA : ∀ t, A * tensorPower k (ρ (c t)).val = tensorPower k (ρ (c t)).val * A := fun t => by
      obtain ⟨s, s2, e⟩ := h (c (t / 2))
      rw [← add_halves t, cm, map_mul, Submonoid.coe_mul, map_mul, mul_assoc, e, mul_smul_comm, ← mul_assoc _ A, e, smul_mul_assoc, smul_smul, ← sq s, s2, one_smul, mul_assoc]
    ext s t
    have D := hasDerivAt_tensorPower (k := k) (γ := fun t => (ρ (c t)).val) o d
    exact sub_eq_zero.1 (deriv_zero ((HasDerivAt.fun_sum (u := Finset.univ) fun r _ => (D r t).const_mul (A s r)).fun_sub
      (HasDerivAt.fun_sum (u := Finset.univ) fun r _ => (D s r).mul_const (A r t))) fun x => sub_eq_zero.2 (congrFun (congrFun (cA x) s) t))
  refine ⟨alg k ρ, ⟨one, fun Y hY A h => ?_, fun Y hY Z hZ A h => ?_, X, hX, nX⟩, stable, fun _ h => h, fun χ hχ => ?_⟩
  · have := congrArg conjTranspose (hY _ (commSign_conjTranspose h)).eq
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, derivation_conjTranspose] at this
    exact this.symm
  · rw [der_lie]
    exact ((hY A h).mul_right (hZ A h)).sub_right ((hZ A h).mul_right (hY A h))
  · have D : ∀ a b, HasDerivAt (fun t => χ (c t) * (1 : ComplexSquareMatrix₅ n) a b) (X a b + X b a) 0 := fun a b => by
      have := HasDerivAt.fun_sum (u := Finset.univ) fun r _ => (d a r).fun_mul (d b r)
      convert this using 1
      · exact funext fun t => (congrFun (congrFun (hχ (c t)) a) b).symm
      · simp [o, one_apply, Finset.sum_add_distrib]
    let i : Fin n := ⟨0, hn⟩
    refine ⟨X - X i i • 1, Submodule.sub_mem _ hX (Submodule.smul_mem _ _ one), fun h => nX ⟨_, sub_eq_zero.1 h⟩, ?_⟩
    ext a b
    have := deriv_zero ((D a b).fun_sub ((D i i).mul_const ((1 : ComplexSquareMatrix₅ n) a b))) fun t => by simp
    simp only [transpose_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, one_apply, eq_comm (a := b)] at this ⊢
    linear_combination this
end GeneralLinearForms.Cuspidal
