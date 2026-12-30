import Gln.GaussianModel.AllRanks.Heights.FarCycle.RationalFunctionKernels

noncomputable section

namespace Grand.FarCycle
open GaussianFoundations Maass Filter Finset Real NumberField

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝕂 : Type} [Field 𝕂] {𝔢 : 𝕂 →+* GaussianFoundations.Motives.Qbar} {m : ℕ} {t : Fin (m + 1) → 𝕂}

def form : (Fin (m + 1) → 𝕂) →ₗ[𝕂] MvRationalFunctions 𝕂 (Fin m) := Fintype.linearCombination 𝕂 (Fin.cons 1 coord)

theorem form_ne_zero (z : t ≠ 0) : form t ≠ 0 := fun h => by
  have : (.C (t 0) + ∑ j : Fin m, .C (t j.succ) * .X j : MvPolynomial (Fin m) 𝕂) = 0 := IsFractionRing.injective _ (MvRationalFunctions 𝕂 (Fin m)) <| by
    simp only [form, Fintype.linearCombination_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Algebra.smul_def, mul_one] at h
    simp only [map_add, map_sum, map_mul, map_zero]; exact h
  have zero : t 0 = 0 := by simpa using congrArg (MvPolynomial.eval 0) this
  exact z (funext <| Fin.cases zero fun j => by simpa [zero, Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single j 1)) this)

namespace Base
variable (C : Base W 𝔢 (Fin m)) (i : Fin m)

def dir (k : ℕ) : Fin (m + 1) → ℤ := Fin.cons 1 (C.pt k)

def siteAt (k : ℕ) : (Fin (m + 1) → 𝕂) →ₗ[𝕂] 𝕂 := Fintype.linearCombination 𝕂 (C.dir k ·)

theorem siteAt_apply (k t) : C.siteAt k t = ∑ j, t j * C.dir k j := Fintype.linearCombination_apply ..

variable [NumberField 𝕂]

theorem ev_form (t) : ∀ᶠ k in C.𝒱 i, C.ev (form t) k = C.siteAt k t := by
  simp only [form, Fintype.linearCombination_apply, siteAt_apply]
  induction (univ : Finset (Fin (m + 1))) using Finset.cons_induction with
  | empty => simpa using C.ev_cst i 0
  | cons j s _ ih =>
    have : ∀ᶠ k in C.𝒱 i, C.ev (Fin.cons (α := fun _ => MvRationalFunctions 𝕂 _) 1 coord j) k = C.dir k j := j.cases (by simpa [dir] using C.ev_cst i 1) (C.ev_coord i)
    simp only [sum_cons, Algebra.smul_def] at ih ⊢
    generalize s.sum (M := MvRationalFunctions 𝕂 (Fin m)) _ = b at *; generalize Fin.cons (α := fun _ => MvRationalFunctions 𝕂 (Fin m)) 1 coord j = a at *
    filter_upwards [this, ih, C.ev_cst i (t j), C.ev_mul (cst (t j)) a i, C.ev_add (cst (t j) * a) b i]; simp +contextual

theorem eventually_siteAt_ne (z : t ≠ 0) : ∀ᶠ k in C.𝒱 i, C.siteAt k t ≠ 0 := by
  filter_upwards [C.ev_form i t, C.ev_ne i (form_ne_zero z)] with k e n using e ▸ n

theorem isIntegral_siteAt (h : ∀ j, IsIntegral ℤ (t j)) (k) : IsIntegral ℤ (C.siteAt k t) :=
  C.siteAt_apply k t ▸ .sum _ fun j _ => (h j).mul (isIntegral_intCast _)

theorem eventually_house_le (t) {c : ℝ} (p : 0 ≤ c) : ∀ᶠ k in C.𝒱 i, c * house (C.siteAt k t) ≤ exp (C.unit k) := by
  filter_upwards [C.slack i (c * ∑ j, house (t j))] with k l
  have e : 1 + ∑ j, |(C.pt k j : ℝ)| = ∑ j, |(C.dir k j : ℝ)| := by simp [dir, Fin.sum_univ_succ]
  refine le_trans ?_ l
  rw [mul_assoc, e, mul_sum, siteAt_apply]
  refine mul_le_mul_of_nonneg_left ((house_sum_le_sum_house ..).trans (sum_le_sum fun j m => (house_mul_le ..).trans ?_)) p
  rw [house_intCast, Int.cast_abs]; gcongr
  exact single_le_sum (f := fun j => house (t j)) (fun _ _ => house_nonneg _) m

theorem eventually_height_siteAt_le_unit (t) : ∀ᶠ k in C.𝒱 i, hgt (C.siteAt k t) ≤ C.unit k := by
  classical
  obtain ⟨N, z, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (univ.image t)
  filter_upwards [C.eventually_house_le i (N • t) (exp_nonneg (log N)), (C.tendsto_unit i).eventually_ge_atTop (log N)] with k l big
  have := height_le_of_house_le (C.isIntegral_siteAt (t := N • t) (fun j => h (t j) (by simp)) k) (sub_nonneg.2 big) (by rwa [exp_sub, le_div_iff₀' (exp_pos _)])
  rw [map_zsmul] at this
  linarith [height_le_log_add_height_smul z (C.siteAt k t)]

end Base

end Grand.FarCycle
