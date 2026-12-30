import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.GaloisRepresentation
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.EntireFunctions.ZeroSetNull

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

noncomputable def normalisingExponent (P η : Matrix (Fin g) (Fin n) ℂ) (x : Fin n → ℂ) (b : Fin g → ℂ) : ℂ :=
  -(1 / 2) * ((η *ᵥ x) ⬝ᵥ (P *ᵥ x)) - (η *ᵥ x) ⬝ᵥ b

noncomputable def normalisedThetaFunction (Θ : Klein K n g ι Rel) (i : ι) (x : Fin n → ℂ) (b : Fin g → ℂ) : ℂ :=
  exp (normalisingExponent Θ.P Θ.η x b) * Θ.θ i (Θ.P *ᵥ x + b)

theorem normalisingExponent_parallelogram (P η : Matrix (Fin g) (Fin n) ℂ) (x x' : Fin n → ℂ) (b b' : Fin g → ℂ) :
    normalisingExponent P η (x + x') (b + b') + normalisingExponent P η (x - x') (b - b')
      = 2 * normalisingExponent P η x b + 2 * normalisingExponent P η x' b' := by
  simp only [normalisingExponent, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub]
  ring

theorem normalisingExponent_add_self (P η : Matrix (Fin g) (Fin n) ℂ) (x : Fin n → ℂ) (b : Fin g → ℂ) :
    normalisingExponent P η (x + x) (b + b) = 4 * normalisingExponent P η x b := by
  simp only [normalisingExponent, mulVec_add, add_dotProduct, dotProduct_add]
  ring

theorem exp_four_mul_eq_pow (a : ℂ) : exp (4 * a) = exp a ^ 4 := by
  rw [show (4 : ℂ) * a = a + a + a + a by ring]
  simp only [exp_add]
  ring

theorem normalisingExponent_shift (Θ : Klein K n g ι Rel) (x w : Fin n → ℂ) (b : Fin g → ℂ) :
    normalisingExponent Θ.P Θ.η (x + w) b + (Θ.η *ᵥ w) ⬝ᵥ (Θ.P *ᵥ x + b + (1 / 2 : ℂ) • Θ.P *ᵥ w)
      = normalisingExponent Θ.P Θ.η x b + Real.pi * I * IntMatrixBilinearForm Θ.E x w := by
  have hl := Θ.leg x w
  simp only [normalisingExponent, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul,
    smul_mulVec]
  linear_combination (1 / 2 : ℂ) * hl

theorem klein_theta_differentiable (Θ : Klein K n g ι Rel) (i : ι) : Differentiable ℂ (Θ.θ i) :=
  fun z => (Θ.an i z (Set.mem_univ _)).differentiableAt

theorem differentiable_partialDeriv_of_analytic {f : (Fin g → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ) (l : Fin g) :
    Differentiable ℂ (pd l f) := fun z =>
  ((hf.fderiv z (Set.mem_univ _)).differentiableAt).clm_apply
    (differentiableAt_const _)

theorem hasFDerivAt_dotProduct_left (a b : Fin g → ℂ) :
    HasFDerivAt (fun y : Fin g → ℂ => a ⬝ᵥ y)
      (∑ j, a j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j) b := by
  have h : (fun y : Fin g → ℂ => a ⬝ᵥ y) =
      ⇑(∑ j, a j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j) := by
    funext y; simp [dotProduct]
  rw [h]; exact ContinuousLinearMap.hasFDerivAt _

theorem partialDeriv_exp_normalisingExponent_mul (P η : Matrix (Fin g) (Fin n) ℂ) (x : Fin n → ℂ) (f : (Fin g → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (k : Fin g) (b : Fin g → ℂ) :
    pd k (fun y => exp (normalisingExponent P η x y) * f (P *ᵥ x + y)) b
      = exp (normalisingExponent P η x b) * (pd k f (P *ᵥ x + b) - (η *ᵥ x) k * f (P *ᵥ x + b)) := by
  have h1 : HasFDerivAt (fun y : Fin g → ℂ => normalisingExponent P η x y)
      (-(∑ j, (η *ᵥ x) j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j)) b :=
    (hasFDerivAt_dotProduct_left (η *ᵥ x) b).const_sub (-(1 / 2) * ((η *ᵥ x) ⬝ᵥ (P *ᵥ x)))
  have h3 : HasFDerivAt (fun y : Fin g → ℂ => f (P *ᵥ x + y)) (fderiv ℂ f (P *ᵥ x + b)) b := by
    simpa [Function.comp_def] using
      (hf (P *ᵥ x + b)).hasFDerivAt.comp b ((hasFDerivAt_id b).const_add (P *ᵥ x))
  unfold pd
  rw [(h1.cexp.fun_mul h3).fderiv]
  simp [Pi.single_apply] <;> ring

theorem partialDeriv_sub_const_mul₂ (f h : (Fin g → ℂ) → ℂ) (hf : Differentiable ℂ f) (hh : Differentiable ℂ h)
    (c : ℂ) (k : Fin g) (z : Fin g → ℂ) :
    pd k (fun y => f y - c * h y) z = pd k f z - c * pd k h z := by
  unfold pd
  rw [((hf z).hasFDerivAt.fun_sub ((hh z).hasFDerivAt.const_mul c)).fderiv]
  simp

theorem partialDeriv_normalisedThetaFunction (Θ : Klein K n g ι Rel) (i : ι) (x : Fin n → ℂ) (k : Fin g) (b : Fin g → ℂ) :
    pd k (normalisedThetaFunction Θ i x) b = exp (normalisingExponent Θ.P Θ.η x b) *
      (pd k (Θ.θ i) (Θ.P *ᵥ x + b) - (Θ.η *ᵥ x) k * Θ.θ i (Θ.P *ᵥ x + b)) :=
  partialDeriv_exp_normalisingExponent_mul Θ.P Θ.η x (Θ.θ i) (klein_theta_differentiable Θ i) k b

theorem partialDeriv_two_normalisedThetaFunction (Θ : Klein K n g ι Rel) (i : ι) (x : Fin n → ℂ) (k l : Fin g) (b : Fin g → ℂ) :
    pd k (pd l (normalisedThetaFunction Θ i x)) b = exp (normalisingExponent Θ.P Θ.η x b) *
      (pd k (pd l (Θ.θ i)) (Θ.P *ᵥ x + b) - (Θ.η *ᵥ x) l * pd k (Θ.θ i) (Θ.P *ᵥ x + b)
        - (Θ.η *ᵥ x) k * (pd l (Θ.θ i) (Θ.P *ᵥ x + b) - (Θ.η *ᵥ x) l * Θ.θ i (Θ.P *ᵥ x + b))) := by
  have e : pd l (normalisedThetaFunction Θ i x) = fun y => exp (normalisingExponent Θ.P Θ.η x y) *
      (fun z => pd l (Θ.θ i) z - (Θ.η *ᵥ x) l * Θ.θ i z) (Θ.P *ᵥ x + y) :=
    funext fun y => partialDeriv_exp_normalisingExponent_mul Θ.P Θ.η x (Θ.θ i) (klein_theta_differentiable Θ i) l y
  rw [e, partialDeriv_exp_normalisingExponent_mul Θ.P Θ.η x _
      ((differentiable_partialDeriv_of_analytic (Θ.an i) l).fun_sub ((klein_theta_differentiable Θ i).const_mul ((Θ.η *ᵥ x) l))) k b,
    partialDeriv_sub_const_mul₂ _ _ (differentiable_partialDeriv_of_analytic (Θ.an i) l) (klein_theta_differentiable Θ i)]

theorem normalisedThetaFunction_apply_zero (Θ : Klein K n g ι Rel) (i : ι) (x : Fin n → ℂ) :
    normalisedThetaFunction Θ i x 0 = exp (-(1 / 2) * ((Θ.η *ᵥ x) ⬝ᵥ (Θ.P *ᵥ x))) * Θ.θ i (Θ.P *ᵥ x) := by
  simp [normalisedThetaFunction, normalisingExponent]

theorem normalisedThetaFunction_quasi_periodic (Θ : Klein K n g ι Rel) (i : ι) (w : Fin n → ℂ) (ε : ℂ)
    (hθ : ∀ z, Θ.θ i (z + Θ.P *ᵥ w)
      = ε * exp ((Θ.η *ᵥ w) ⬝ᵥ (z + (1 / 2 : ℂ) • Θ.P *ᵥ w)) * Θ.θ i z)
    (x : Fin n → ℂ) (b : Fin g → ℂ) :
    normalisedThetaFunction Θ i (x + w) b = ε * exp (Real.pi * I * IntMatrixBilinearForm Θ.E x w) * normalisedThetaFunction Θ i x b := by
  have e1 : Θ.P *ᵥ (x + w) + b = (Θ.P *ᵥ x + b) + Θ.P *ᵥ w := by rw [mulVec_add]; abel
  have e2 := congrArg exp (normalisingExponent_shift Θ x w b)
  rw [exp_add, exp_add] at e2
  simp only [normalisedThetaFunction]
  rw [e1, hθ]
  linear_combination (ε * Θ.θ i (Θ.P *ᵥ x + b)) * e2

theorem integralBilinForm_eight_smul_right (E : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℂ) (l : Fin n → ℤ) :
    IntMatrixBilinearForm E x (zc (8 • l)) = 8 * IntMatrixBilinearForm E x (zc l) := by
  simp only [IntMatrixBilinearForm, zc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

theorem klein_theta_zero_mem₂ [NumberField K] (Θ : Klein K n g ι Rel) (i : ι) : Θ.θ i 0 ∈ K := by
  refine fixed_mem_int K fun σ hσ => ?_
  obtain ⟨U, -, hl, -⟩ := Θ.law σ hσ 1 one_ne_zero
  have h := hl 0 i
  have h0 : rq 1 (0 : Fin n → ℤ) = 0 := by funext j; simp [rq]
  simp only [mulVec_zero, h0] at h
  simpa using h

theorem exists_galois_theta_torsion_eq_mul (Θ : Klein K n g ι Rel) (γ : ℂ ≃ₐ[K] ℂ) (N : ℕ) (U : Matrix (Fin n) (Fin n) ℤ)
    (hl : ∀ m i, γ.toRingEquiv (exp (-(1 / 2) * ((Θ.η *ᵥ rq N m) ⬝ᵥ (Θ.P *ᵥ rq N m)))
        * Θ.θ i (Θ.P *ᵥ rq N m))
      = exp (-(1 / 2) * ((Θ.η *ᵥ rq N (U *ᵥ m)) ⬝ᵥ (Θ.P *ᵥ rq N (U *ᵥ m))))
        * Θ.θ i (Θ.P *ᵥ rq N (U *ᵥ m))) :
    ∀ m, ∃ c : ℂ, ∀ i, γ (Θ.θ i (Θ.P *ᵥ rq N m)) = c * Θ.θ i (Θ.P *ᵥ rq N (U *ᵥ m)) := by
  intro m
  have he : γ (exp (-(1 / 2) * ((Θ.η *ᵥ rq N m) ⬝ᵥ (Θ.P *ᵥ rq N m)))) ≠ 0 :=
    (map_ne_zero γ).mpr (exp_ne_zero _)
  refine ⟨exp (-(1 / 2) * ((Θ.η *ᵥ rq N (U *ᵥ m)) ⬝ᵥ (Θ.P *ᵥ rq N (U *ᵥ m))))
    / γ (exp (-(1 / 2) * ((Θ.η *ᵥ rq N m) ⬝ᵥ (Θ.P *ᵥ rq N m)))), fun i => ?_⟩
  have h1 : γ (exp (-(1 / 2) * ((Θ.η *ᵥ rq N m) ⬝ᵥ (Θ.P *ᵥ rq N m)))
      * Θ.θ i (Θ.P *ᵥ rq N m)) = _ := hl m i
  rw [map_mul] at h1
  rw [div_mul_eq_mul_div, eq_div_iff he]
  linear_combination h1

theorem coe_sum_ite_eq_fibre [DecidableEq ι] (ej : ι → ι) (s : ι) (f : ι → K) :
    ((∑ u, if ej u = s then f u else 0 : K) : ℂ) = ∑ u, if ej u = s then (f u : ℂ) else 0 := by
  rw [IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

theorem hsys_key [DecidableEq ι] (θ : ι → (Fin g → ℂ) → ℂ) (i j p q : ι) (κ : ι → ι → ι → ι → ℂ) (ej : ι → ι)
    (ue : ι → ℂ) (d : ℂ) (hd : d * (θ p 0 * θ q 0) = 1)
    (hev : ∀ u z, θ u (-z) = ue u * θ (ej u) z)
    (h : ∀ z c a, θ i (z + c) * θ j (z - c) * (θ p a * θ q a)
      = ∑ r, ∑ s, ∑ t, ∑ u, κ r s t u * (θ r z * θ s z * (θ t (a + c) * θ u (a - c))))
    (z c : Fin g → ℂ) :
    θ i (z + c) * θ j (z - c) = ∑ r, ∑ s, ∑ t, ∑ w,
      (∑ u, if ej u = w then κ r s t u * ue u * d else 0) * (θ r z * θ s z * (θ t c * θ w c)) := by
  have h0 := h z c 0
  simp only [zero_add, zero_sub, hev] at h0
  calc θ i (z + c) * θ j (z - c) = d * (θ i (z + c) * θ j (z - c) * (θ p 0 * θ q 0)) := by
        linear_combination (-(θ i (z + c) * θ j (z - c))) * hd
    _ = _ := by
      rw [h0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring

theorem analyticAt_mulVec_fst_apply (M : Matrix (Fin g) (Fin n) ℂ) (j : Fin g) (p : (Fin n → ℂ) × (Fin g → ℂ)) :
    AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin g → ℂ) => (M *ᵥ q.1) j) p :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j).comp
    ((Matrix.mulVecLin M).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin g → ℂ)))).analyticAt p

theorem analyticAt_snd_apply₂ (j : Fin g) (p : (Fin n → ℂ) × (Fin g → ℂ)) :
    AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin g → ℂ) => q.2 j) p :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j).comp
    (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin g → ℂ))).analyticAt p

theorem analyticOnNhd_normalisedThetaFunction (Θ : Klein K n g ι Rel) (i : ι) :
    AnalyticOnNhd ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => normalisedThetaFunction Θ i p.1 p.2) Set.univ := by
  intro p _
  have hin : AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin g → ℂ) => Θ.P *ᵥ q.1 + q.2) p :=
    (((Matrix.mulVecLin Θ.P).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin g → ℂ))).analyticAt p).fun_add analyticAt_snd
  have hθ : AnalyticAt ℂ (Θ.θ i ∘ fun q : (Fin n → ℂ) × (Fin g → ℂ) => Θ.P *ᵥ q.1 + q.2) p :=
    AnalyticAt.comp (Θ.an i _ (Set.mem_univ _)) hin
  have h1 : AnalyticAt ℂ
      (fun q : (Fin n → ℂ) × (Fin g → ℂ) => ∑ j, (Θ.η *ᵥ q.1) j * (Θ.P *ᵥ q.1) j) p :=
    Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_mulVec_fst_apply _ j p).fun_mul (analyticAt_mulVec_fst_apply _ j p)
  have h2 : AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin g → ℂ) => ∑ j, (Θ.η *ᵥ q.1) j * q.2 j) p :=
    Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_mulVec_fst_apply _ j p).fun_mul (analyticAt_snd_apply₂ j p)
  have hQ : AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin g → ℂ) => normalisingExponent Θ.P Θ.η q.1 q.2) p :=
    ((analyticAt_const (v := (-(1 / 2) : ℂ))).fun_mul h1).fun_sub h2
  exact hQ.cexp'.fun_mul hθ

end MumfordTateTateForms
