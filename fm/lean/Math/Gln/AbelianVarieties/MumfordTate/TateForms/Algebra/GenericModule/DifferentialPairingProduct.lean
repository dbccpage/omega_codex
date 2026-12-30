import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.GenericModule.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.CauchyEstimate

open Matrix MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU
variable {σ σ' I : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype I] {F G : (σ → ℂ) → ℂ}

def monomialPairingValue (F : (σ → ℂ) → ℂ) (d : σ →₀ ℕ) : ℂ :=
  ((∏ i, (d i).factorial : ℕ) : ℂ) * MvPowerSeries.coeff d (tc F)

theorem differentialPairing_eq_sum (F : (σ → ℂ) → ℂ) (P : MvPolynomial σ ℤ) :
    differentialPairing F P = (AddMonoidAlgebra.coeff P).sum (fun d a => a • monomialPairingValue F d) := by
  rw [sum_def]; rfl

theorem differentialPairing_add_right (F : (σ → ℂ) → ℂ) (P Q : MvPolynomial σ ℤ) :
    differentialPairing F (P + Q) = differentialPairing F P + differentialPairing F Q := by
  rw [differentialPairing_eq_sum, differentialPairing_eq_sum, differentialPairing_eq_sum, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

def differentialPairingHom (F : (σ → ℂ) → ℂ) : MvPolynomial σ ℤ →+ ℂ := AddMonoidHom.mk' (differentialPairing F) (differentialPairing_add_right F)

theorem differentialPairing_sum_right {J : Type} (s : Finset J) (F : (σ → ℂ) → ℂ) (P : J → MvPolynomial σ ℤ) :
    differentialPairing F (∑ j ∈ s, P j) = ∑ j ∈ s, differentialPairing F (P j) := map_sum (differentialPairingHom F) P s

theorem differentialPairing_zsmul_right (F : (σ → ℂ) → ℂ) (n : ℤ) (P : MvPolynomial σ ℤ) : differentialPairing F (n • P) = n * differentialPairing F P := by
  have h := map_zsmul (differentialPairingHom F) n P
  simp only [differentialPairingHom, AddMonoidHom.mk'_apply] at h
  rw [h, zsmul_eq_mul]

theorem differentialPairing_C (F : (σ → ℂ) → ℂ) (a : ℤ) : differentialPairing F (C a) = a * F 0 := by
  unfold differentialPairing
  rw [C_apply, support_monomial]
  split_ifs with ha
  · simp [ha]
  · rw [Finset.sum_singleton, coeff_monomial, if_pos rfl, taylorCoeff_zero₄]
    simp

theorem differentialPairing_mul_X (hF : AnalyticAt ℂ F 0) (P : MvPolynomial σ ℤ) (i : σ) :
    differentialPairing F (P * X i) = differentialPairing (partialDerivAt i F) P := by
  unfold differentialPairing
  rw [support_mul_X, Finset.sum_map]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [addRightEmbedding_apply, coeff_mul_X, coeff_taylorSeries_partialDeriv hF]
  congr 1
  simp only [Nat.cast_prod]
  rw [prod_factorial_add_single]
  ring

theorem differentialPairing_sum_left {J : Type} (s : Finset J) (c : J → ℂ) (H : J → (σ → ℂ) → ℂ)
    (h : ∀ j ∈ s, AnalyticAt ℂ (H j) 0) (P : MvPolynomial σ ℤ) :
    differentialPairing (fun z => ∑ j ∈ s, c j * H j z) P = ∑ j ∈ s, c j * differentialPairing (H j) P := by
  unfold differentialPairing
  simp_rw [taylorCoeff_sum s c H h, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  rw [mul_smul_comm]
  congr 1
  ring

theorem aeval_C_int_mvPolynomial {τ : Type} (φ : σ → MvPolynomial τ ℤ) (a : ℤ) : aeval φ (C a) = C a := by
  rw [eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) a, map_intCast, ← eq_intCast (C : ℤ →+* MvPolynomial τ ℤ) a]

theorem partialDeriv_const_eq_zero₂ (c : ℂ) (i : σ) : partialDerivAt i (fun _ : σ → ℂ => c) = fun _ => 0 := by
  funext z; simp [partialDerivAt]

theorem differentialPairing_congr (h : F =ᶠ[nhds 0] G) : differentialPairing F = differentialPairing G := by
  funext P
  unfold differentialPairing
  rw [taylorSeries_congr₂ h]

theorem differentialPairing_add_left (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) (P : MvPolynomial σ ℤ) : differentialPairing (F + G) P = differentialPairing F P + differentialPairing G P := by
  unfold differentialPairing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show F + G = fun z => F z + G z from rfl, coeff_taylorSeries_add hF hG, mul_add, smul_add]

theorem differentialPairing_const (c : ℂ) (P : MvPolynomial σ ℤ) : differentialPairing (fun _ => c) P = c * constantCoeff P := by
  induction P using MvPolynomial.induction_on generalizing c with
  | C a => rw [differentialPairing_C, constantCoeff_C]; ring
  | add p q hp hq => rw [differentialPairing_add_right, hp, hq, map_add]; push_cast; ring
  | mul_X p i hp => rw [differentialPairing_mul_X analyticAt_const, partialDeriv_const_eq_zero₂, hp]; simp

theorem analyticAt_comp_continuousLinearMap {τ : Type} [Fintype τ] {F : (σ' → ℂ) → ℂ} (A : (τ → ℂ) →L[ℂ] (σ' → ℂ)) {x : τ → ℂ}
    (hF : AnalyticAt ℂ F (A x)) : AnalyticAt ℂ (fun y => F (A y)) x := hF.comp (A.analyticAt x)

theorem eventually_analyticAt_continuousLinearMap {τ : Type} [Fintype τ] {F : (σ' → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0)
    (A : (τ → ℂ) →L[ℂ] (σ' → ℂ)) : ∀ᶠ z in nhds (0 : τ → ℂ), AnalyticAt ℂ F (A z) := by
  have ht : Filter.Tendsto A (nhds 0) (nhds 0) := by simpa using A.continuous.tendsto 0
  exact ht.eventually hF.eventually_analyticAt

theorem partialDeriv_comp_continuousLinearMap {τ : Type} [Fintype τ] [DecidableEq τ] {F : (σ' → ℂ) → ℂ} (A : (τ → ℂ) →L[ℂ] (σ' → ℂ))
    {x : τ → ℂ} (hF : DifferentiableAt ℂ F (A x)) (k : τ) :
    partialDerivAt k (fun y => F (A y)) x = fderiv ℂ F (A x) (A (Pi.single k 1)) := by
  have h : HasFDerivAt (fun y => F (A y)) ((fderiv ℂ F (A x)).comp A) x :=
    hF.hasFDerivAt.comp x A.hasFDerivAt
  simp only [partialDeriv_eq_fderiv_single, h.fderiv, ContinuousLinearMap.comp_apply]

def mulVecCLM (M : Matrix σ' σ ℂ) : (σ → ℂ) →L[ℂ] (σ' → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)

theorem mulVecCLM_apply (M : Matrix σ' σ ℂ) (x : σ → ℂ) : mulVecCLM M x = M *ᵥ x := rfl

theorem analyticAt_comp_mulVec_zero {F : (σ' → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (M : Matrix σ' σ ℂ) :
    AnalyticAt ℂ (fun x : σ → ℂ => F (M *ᵥ x)) 0 := by
  have := analyticAt_comp_continuousLinearMap (mulVecCLM M) (x := 0) (by rw [map_zero]; exact hF)
  simpa only [mulVecCLM_apply] using this

theorem partialDeriv_comp_mulVec_eventuallyEq {F : (σ' → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (L : Matrix σ' σ ℤ) (i : σ) :
    partialDerivAt i (fun x : σ → ℂ => F (L.map ((↑) : ℤ → ℂ) *ᵥ x)) =ᶠ[nhds 0]
      fun x => ∑ s ∈ Finset.univ, ((L s i : ℤ) : ℂ) * partialDerivAt s F (L.map ((↑) : ℤ → ℂ) *ᵥ x) := by
  filter_upwards [eventually_analyticAt_continuousLinearMap hF (mulVecCLM (L.map ((↑) : ℤ → ℂ)))] with z hz
  have h := partialDeriv_comp_continuousLinearMap (mulVecCLM (L.map ((↑) : ℤ → ℂ))) hz.differentiableAt i
  simp only [mulVecCLM_apply] at h
  have hc : (L.map ((↑) : ℤ → ℂ)) *ᵥ (Pi.single i (1 : ℂ) : σ → ℂ)
      = ∑ s, ((L s i : ℤ) : ℂ) • (Pi.single s (1 : ℂ) : σ' → ℂ) := by
    ext t; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h, hc, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul, partialDeriv_eq_fderiv_single]

theorem differentialPairing_comp_mulVec_forall (L : Matrix σ' σ ℤ) (P : MvPolynomial σ ℤ) : ∀ {F : (σ' → ℂ) → ℂ}, AnalyticAt ℂ F 0 →
    differentialPairing (fun x => F (L.map (↑) *ᵥ x)) P = differentialPairing F (aeval (fun i => ∑ s, L s i • (X s : MvPolynomial σ' ℤ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => intro F hF; rw [aeval_C_int_mvPolynomial, differentialPairing_C, differentialPairing_C, Matrix.mulVec_zero]
  | add p q hp hq => intro F hF; rw [differentialPairing_add_right, hp hF, hq hF, map_add, differentialPairing_add_right]
  | mul_X p i hp =>
    intro F hF
    have h2 : ∀ s, differentialPairing (fun x => partialDerivAt s F (L.map ((↑) : ℤ → ℂ) *ᵥ x)) p
        = differentialPairing (partialDerivAt s F) (aeval (fun i => ∑ s, L s i • (X s : MvPolynomial σ' ℤ)) p) :=
      fun s => hp (partialDeriv_analyticAt hF s)
    have hsum := differentialPairing_sum_left Finset.univ (fun s => ((L s i : ℤ) : ℂ))
      (fun s x => partialDerivAt s F (L.map ((↑) : ℤ → ℂ) *ᵥ x)) (fun s _ => analyticAt_comp_mulVec_zero (partialDeriv_analyticAt hF s) _) p
    try simp only at hsum
    rw [differentialPairing_mul_X (analyticAt_comp_mulVec_zero hF _), differentialPairing_congr (partialDeriv_comp_mulVec_eventuallyEq hF L i), hsum]
    simp_rw [h2]
    rw [map_mul, aeval_X, Finset.mul_sum, differentialPairing_sum_right]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_smul_comm, differentialPairing_zsmul_right, differentialPairing_mul_X hF]

theorem differentialPairing_comp_mulVec {F : (σ' → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (L : Matrix σ' σ ℤ) (P : MvPolynomial σ ℤ) :
    differentialPairing (fun x => F (L.map (↑) *ᵥ x)) P = differentialPairing F (aeval (fun i => ∑ s, L s i • (X s : MvPolynomial σ' ℤ)) P) :=
  differentialPairing_comp_mulVec_forall L P hF

def sumProjectionLeft : (σ ⊕ σ → ℂ) →L[ℂ] (σ → ℂ) := ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (Sum.inl s)
def sumProjectionRight : (σ ⊕ σ → ℂ) →L[ℂ] (σ → ℂ) := ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (Sum.inr s)
def functionTensorProduct (F G : (σ → ℂ) → ℂ) : (σ ⊕ σ → ℂ) → ℂ := fun x => F (sumProjectionLeft x) * G (sumProjectionRight x)

theorem functionTensorProduct_zero : functionTensorProduct F G 0 = F 0 * G 0 := by simp [functionTensorProduct]

theorem sumProjectionLeft_single_inl (i : σ) : sumProjectionLeft (Pi.single (Sum.inl i) (1 : ℂ) : σ ⊕ σ → ℂ) = Pi.single i 1 := by
  ext s; simp [sumProjectionLeft, Pi.single_apply]
theorem sumProjectionRight_single_inl (i : σ) : sumProjectionRight (Pi.single (Sum.inl i) (1 : ℂ) : σ ⊕ σ → ℂ) = 0 := by
  ext s; simp [sumProjectionRight, Pi.single_apply]
theorem sumProjectionLeft_single_inr (i : σ) : sumProjectionLeft (Pi.single (Sum.inr i) (1 : ℂ) : σ ⊕ σ → ℂ) = 0 := by
  ext s; simp [sumProjectionLeft, Pi.single_apply]
theorem sumProjectionRight_single_inr (i : σ) : sumProjectionRight (Pi.single (Sum.inr i) (1 : ℂ) : σ ⊕ σ → ℂ) = Pi.single i 1 := by
  ext s; simp [sumProjectionRight, Pi.single_apply]

theorem analyticAt_functionTensorProduct (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) : AnalyticAt ℂ (functionTensorProduct F G) 0 :=
  (analyticAt_comp_continuousLinearMap sumProjectionLeft (x := 0) (by rw [map_zero]; exact hF)).mul
    (analyticAt_comp_continuousLinearMap sumProjectionRight (x := 0) (by rw [map_zero]; exact hG))

theorem partialDeriv_inl_functionTensorProduct (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) (i : σ) :
    partialDerivAt (Sum.inl i) (functionTensorProduct F G) =ᶠ[nhds 0] functionTensorProduct (partialDerivAt i F) G := by
  have hA := analyticAt_comp_continuousLinearMap sumProjectionLeft (x := 0) (F := F) (by rw [map_zero]; exact hF)
  have hB := analyticAt_comp_continuousLinearMap sumProjectionRight (x := 0) (F := G) (by rw [map_zero]; exact hG)
  filter_upwards [partialDeriv_mul_eventuallyEq hA hB (Sum.inl i), eventually_analyticAt_continuousLinearMap hF sumProjectionLeft, eventually_analyticAt_continuousLinearMap hG sumProjectionRight]
    with z hz h1 h2
  rw [show functionTensorProduct F G = fun z => F (sumProjectionLeft z) * G (sumProjectionRight z) from rfl, hz,
    partialDeriv_comp_continuousLinearMap sumProjectionLeft h1.differentiableAt, partialDeriv_comp_continuousLinearMap sumProjectionRight h2.differentiableAt,
    sumProjectionLeft_single_inl, sumProjectionRight_single_inl]
  simp [functionTensorProduct, partialDeriv_eq_fderiv_single]

theorem partialDeriv_inr_functionTensorProduct (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) (j : σ) :
    partialDerivAt (Sum.inr j) (functionTensorProduct F G) =ᶠ[nhds 0] functionTensorProduct F (partialDerivAt j G) := by
  have hA := analyticAt_comp_continuousLinearMap sumProjectionLeft (x := 0) (F := F) (by rw [map_zero]; exact hF)
  have hB := analyticAt_comp_continuousLinearMap sumProjectionRight (x := 0) (F := G) (by rw [map_zero]; exact hG)
  filter_upwards [partialDeriv_mul_eventuallyEq hA hB (Sum.inr j), eventually_analyticAt_continuousLinearMap hF sumProjectionLeft, eventually_analyticAt_continuousLinearMap hG sumProjectionRight]
    with z hz h1 h2
  rw [show functionTensorProduct F G = fun z => F (sumProjectionLeft z) * G (sumProjectionRight z) from rfl, hz,
    partialDeriv_comp_continuousLinearMap sumProjectionLeft h1.differentiableAt, partialDeriv_comp_continuousLinearMap sumProjectionRight h2.differentiableAt,
    sumProjectionLeft_single_inr, sumProjectionRight_single_inr]
  simp [functionTensorProduct, partialDeriv_eq_fderiv_single]

theorem differentialPairing_mul_leibniz (P : MvPolynomial σ ℤ) : ∀ {F G : (σ → ℂ) → ℂ}, AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
    differentialPairing (F * G) P = differentialPairing (functionTensorProduct F G) (aeval (fun i => (X (.inl i) + X (.inr i) : MvPolynomial (σ ⊕ σ) ℤ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => intro F G hF hG; rw [aeval_C_int_mvPolynomial, differentialPairing_C, differentialPairing_C, functionTensorProduct_zero, Pi.mul_apply]
  | add p q hp hq => intro F G hF hG; rw [differentialPairing_add_right, hp hF hG, hq hF hG, map_add, differentialPairing_add_right]
  | mul_X p i hp =>
    intro F G hF hG
    have hT := analyticAt_functionTensorProduct hF hG
    rw [differentialPairing_mul_X (hF.mul hG)]
    show differentialPairing (partialDerivAt i (fun z => F z * G z)) p = _
    rw [differentialPairing_congr (partialDeriv_mul_eventuallyEq hF hG i),
      show (fun z => partialDerivAt i F z * G z + F z * partialDerivAt i G z) = (partialDerivAt i F * G) + (F * partialDerivAt i G) from rfl,
      differentialPairing_add_left ((partialDeriv_analyticAt hF i).mul hG) (hF.mul (partialDeriv_analyticAt hG i)),
      hp (partialDeriv_analyticAt hF i) hG, hp hF (partialDeriv_analyticAt hG i),
      map_mul, aeval_X, mul_add, differentialPairing_add_right, differentialPairing_mul_X hT, differentialPairing_mul_X hT,
      differentialPairing_congr (partialDeriv_inl_functionTensorProduct hF hG i), differentialPairing_congr (partialDeriv_inr_functionTensorProduct hF hG i)]

theorem differentialPairing_tensor_rename_inl (hG : AnalyticAt ℂ G 0) (P : MvPolynomial σ ℤ) : ∀ {F : (σ → ℂ) → ℂ}, AnalyticAt ℂ F 0 →
    differentialPairing (functionTensorProduct F G) (rename Sum.inl P) = differentialPairing F P * G 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => intro F hF; rw [rename_C, differentialPairing_C, differentialPairing_C, functionTensorProduct_zero, mul_assoc]
  | add p q hp hq => intro F hF; rw [map_add, differentialPairing_add_right, differentialPairing_add_right, hp hF, hq hF, add_mul]
  | mul_X p i hp =>
    intro F hF
    rw [map_mul, rename_X, differentialPairing_mul_X (analyticAt_functionTensorProduct hF hG), differentialPairing_congr (partialDeriv_inl_functionTensorProduct hF hG i),
      hp (partialDeriv_analyticAt hF i), differentialPairing_mul_X hF]

theorem differentialPairing_tensor_rename_mul_rename (Q : MvPolynomial σ ℤ) : ∀ {F G : (σ → ℂ) → ℂ}, AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
    ∀ P : MvPolynomial σ ℤ, differentialPairing (functionTensorProduct F G) (rename Sum.inl P * rename Sum.inr Q) = differentialPairing F P * differentialPairing G Q := by
  induction Q using MvPolynomial.induction_on with
  | C b =>
    intro F G hF hG P
    rw [rename_C, mul_comm _ (C b), C_mul', differentialPairing_zsmul_right, differentialPairing_tensor_rename_inl hG P hF, differentialPairing_C]
    ring
  | add p q hp hq =>
    intro F G hF hG P
    rw [map_add, mul_add, differentialPairing_add_right, hp hF hG, hq hF hG, differentialPairing_add_right, mul_add]
  | mul_X q j hq =>
    intro F G hF hG P
    rw [map_mul, rename_X, ← mul_assoc, differentialPairing_mul_X (analyticAt_functionTensorProduct hF hG), differentialPairing_congr (partialDeriv_inr_functionTensorProduct hF hG j),
      hq hF (partialDeriv_analyticAt hG j), differentialPairing_mul_X hG]

theorem map_differentialPairing_mul (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) (T : Matrix I I (MvPolynomial σ ℤ))
    (h : T.map (aeval fun i => (X (.inl i) + X (.inr i) : MvPolynomial (σ ⊕ σ) ℤ)) = T.map (rename .inl) * T.map (rename .inr)) :
    T.map (differentialPairing (F * G)) = T.map (differentialPairing F) * T.map (differentialPairing G) := by
  ext a b
  have hab := congrFun (congrFun h a) b
  simp only [Matrix.map_apply, Matrix.mul_apply] at hab ⊢
  rw [differentialPairing_mul_leibniz _ hF hG, hab, differentialPairing_sum_right]
  exact Finset.sum_congr rfl fun c _ => differentialPairing_tensor_rename_mul_rename _ hF hG _

end MumfordTateTateForms.LU
