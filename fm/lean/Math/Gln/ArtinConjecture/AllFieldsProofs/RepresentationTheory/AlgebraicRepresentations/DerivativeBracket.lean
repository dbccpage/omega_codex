import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.DerivativeDefs
set_option autoImplicit false
noncomputable section
open Filter Topology

namespace ArtinAllFieldsLemmas.DerivativeBracket
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosD

variable {n d : ℕ}

def derivativeLinearMap (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun A := ∑ p, ∑ q, A p q • derivElementaryMatrix ξ p q
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem derivativeLinearMap_single (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (a b : Fin n) :
    derivativeLinearMap ξ (Matrix.single a b 1) = derivElementaryMatrix ξ a b := by
  change ∑ p, ∑ q, Matrix.single a b (1 : ℂ) p q • derivElementaryMatrix ξ p q = _
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b]
  · simp
  · intro q hq
    simp [Matrix.single, hq.symm]
  · intro p hp
    simp [Matrix.single, hp.symm]

theorem gE_val (k l : Fin n) :
    ∀ᶠ s in 𝓝 (0 : ℂ), ((gE k l s : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      1 + s • Matrix.single k l (1 : ℂ) := by
  have hc : Continuous fun s : ℂ => (1 + s • Matrix.single k l (1 : ℂ)).det := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne (show (1 + (0:ℂ) • Matrix.single k l (1 : ℂ)).det ≠ 0 by simp)]
    with s hs
  have hu : IsUnit (1 + s • Matrix.single k l (1 : ℂ)).det := isUnit_iff_ne_zero.2 hs
  simp only [gE, dif_pos hu]
  rfl

theorem gE_zero (k l : Fin n) : gE k l 0 = 1 := by
  apply Units.ext
  rw [(gE_val k l).self_of_nhds]
  simp

theorem diff_eval {σ : Type} (P : MvPolynomial σ ℂ) (v : ℂ → σ → ℂ)
    (hv : ∀ i, DifferentiableAt ℂ (fun s => v s i) 0) :
    DifferentiableAt ℂ (fun s => MvPolynomial.eval (v s) P) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hv i)

theorem xi_deriv (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (lam : Fin n → ℤ) (hw : DefiniteUnitaryGroup.IsHighestWeightRep lam ξ) (k l : Fin n)
    (r c : Fin d) : HasDerivAt (fun s : ℂ => ξ (gE k l s) r c) (derivElementaryMatrix ξ k l r c) 0 := by
  obtain ⟨⟨N, P, hP⟩, -, -⟩ := hw
  let M : ℂ → Matrix (Fin n) (Fin n) ℂ := fun s => 1 + s • Matrix.single k l (1 : ℂ)
  have hM : ∀ i j, DifferentiableAt ℂ (fun s => M s i j) 0 := fun i j => by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hev := diff_eval (P r c) (fun s q => M s q.1 q.2) (fun q => hM q.1 q.2)
  have hdet : DifferentiableAt ℂ (fun s => (M s).det) 0 := by
    simp only [Matrix.det_apply']
    fun_prop
  have h0 : (M 0).det ^ N ≠ 0 := by simp [M]
  have hd : DifferentiableAt ℂ
      (fun s => MvPolynomial.eval (fun q => M s q.1 q.2) (P r c) / (M s).det ^ N) 0 :=
    hev.div (hdet.pow N) h0
  have he : (fun s : ℂ => ξ (gE k l s) r c) =ᶠ[𝓝 0]
      (fun s => MvPolynomial.eval (fun q => M s q.1 q.2) (P r c) / (M s).det ^ N) := by
    filter_upwards [gE_val k l, hdet.continuousAt.eventually_ne (show (M 0).det ≠ 0 by simp [M])] with s hs hs0
    have := hP (gE k l s) r c
    rw [hs] at this
    rw [eq_div_iff (pow_ne_zero _ hs0)]
    exact this
  exact (hd.congr_of_eventuallyEq he).hasDerivAt

theorem bracket (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (lam : Fin n → ℤ) (hw : DefiniteUnitaryGroup.IsHighestWeightRep lam ξ)
    (h : ∀ (g : GL (Fin n) ℂ) (k l : Fin n),
      ξ g * derivElementaryMatrix ξ k l * ξ g⁻¹ = ∑ p, ∑ q, cjE g k l p q • derivElementaryMatrix ξ p q) (k l m p : Fin n) :
    derivElementaryMatrix ξ k l * derivElementaryMatrix ξ m p - derivElementaryMatrix ξ m p * derivElementaryMatrix ξ k l =
      (if l = m then derivElementaryMatrix ξ k p else 0) - (if p = k then derivElementaryMatrix ξ m l else 0) := by
  set X := Matrix.single k l (1 : ℂ) with hX
  set e := Matrix.single m p (1 : ℂ) with he
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, e * e = δ • e := by
    by_cases hmp : p = m
    · exact ⟨1, by subst hmp; simp [he]⟩
    · exact ⟨0, by simp [he, Matrix.single_mul_single_of_ne, hmp]⟩
  let c : ℂ → ℂ := fun s => s / (1 + s * δ)
  have hc : HasDerivAt c 1 0 := by
    have := (hasDerivAt_id (0 : ℂ)).div (((hasDerivAt_id (0 : ℂ)).mul_const δ).const_add 1) (by simp)
    simpa [c] using! this
  have hc1 : ContinuousAt (fun s : ℂ => 1 + s * δ) 0 := by fun_prop
  have hval : ∀ᶠ s in 𝓝 (0 : ℂ), cjE (gE m p s) k l =
      X + s • (e * X) - c s • (X * e) - (s * c s) • (e * X * e) := by
    filter_upwards [gE_val m p, hc1.eventually_ne (by simp : (1 : ℂ) + 0 * δ ≠ 0)] with s hs hs0
    have hi : (((gE m p s)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 - c s • e := by
      rw [Matrix.coe_units_inv]
      apply Matrix.inv_eq_right_inv
      rw [hs, ← he]
      have h1 : c s * (1 + s * δ) = s := div_mul_cancel₀ s hs0
      generalize c s = a at h1 ⊢
      simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hδ]
      match_scalars <;> grind
    simp only [cjE, hs, hi, ← he, ← hX, mul_sub, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_add, mul_assoc]
    match_scalars <;> ring
  ext r j
  set B := derivativeLinearMap ξ (e * X) with hB
  set C := derivativeLinearMap ξ (X * e) with hC
  set E := derivativeLinearMap ξ (e * X * e) with hE
  set D := derivElementaryMatrix ξ k l with hD
  have hXD : derivativeLinearMap ξ X = D := derivativeLinearMap_single ξ k l
  have heq : (fun s => ∑ t, ξ (gE m p s) r t * D t j) =ᶠ[𝓝 (0 : ℂ)]
      fun s => ∑ t, (D r t + s * B r t - c s * C r t - s * c s * E r t) * ξ (gE m p s) t j := by
    filter_upwards [hval] with s hs
    set g := gE m p s with hg
    have h1 : ξ g * D = derivativeLinearMap ξ (cjE g k l) * ξ g := by
      rw [show derivativeLinearMap ξ (cjE g k l) = ξ g * D * ξ g⁻¹ from (h g k l).symm, mul_assoc,
        ← map_mul, inv_mul_cancel, map_one, mul_one]
    rw [hs, map_sub, map_sub, map_add, map_smul, map_smul, map_smul, hXD] at h1
    have := congrFun (congrFun h1 r) j
    simpa [Matrix.mul_apply] using! this
  have hl : HasDerivAt (fun s => ∑ t, ξ (gE m p s) r t * D t j) (∑ t, derivElementaryMatrix ξ m p r t * D t j) 0 :=
    HasDerivAt.fun_sum fun t _ => (xi_deriv ξ lam hw m p r t).mul_const _
  have hr : HasDerivAt (fun s => ∑ t, (D r t + s * B r t - c s * C r t - s * c s * E r t) * ξ (gE m p s) t j)
      (∑ t, ((B r t - C r t) * (1 : Matrix (Fin d) (Fin d) ℂ) t j + D r t * derivElementaryMatrix ξ m p t j)) 0 := by
    refine HasDerivAt.fun_sum fun t _ => ?_
    have hs := hasDerivAt_id (0 : ℂ)
    have := ((((hs.mul_const (B r t)).const_add (D r t)).sub (hc.mul_const (C r t))).sub
      ((hs.mul hc).mul_const (E r t))).mul (xi_deriv ξ lam hw m p t j)
    simpa [c, gE_zero] using! this
  have hu := hl.unique (hr.congr_of_eventuallyEq heq)
  rw [Finset.sum_add_distrib, ← Matrix.mul_apply, ← Matrix.mul_apply] at hu
  have h2 : ∑ t, (B r t - C r t) * (1 : Matrix (Fin d) (Fin d) ℂ) t j = B r j - C r j := by
    simp [Matrix.one_apply]
  rw [h2] at hu
  have hB' : B = if p = k then derivElementaryMatrix ξ m l else 0 := by
    by_cases hpk : p = k
    · subst hpk; simp [hB, he, hX, derivativeLinearMap_single]
    · simp [hB, he, hX, Matrix.single_mul_single_of_ne, hpk]
  have hC' : C = if l = m then derivElementaryMatrix ξ k p else 0 := by
    by_cases hlm : l = m
    · subst hlm; simp [hC, he, hX, derivativeLinearMap_single]
    · simp [hC, he, hX, Matrix.single_mul_single_of_ne, hlm]
  rw [← hB', ← hC', Matrix.sub_apply, Matrix.sub_apply]
  linear_combination -hu

end ArtinAllFieldsLemmas.DerivativeBracket

theorem ArtinAllFieldsProofs.P3_11.derGl_holds : ArtinAllFieldsProofs.P3_11.DerGl := by
  unfold ArtinAllFieldsProofs.P3_11.DerGl
  intro n d ξ lam hw h k l m p
  have := congrArg Matrix.toLin' (ArtinAllFieldsLemmas.DerivativeBracket.bracket ξ lam hw h k l m p)
  rw [map_sub, map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul, apply_ite Matrix.toLin',
    apply_ite Matrix.toLin', map_zero] at this
  exact this
