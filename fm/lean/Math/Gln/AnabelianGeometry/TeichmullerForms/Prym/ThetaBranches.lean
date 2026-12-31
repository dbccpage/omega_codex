import Gln.AnabelianGeometry.TeichmullerForms.Prym.Isogenies
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.E8TensorConstruction
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Uniqueness
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Immersion
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Analytic
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Lefschetz

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.ThetaBranches
open Siegel Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]}

theorem act_act_inv (hu : IsUnit u) (y) : act u (act u⁻¹ y) = y := by
  rw [← Theta.act_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det u).1 hu)]
  change PadicInt.Coe.ringHom.mapMatrix 1 *ᵥ y = y
  rw [map_one, one_mulVec]

theorem isMarking_of_isThetaNull {ψ : ℚ_[p] → ℂ} {τ : Matrix n n ℂ} {κ : ℂ} (hτ : τ ∈ upperHalfSpace n) (hu : IsUnit u)
    (hκ : κ ≠ 0) (h : IsThetaNull ψ fun y => κ * theta τ (act u y)) : IsMarking ψ u := by
  obtain ⟨τ₀, u₀, hτ₀, ⟨ν, hν, hψ⟩, κ₀, h⟩ := h
  have hw : IsUnit (PadicInt.Coe.ringHom.mapMatrix (u * u₀⁻¹)) := (hu.mul hν.inv.isUnit).map _
  obtain ⟨γ, hγ, e, -⟩ := uniqueness p n τ₀ hτ₀ τ hτ (PadicInt.Coe.ringHom.mapMatrix (u * u₀⁻¹)) (κ₀ / κ)
    ((isUnit_iff_isUnit_det _).1 hw).ne_zero fun y => by
      have := h (act u₀⁻¹ y)
      rw [act_act_inv hν.isUnit, ← Theta.act_mul] at this
      rw [div_mul_eq_mul_div, ← this, mul_div_cancel_left₀ _ hκ]
      rfl
  have e' : γ.map (Int.castRingHom ℤ_[p]) = u * u₀⁻¹ :=
    Matrix.ext fun i j => PadicInt.ext ((PadicInt.coe_intCast _).trans (congrFun₂ e i j).symm)
  have := (hγ.map (Int.castRingHom ℤ_[p])).mul hν
  rw [e', map_one, one_mul, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 hν.isUnit)] at this
  exact ⟨ν, this, hψ⟩

omit [DecidableEq n] in
variable (p n) in
theorem countable_range_theta : (Set.range fun (y : n ⊕ n → ℚ_[p]) (τ : Matrix n n ℂ) => theta τ y).Countable := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense (n ⊕ n → ℚ_[p])
  refine (hD.image fun y (τ : Matrix n n ℂ) => theta τ y).mono (Set.range_subset_iff.2 fun y => ?_)
  have ho : IsOpen {z : n ⊕ n → ℚ_[p] | ‖z - y‖ < 1 ∧ ‖(pairing y (z - y) + splitForm (z - y)) / 2‖ < 1} :=
    (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by unfold pairing splitForm; fun_prop) continuous_const)
  obtain ⟨z, hz, h₁, h₂⟩ := hd.exists_mem_open ho ⟨y, by simp [pairing, splitForm]⟩
  refine ⟨z, hz, funext fun τ => ?_⟩
  have := theta_add_integral τ y h₁.le
  rwa [stdChar_eq_one_iff.2 h₂.le, one_mul, add_sub_cancel] at this

theorem exists_e8Theta_ne_zero {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n) (hu : IsUnit u) :
    ∃ y, ‖y‖ ≤ p ∧ e8Theta τ u y ≠ 0 := by
  obtain ⟨y, hy, h⟩ := Theta.exists_theta_ne_zero p (e8Period_mem hτ)
  exact ⟨act (e8Matrix u)⁻¹ y, (Theta.norm_act_le _ _).trans hy, by rwa [e8Theta, act_act_inv (hu.map e8Matrix)]⟩

theorem isUnit_of_pairing {ν : ℤ_[p]ˣ} (h : ∀ y z, pairing (u *ᵥ y) (u *ᵥ z) = ν * pairing y z) : IsUnit u := by
  let J : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p] := Matrix.J n ℤ_[p]
  have hJ (y z : n ⊕ n → ℤ_[p]) : y ⬝ᵥ J *ᵥ z = -pairing y z := by
    simp [J, Matrix.J, pairing, fromBlocks_mulVec, dotProduct, neg_mulVec, neg_add_eq_sub]
  have e : uᵀ * (J * u) = (ν : ℤ_[p]) • J := by
    have this (y z : n ⊕ n → ℤ_[p]) : y ⬝ᵥ (uᵀ * (J * u)) *ᵥ z = ν * (y ⬝ᵥ J *ᵥ z) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, hJ, hJ, h, mul_neg]
    refine Matrix.ext fun i j => ?_
    simpa using this (Pi.single i 1) (Pi.single j 1)
  have : IsUnit (uᵀ * (J * u)).det := by
    rw [e, det_smul]
    exact (ν.isUnit.pow _).mul (isUnit_det_J n _)
  rw [det_mul, det_transpose] at this
  exact (isUnit_iff_isUnit_det u).2 (isUnit_of_mul_isUnit_left this)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {τ : E → Matrix n n ℂ} {z v : E} {c : ℕ}
  {γ : Matrix (n ⊕ n) (n ⊕ n) ℤ}

theorem analyticAt_det (h : ∀ i j, AnalyticAt ℂ (τ · i j) z) : AnalyticAt ℂ (fun z => (τ z).det) z := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem analyticAt_inv (h : ∀ i j, AnalyticAt ℂ (τ · i j) z) (h0 : (τ z).det ≠ 0) (i j) :
    AnalyticAt ℂ (fun z => (τ z)⁻¹ i j) z := by
  simp only [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, adjugate_apply]
  refine ((analyticAt_det h).inv h0).mul (analyticAt_det fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticAt_const, h a b]

omit [DecidableEq n] in
theorem analyticAt_mul {τ' : E → Matrix n n ℂ} (h : ∀ i j, AnalyticAt ℂ (τ · i j) z)
    (h' : ∀ i j, AnalyticAt ℂ (τ' · i j) z) (i j) : AnalyticAt ℂ (fun z => (τ z * τ' z) i j) z :=
  Finset.analyticAt_fun_sum _ fun l _ => (h i l).mul (h' l j)

theorem analyticAt_moebius (h : ∀ i j, AnalyticAt ℂ (τ · i j) z) (hτ : τ z ∈ upperHalfSpace n)
    (hγ : HasMultiplier c γ) (hc : 0 < c) (i j) : AnalyticAt ℂ (fun z => moebius γ (τ z) i j) z := by
  have affine (A B : Matrix n n ℂ) (i j) : AnalyticAt ℂ (fun z => (A * τ z + B) i j) z :=
    (analyticAt_mul (τ := fun _ => A) (fun _ _ => analyticAt_const) h i j).add analyticAt_const
  exact analyticAt_mul (affine _ _) (analyticAt_inv (τ := fun z => denom γ (τ z)) (affine _ _)
    (hγ.moebius_mem hc hτ).1.ne_zero) i j

theorem analyticAt_e8Theta [FiniteDimensional ℂ E] (h : ∀ i j, AnalyticAt ℂ (τ · i j) z) (hτ : τ z ∈ upperHalfSpace n)
    (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (y) : AnalyticAt ℂ (fun z => e8Theta (τ z) u y) z := by
  have h' (i j) : AnalyticAt ℂ (fun z => e8Period (τ z) i j) z := (h i.1 j.1).mul analyticAt_const
  exact Theta.analyticAt_theta h' (Theta.isPositive_of_posDef (e8Period_mem hτ).2) _

theorem eq_zero_of_hasDerivAt_e8Theta {τ : ℂ → Matrix n n ℂ} {Δ : Matrix n n ℂ}
    (h : ∀ i j, HasDerivAt (τ · i j) (Δ i j) 0) (hτ : ∀ᶠ s in 𝓝 0, τ s ∈ upperHalfSpace n) (hu : IsUnit u) {y'}
    (hy' : e8Theta (τ 0) u y' ≠ 0)
    (h0 : ∀ y, HasDerivAt (fun s => e8Theta (τ s) u y / e8Theta (τ s) u y') 0 0) : Δ = 0 := by
  have hΔ : Δ.IsSymm := IsSymm.ext fun i j =>
    (h j i).unique ((h i j).congr_of_eventuallyEq (hτ.mono fun s hs => hs.1.apply i j))
  let f (y) (m : n → n → ℂ) : ℂ := e8Theta (of m) u y
  have hf (y) : DifferentiableAt ℂ (f y) fun i j => τ 0 i j :=
    (analyticAt_e8Theta (τ := fun m : n → n → ℂ => of m) (z := fun i j => τ 0 i j)
      (fun i j => ((ContinuousLinearMap.proj j : (n → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.proj i : (n → n → ℂ) →L[ℂ] n → ℂ)).analyticAt _) hτ.self_of_nhds u y).differentiableAt
  let d (y) := fderiv ℂ (f y) (fun i j => τ 0 i j) fun i j => Δ i j
  have chain {σ : ℂ → Matrix n n ℂ} (e : τ 0 = σ 0) (h : ∀ i j, HasDerivAt (σ · i j) (Δ i j) 0) (y) :
      HasDerivAt (fun s => e8Theta (σ s) u y) (d y) 0 :=
    (hf y).hasFDerivAt.comp_hasDerivAt_of_eq (f := fun s i j => σ s i j) 0
      (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 (h i)) (by rw [e])
  refine e8Theta_immersive (s := d y' / e8Theta (τ 0) u y') (immersion p _) hτ.self_of_nhds hu hΔ fun y => ?_
  rw [(chain (σ := fun s => τ 0 + s • Δ) (by simp) (fun i j => (hasDerivAt_mul_const _).const_add _) y).deriv]
  have := ((chain rfl h y).fun_div (chain rfl h y') hy').unique (h0 y)
  field_simp at this ⊢
  linear_combination this

theorem eq_zero_of_hasDerivAt_moebius {τ : ℂ → Matrix n n ℂ} {Δ : Matrix n n ℂ}
    (h : ∀ i j, HasDerivAt (τ · i j) (Δ i j) 0) (hτ : ∀ᶠ s in 𝓝 0, τ s ∈ upperHalfSpace n)
    (hγ : HasMultiplier c γ) (hc : 0 < c) (h0 : ∀ i j, HasDerivAt (fun s => moebius γ (τ s) i j) 0 0) : Δ = 0 := by
  let M (s : ℂ) : Matrix n n ℂ := (c : ℂ) • (denom γ (τ s))⁻¹ᵀ
  have hM : IsUnit (M 0) := by
    rw [isUnit_iff_isUnit_det, det_smul, det_transpose]
    exact ((Nat.cast_ne_zero.2 hc.ne').isUnit.pow _).mul
      (isUnit_nonsing_inv_det _ (hγ.moebius_mem hc hτ.self_of_nhds).1)
  have key (y i) : HasDerivAt (fun s => (M s *ᵥ periodVector (τ s) y) i) 0 0 := by
    have : HasDerivAt (fun s => periodVector (moebius γ (τ s)) (γ *ᵥ y) i) _ 0 :=
      (HasDerivAt.fun_sum (u := .univ) fun j _ => (h0 i j).mul_const (((γ *ᵥ y) (.inr j) : ℤ) : ℂ)).const_sub _
    simp only [zero_mul, Finset.sum_const_zero, neg_zero] at this
    exact this.congr_of_eventuallyEq (hτ.mono fun s hs => (congrFun ((hγ.moebius_mem hc hs).2.2 y) i).symm)
  clear_value M
  have h₁ (i j) : HasDerivAt (M · i j) 0 0 := by
    simpa [periodVector, mulVec, dotProduct, Pi.single_apply] using key (Pi.single (.inl j) 1) i
  refine hM.mul_right_eq_zero.1 (Matrix.ext fun i j => ?_)
  have h₂ : HasDerivAt (fun s => ∑ l, M s i l * τ s l j) 0 0 := by
    simpa [periodVector, mulVec, dotProduct, Pi.single_apply] using (key (Pi.single (.inr j) 1) i).fun_neg
  simpa [mul_apply] using (HasDerivAt.fun_sum (u := .univ) fun l _ => (h₁ i l).fun_mul (h l j)).unique h₂

theorem fderiv_eq_zero [FiniteDimensional ℂ E] (h : ∀ i j, AnalyticAt ℂ (τ · i j) z)
    (hτ : ∀ᶠ ζ in 𝓝 z, τ ζ ∈ upperHalfSpace n) (hγ : HasMultiplier c γ) (hc : 0 < c) (hu : IsUnit u) {y'}
    (hy' : e8Theta (moebius γ (τ z)) u y' ≠ 0)
    (h0 : ∀ y, fderiv ℂ (fun ζ => e8Theta (moebius γ (τ ζ)) u y / e8Theta (moebius γ (τ ζ)) u y') z v = 0) (i j) :
    fderiv ℂ (τ · i j) z v = 0 := by
  have line {f : E → ℂ} (hf : AnalyticAt ℂ f z) : HasDerivAt (fun s : ℂ => f (z + s • v)) (fderiv ℂ f z v) 0 :=
    hf.differentiableAt.hasFDerivAt.hasLineDerivAt v
  have hl : ∀ᶠ s : ℂ in 𝓝 0, τ (z + s • v) ∈ upperHalfSpace n :=
    (Continuous.tendsto' (f := fun s : ℂ => z + s • v) (by fun_prop) 0 z (by simp)).eventually hτ
  have hm := analyticAt_moebius h hτ.self_of_nhds hγ hc
  have hΘ := analyticAt_e8Theta hm (hγ.moebius_mem hc hτ.self_of_nhds).2.1 u
  have e := eq_zero_of_hasDerivAt_e8Theta (τ := fun s => moebius γ (τ (z + s • v))) (y' := y')
    (Δ := of fun i j => fderiv ℂ (fun ζ => moebius γ (τ ζ) i j) z v) (fun i j => line (hm i j))
    (hl.mono fun s hs => (hγ.moebius_mem hc hs).2.1) hu (by simpa using hy')
    fun y => (line ((hΘ y).fun_div (hΘ y') hy')).congr_deriv (h0 y)
  exact congrFun₂ (eq_zero_of_hasDerivAt_moebius (Δ := of fun i j => fderiv ℂ (τ · i j) z v)
    (fun i j => line (h i j)) hl hγ hc fun i j => (line (hm i j)).congr_deriv (congrFun₂ e i j)) i j

end MainClauses.AnabelianReciprocity.Forms.Prym.ThetaBranches
