import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Series

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Half
open Matrix Siegel Series
open scoped Kronecker

theorem hasSum_mul {X Y : Type*} {f : X → ℂ} {g : Y → ℂ} {a b : ℂ} (hf : HasSum f a)
    (hg : HasSum g b) : HasSum (fun x : X × Y => f x.1 * g x.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

theorem hasSum_fin_prod {X : Type*} {k : ℕ} (f : Fin k → X → ℂ) (a : Fin k → ℂ)
    (h : ∀ i, HasSum (f i) (a i)) : HasSum (fun x : Fin k → X => ∏ i, f i (x i)) (∏ i, a i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := hasSum_mul (h 0) (ih (fun i => f i.succ) (fun i => a i.succ) fun i => h i.succ)
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => X).hasSum_iff, Fin.prod_univ_succ]
    refine this.congr_fun fun x => ?_
    simp [Fin.prod_univ_succ]

theorem hasSum_pi_prod {X : Type*} {ι : Type} [Fintype ι] {f : ι → X → ℂ} {a : ι → ℂ}
    (h : ∀ i, HasSum (f i) (a i)) : HasSum (fun x : ι → X => ∏ i, f i (x i)) (∏ i, a i) := by
  have σ := (Fintype.equivFin ι).symm
  have := hasSum_fin_prod (fun i => f (σ i)) (fun i => a (σ i)) fun i => h (σ i)
  rw [← (σ.arrowCongr (.refl X)).hasSum_iff, ← σ.prod_comp]
  refine this.congr_fun fun x => ?_
  rw [Function.comp_apply, ← σ.prod_comp]
  simp

theorem e_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  simp only [e, Finset.mul_sum, Complex.exp_sum]

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {τ : Matrix n n ℂ}

theorem stdChar_isUnramified : IsUnramifiedChar (stdChar p) := ⟨1, by simp⟩

omit [DecidableEq n] in
theorem hasSum_theta_awayInt (hτ : τ ∈ upperHalfSpace n) (y : n ⊕ n → ℚ_[p]) :
    HasSum (fun v : n → awayInt p => weight τ v *
      if ∀ i, ‖((v i : ℚ) : ℚ_[p]) + y (.inr i)‖ ≤ 1 then
        stdChar p (∑ i, (((v i : ℚ) : ℚ_[p]) + y (.inr i) / 2) * y (.inl i)) else 0) (theta τ y) := by
  rw [stdChar_isUnramified.eq_withChar (theta τ) y]
  refine ((hasSum_withChar stdChar_isUnramified hτ _ _).mul_left _).congr_fun fun v => ?_
  rw [mul_left_comm, testFunction, mul_ite_zero _ (stdChar p _), ← AddChar.map_add_eq_mul]
  simp only [sub_neg_eq_add, splitForm, dotProduct, Finset.sum_div, ← Finset.sum_add_distrib]
  congr 4 with i
  ring

variable (r : Type) [Fintype r] [DecidableEq r]

omit [DecidableEq n] in
theorem kronecker_one_mem (hτ : τ ∈ upperHalfSpace n) : τ ⊗ₖ (1 : Matrix r r ℂ) ∈ upperHalfSpace _ := by
  refine ⟨by rw [Matrix.IsSymm, ← kroneckerMap_transpose, hτ.1.eq, transpose_one], ?_⟩
  convert hτ.2.kronecker (PosDef.one (n := r))
  ext i j
  by_cases h : i.2 = j.2 <;> simp [one_apply, h]

omit [DecidableEq n] in
theorem power_theta (hτ : τ ∈ upperHalfSpace n) (y : n × r ⊕ n × r → ℚ_[p]) :
    power r (theta τ) y = theta (τ ⊗ₖ (1 : Matrix r r ℂ)) y := by
  let σ : (r → n → awayInt p) ≃ (n × r → awayInt p) :=
    ⟨fun v i => v i.2 i.1, fun v l i => v (i, l), fun _ => rfl, fun _ => rfl⟩
  refine (hasSum_pi_prod fun l : r => hasSum_theta_awayInt hτ _).unique
    ((σ.hasSum_iff.2 (hasSum_theta_awayInt (kronecker_one_mem r hτ) y)).congr_fun fun v => ?_)
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_zero, ← stdChar_isUnramified.map_sum]
  refine congrArg₂ (· * ·) ?_ (if_congr ⟨fun h i => h i.2 i.1, fun h l i => h (i, l)⟩ ?_ rfl)
  · simp only [weight, ← e_finset_sum, ← Finset.sum_div]
    simp [σ, dotProduct, mulVec, Fintype.sum_prod_type_right, one_apply]
  · rw [Fintype.sum_prod_type_right]
    rfl

section ring
variable {R : Type*} [CommRing R] {u : Matrix (n ⊕ n) (n ⊕ n) R}

def powerMatrix (u : Matrix (n ⊕ n) (n ⊕ n) R) : Matrix (n × r ⊕ n × r) (n × r ⊕ n × r) R :=
  fromBlocks (u.toBlocks₁₁ ⊗ₖ 1) (u.toBlocks₁₂ ⊗ₖ 1) (u.toBlocks₂₁ ⊗ₖ 1) (u.toBlocks₂₂ ⊗ₖ 1)

omit [DecidableEq n] in
theorem powerMatrix_mulVec_comp (u : Matrix (n ⊕ n) (n ⊕ n) R) (y : n × r ⊕ n × r → R) (l : r) :
    (powerMatrix r u *ᵥ y) ∘ Sum.map (·, l) (·, l) = u *ᵥ y ∘ Sum.map (·, l) (·, l) := by
  ext (i | i) <;> simp [powerMatrix, mulVec, dotProduct, Fintype.sum_prod_type, one_apply] <;> rfl

theorem isUnit_powerMatrix (h : IsUnit u) : IsUnit (powerMatrix r u) := by
  rw [isUnit_iff_isUnit_det] at h ⊢
  rw [← det_submatrix_equiv_self (Equiv.sumProdDistrib n n r),
    show (powerMatrix r u).submatrix _ _ = u ⊗ₖ (1 : Matrix r r R) by ext ⟨i | i, k⟩ ⟨j | j, l⟩ <;> rfl]
  simpa [det_kronecker] using h.pow (Fintype.card r)

omit [DecidableEq n] [DecidableEq r] in
theorem splitForm_eq_sum (y : n × r ⊕ n × r → R) :
    splitForm y = ∑ l : r, splitForm (y ∘ Sum.map (·, l) (·, l)) := Fintype.sum_prod_type_right _

omit [DecidableEq n] in
theorem isSimilitude_powerMatrix {ν : Rˣ} (h : IsSimilitude ν u) : IsSimilitude ν (powerMatrix r u) := by
  have hp (y z : n × r ⊕ n × r → R) :
      pairing y z = ∑ l : r, pairing (y ∘ Sum.map (·, l) (·, l)) (z ∘ Sum.map (·, l) (·, l)) :=
    Fintype.sum_prod_type_right _
  refine ⟨fun y z => by simp only [hp, powerMatrix_mulVec_comp, h.pairing_eq, Finset.mul_sum], fun y => ?_⟩
  simp only [splitForm_eq_sum, powerMatrix_mulVec_comp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun l _ => h.two_dvd _

end ring

omit [DecidableEq n] in
theorem act_powerMatrix (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (y) :
    act (powerMatrix r u) y = powerMatrix r (u.map ((↑) : ℤ_[p] → ℚ_[p])) *ᵥ y := by
  have (f : ℤ_[p] →+* ℚ_[p]) : (powerMatrix r u).map f = powerMatrix r (u.map f) := by
    ext (i | i) (j | j) <;>
      simp [powerMatrix, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, one_apply, apply_ite f]
  exact congrArg (· *ᵥ y) (this PadicInt.Coe.ringHom)

omit [DecidableEq n] in
theorem power_theta_act (hτ : τ ∈ upperHalfSpace n) (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) :
    power r (fun y => theta τ (act u y)) =
      fun y => theta (τ ⊗ₖ (1 : Matrix r r ℂ)) (act (powerMatrix r u) y) := by
  ext y
  rw [← power_theta r hτ, act_powerMatrix]
  simp only [power, powerMatrix_mulVec_comp, act]

omit [DecidableEq n] in
theorem isThetaNull_power {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ} (h : IsThetaNull ψ ϑ) :
    IsThetaNull ψ (power r ϑ) := by
  obtain ⟨τ, u, hτ, ⟨ν, hu, hψ⟩, κ, h⟩ := h
  refine ⟨_, _, kronecker_one_mem r hτ, ⟨ν, isSimilitude_powerMatrix r hu, hψ⟩, κ ^ Fintype.card r,
    fun y => ?_⟩
  rw [← congrFun (power_theta_act r hτ u) y]
  simp [power, h, Finset.prod_mul_distrib]

theorem twist_act_powerMatrix (Q : Matrix r r ℤ) (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (y) :
    twist ((1 : Matrix n n ℤ) ⊗ₖ Q) (act (powerMatrix r u) y) =
      act (powerMatrix r u) (twist ((1 : Matrix n n ℤ) ⊗ₖ Q) y) := by
  simp only [act_powerMatrix, twist, LinearMap.smul_apply, mulVecLin_apply, mulVec_smul, mulVec_mulVec]
  congr 2
  ext (i | i) (j | j) <;>
    simp [powerMatrix, mul_apply, Fintype.sum_prod_type, one_apply, mul_comm]

end MainClauses.AnabelianReciprocity.Forms.Theta.Half
