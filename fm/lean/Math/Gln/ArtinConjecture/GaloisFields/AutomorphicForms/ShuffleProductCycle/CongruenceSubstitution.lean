import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.AffineSimplex
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

section subst
variable {J : Type} [Fintype J] [DecidableEq J]

def cj (S : Matrix J J ℂ) (H : J → J → ℂ) : J → J → ℂ := Matrix.of.symm (Sᵀ * Matrix.of H * (Sᵀ)ᴴ)

theorem of_congruence_eq_mul (S : Matrix J J ℂ) (H : J → J → ℂ) : Matrix.of (cj S H) = Sᵀ * Matrix.of H * (Sᵀ)ᴴ := by
  simp [cj]

theorem congruence_add (S : Matrix J J ℂ) (H H' : J → J → ℂ) : cj S (H + H') = cj S H + cj S H' := by
  apply Matrix.of.injective
  change Sᵀ * (Matrix.of H + Matrix.of H') * (Sᵀ)ᴴ = Matrix.of (cj S H) + Matrix.of (cj S H')
  rw [of_congruence_eq_mul, of_congruence_eq_mul, Matrix.mul_add, Matrix.add_mul]

theorem congruence_smul (S : Matrix J J ℂ) (r : ℝ) (H : J → J → ℂ) : cj S (r • H) = r • cj S H := by
  apply Matrix.of.injective
  change Sᵀ * (r • Matrix.of H) * (Sᵀ)ᴴ = r • Matrix.of (cj S H)
  rw [of_congruence_eq_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem congruence_zero (S : Matrix J J ℂ) : cj S 0 = 0 := by
  simp [cj]

def cjL (S : Matrix J J ℂ) : (J → J → ℂ) →ₗ[ℝ] (J → J → ℂ) where
  toFun := cj S
  map_add' := congruence_add S
  map_smul' := congruence_smul S

theorem congruence_congruence_of_mul_eq_one (S T : Matrix J J ℂ) (h : T * S = 1) (H : J → J → ℂ) : cj S (cj T H) = H := by
  have e1 : Sᵀ * Tᵀ = 1 := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  have e2 : (Tᵀ)ᴴ * (Sᵀ)ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, e1, Matrix.conjTranspose_one]
  have : Sᵀ * (Tᵀ * Matrix.of H * (Tᵀ)ᴴ) * (Sᵀ)ᴴ = Matrix.of H := by
    simp only [← Matrix.mul_assoc, e1, Matrix.one_mul]
    simp only [Matrix.mul_assoc, e2, Matrix.mul_one]
  simp only [cj, Equiv.apply_symm_apply, this]
  rfl

def cjE (S : Matrix J J ℂ) (hS : IsUnit S.det) : (J → J → ℂ) ≃L[ℝ] (J → J → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { cjL S with
      invFun := cj S⁻¹
      left_inv := fun H => congruence_congruence_of_mul_eq_one S⁻¹ S (Matrix.mul_nonsing_inv S hS) H
      right_inv := fun H => congruence_congruence_of_mul_eq_one S S⁻¹ (Matrix.nonsing_inv_mul S hS) H }

theorem congruenceEquiv_apply (S : Matrix J J ℂ) (hS : IsUnit S.det) (H : J → J → ℂ) : cjE S hS H = cj S H := rfl

theorem conjTranspose_transpose_mulVec_star (S : Matrix J J ℂ) (l : J → ℂ) : (Sᵀ)ᴴ *ᵥ star l = star (S *ᵥ l) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply, Pi.star_apply,
    star_sum, star_mul']

theorem theta_subst (α β : Frac J) (S : Matrix J J ℂ) (hS : IsUnit S.det) (c : ℂ)
    (hαβ : ∀ l y, α l (Sᵀ *ᵥ y) = c * β (S *ᵥ l) y) (H : J → J → ℂ) (A : J → J → J → ℂ) :
    theta α (cj S H) (fun k => cj S (A k)) = c * S.det * theta β H A := by
  let e : (J → ℂ) ≃ (J → ℂ) :=
    { toFun := fun l => S *ᵥ l
      invFun := fun l => S⁻¹ *ᵥ l
      left_inv := fun l => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS]
      right_inv := fun l => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS] }
  unfold theta
  rw [← tsum_mul_left]
  refine Eq.trans (tsum_congr fun l => ?_) (e.tsum_eq _)
  show _ = c * S.det * (β (S *ᵥ l) (Matrix.of H *ᵥ star (S *ᵥ l)) * cexp (-herm (Matrix.of H) (S *ᵥ l) (S *ᵥ l)) *
    (Matrix.of fun i => Matrix.of (A i) *ᵥ star (S *ᵥ l)).det)
  have h1 : ∀ M : Matrix J J ℂ, (Sᵀ * M * (Sᵀ)ᴴ) *ᵥ star l = Sᵀ *ᵥ (M *ᵥ star (S *ᵥ l)) := by
    intro M
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, conjTranspose_transpose_mulVec_star]
  have h2 : herm (Sᵀ * Matrix.of H * (Sᵀ)ᴴ) l l = herm (Matrix.of H) (S *ᵥ l) (S *ᵥ l) := by
    unfold herm
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h3 : (Matrix.of fun i => Sᵀ *ᵥ (Matrix.of (A i) *ᵥ star (S *ᵥ l))) =
      (Matrix.of fun i => Matrix.of (A i) *ᵥ star (S *ᵥ l)) * S := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [of_congruence_eq_mul, h1, h2, h3, Matrix.det_mul, hαβ]
  ring

theorem ray_subst (j₀ : J) (α β : Frac J) (S : Matrix J J ℂ) (hS : IsUnit S.det) (c : ℂ)
    (hαβ : ∀ l y, α l (Sᵀ *ᵥ y) = c * β (S *ᵥ l) y) (H : J → J → ℂ) (A : J → J → J → ℂ) :
    ray j₀ α (cj S H) (fun k => cj S (A k)) = c * S.det * ray j₀ β H A := by
  unfold ray
  rw [← integral_const_mul]
  congr 1
  funext r
  have e : Function.update (r • fun k => cj S (A k)) j₀ (cj S H) = fun k => cj S (Function.update (r • A) j₀ H k) := by
    funext k
    by_cases hk : k = j₀
    · subst hk; simp
    · simp [Function.update_of_ne hk, congruence_smul]
  rw [← congruence_smul, e, theta_subst α β S hS c hαβ]

end subst

section rayF
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem rayForm_congruence_eq_det_mul (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (α β : Frac X.ι) (S : Matrix X.ι X.ι ℂ)
    (hS : IsUnit S.det) (c : ℂ) (hαβ : ∀ l y, α l (Sᵀ *ᵥ y) = c * β (S *ᵥ l) y) (H : X.ι → X.ι → ℂ)
    (v : Fin (X.q + X.q') → X.ι → X.ι → ℂ) :
    fractionRayForm X b α (cj S H) (fun m => cj S (v m)) = c * S.det * fractionRayForm X b β H v := by
  unfold fractionRayForm
  have e : (fun i => (eb X b i).elim 0 fun m => cj S (v m)) = fun i => cj S ((eb X b i).elim 0 v) := by
    funext i
    cases eb X b i <;> simp [congruence_zero]
  rw [e]
  exact ray_subst _ α β S hS c hαβ H _

theorem prR_congruence_eq_det_mul (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (α β : Frac X.ι) (h : 0 < X.q + X.q')
    (S : Matrix X.ι X.ι ℂ) (hS : IsUnit S.det) (c : ℂ) (hαβ : ∀ l y, α l (Sᵀ *ᵥ y) = c * β (S *ᵥ l) y)
    (l l' : List (X.H × X.H))
    (hl' : ∀ z : ℝ × (Fin (X.q + X.q' - 1) → ℝ),
      straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l' z = cj S (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l z)) :
    prR X b α h l' = c * S.det * prR X b β h l := by
  have hl : straightLineCellHomotopy (n := X.q + X.q' - 1) (fun p : X.H × X.H => F0 X p.1 p.2) l' =
      fun z => cj S (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l z) := funext hl'
  unfold prR
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext t
  have hd : ∀ (z : ℝ × (Fin (X.q + X.q' - 1) → ℝ)) w, fderiv ℝ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l') z w =
      cj S (fderiv ℝ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l) z w) := by
    intro z w
    have : straightLineCellHomotopy (n := X.q + X.q' - 1) (fun p : X.H × X.H => F0 X p.1 p.2) l' =
        (cjE S hS) ∘ straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l := by
      rw [hl]; rfl
    rw [this, (cjE S hS).comp_fderiv]
    rfl
  simp only [hd]
  simp only [hl]
  have e : ∀ (a : X.ι → X.ι → ℂ) (w : Fin (X.q + X.q' - 1) → X.ι → X.ι → ℂ),
      (Fin.cons (cj S a) (fun k => cj S (w k)) : Fin (X.q + X.q' - 1 + 1) → X.ι → X.ι → ℂ) =
        fun m => cj S ((Fin.cons a w : Fin (X.q + X.q' - 1 + 1) → X.ι → X.ι → ℂ) m) := by
    intro a w
    funext m
    cases m using Fin.cases <;> simp
  simp only [e]
  exact rayForm_congruence_eq_det_mul X b α β S hS c hαβ _ _

end rayF
end ArtinGaloisProofs.z6cyc2
