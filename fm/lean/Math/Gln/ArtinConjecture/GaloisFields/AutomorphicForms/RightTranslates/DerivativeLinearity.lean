import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RightTranslates.Differentiability
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
set_option autoImplicit false
set_option linter.unusedVariables false
open Filter Topology Asymptotics
noncomputable section
namespace ArtinGaloisProofs.RightTranslatePreservesGood
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {r : ℕ}

def ElementaryDirection (b : Fin r × Fin r × Bool) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.single b.1 b.2.1 (if b.2.2 then Complex.I else 1)

def κl (b : Fin r × Fin r × Bool) : Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] ℝ where
  toFun Z := if b.2.2 then (Z b.1 b.2.1).im else (Z b.1 b.2.1).re
  map_add' Z W := by split_ifs <;> simp
  map_smul' c Z := by split_ifs <;> simp

def κb (b : Fin r × Fin r × Bool) : Matrix (Fin r) (Fin r) ℂ →L[ℝ] ℝ := (κl b).toContinuousLinearMap

theorem κb_apply (b : Fin r × Fin r × Bool) (Z : Matrix (Fin r) (Fin r) ℂ) :
    κb b Z = if b.2.2 then (Z b.1 b.2.1).im else (Z b.1 b.2.1).re := rfl

theorem sum_basis (Z : Matrix (Fin r) (Fin r) ℂ) : ∑ b : Fin r × Fin r × Bool, κb b Z • ElementaryDirection b = Z := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, ElementaryDirection, Matrix.single_apply, κb_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp only [and_self, if_true]
    apply Complex.ext <;> simp [Complex.real_smul]
  · intro j' _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem P_zero' (l : List (Fin r × Fin r × Bool)) : P ElementaryDirection κb l (0 : Matrix (Fin r) (Fin r) ℂ) = 1 := P_zero ElementaryDirection κb l


section gen
variable {E 𝔸 β : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

def Q (X : β → 𝔸) (κ : β → E →L[ℝ] ℝ) : List β → E → 𝔸
  | [], _ => 1
  | b :: l, z => Q X κ l z * NormedSpace.exp (κ b z • X b)

theorem Q_strict (X : β → 𝔸) (κ : β → E →L[ℝ] ℝ) (l : List β) :
    HasStrictFDerivAt (Q X κ l) ((l.map fun b => (κ b).smulRight (X b)).sum) 0 := by
  induction l with
  | nil => exact hasStrictFDerivAt_const (1 : 𝔸) (0 : E)
  | cons b l ih =>
    have h1 : HasStrictFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (((κ b).smulRight (X b)) 0) := by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero
    have he := h1.comp (0 : E) ((κ b).smulRight (X b)).hasStrictFDerivAt
    have hm := ih.mul' he
    have hq0 : Q X κ l 0 = 1 := by
      clear ih hm
      induction l with
      | nil => rfl
      | cons b' l ih' => rw [Q, ih', map_zero, zero_smul, NormedSpace.exp_zero, one_mul]
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp only [hq0, one_smul, map_zero, NormedSpace.exp_zero, MulOpposite.op_one, ContinuousLinearMap.add_apply,
      List.map_cons, List.sum_cons, ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.one_apply]

end gen

theorem P_eq_Q (l : List (Fin r × Fin r × Bool)) (z : Matrix (Fin r) (Fin r) ℂ) :
    ((P ElementaryDirection κb l z : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = Q ElementaryDirection κb l z := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [P, Q, Units.val_mul, U_val, ih]
    rfl

theorem P_strict (l : List (Fin r × Fin r × Bool)) :
    HasStrictFDerivAt (fun z : Matrix (Fin r) (Fin r) ℂ => ((P ElementaryDirection κb l z : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ))
      ((l.map fun b => (κb b).smulRight (ElementaryDirection b)).sum) 0 := by
  have e : (fun z : Matrix (Fin r) (Fin r) ℂ => ((P ElementaryDirection κb l z : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) = Q ElementaryDirection κb l := by
    funext z; exact P_eq_Q l z
  rw [e]; exact Q_strict ElementaryDirection κb l

theorem P_full : ((Finset.univ : Finset (Fin r × Fin r × Bool)).toList.map fun b => (κb b).smulRight (ElementaryDirection b)).sum =
    ((ContinuousLinearEquiv.refl ℝ (Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ →L[ℝ] Matrix (Fin r) (Fin r) ℂ)) := by
  rw [Finset.sum_map_toList]
  ext1 Z
  rw [ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply]
  exact sum_basis Z

theorem gl_lie (φ : GL (Fin r) ℂ → ℂ) (D : Fin r × Fin r × Bool → GL (Fin r) ℂ → ℂ)
    (hD : ∀ b M, HasDerivAt (fun t => φ (M * U (ElementaryDirection b) t)) (D b M) 0) (hC : ∀ b, Continuous (D b))
    (Y : Matrix (Fin r) (Fin r) ℂ) (M : GL (Fin r) ℂ) :
    HasDerivAt (fun t => φ (M * U Y t)) (∑ b, κb b Y • D b M) 0 := by
  let Lb := (Finset.univ : Finset (Fin r × Fin r × Bool)).toList
  let Pv := fun z : Matrix (Fin r) (Fin r) ℂ => ((P ElementaryDirection κb Lb z : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)
  have hs : HasStrictFDerivAt Pv ((ContinuousLinearEquiv.refl ℝ (Matrix (Fin r) (Fin r) ℂ) :
      Matrix (Fin r) (Fin r) ℂ →L[ℝ] Matrix (Fin r) (Fin r) ℂ)) 0 := by
    have := P_strict Lb
    rw [P_full] at this
    exact this
  have h0 : Pv 0 = 1 := by
    show ((P ElementaryDirection κb Lb 0 : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = 1
    rw [P_zero']; rfl
  have hinvD := hs.to_localInverse.hasFDerivAt
  have hinv0 := hs.localInverse_apply_image
  have hright := hs.eventually_right_inverse
  have hc := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hc
  have hcz : (fun u : ℝ => NormedSpace.exp (u • Y)) 0 = Pv 0 := by
    beta_reduce; rw [zero_smul, NormedSpace.exp_zero, h0]
  have hsd := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hinvD hc hcz.symm
  have hG := core ElementaryDirection κb φ D hD hC Lb M
  have hGs := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hG hsd (by
    have := congrArg (HasStrictFDerivAt.localInverse Pv _ 0 hs) hcz
    exact (this.trans hinv0).symm)
  rw [← hcz] at hright
  have hev1 := hc.continuousAt.tendsto.eventually hright
  have hev : (fun t => φ (M * U Y t)) =ᶠ[𝓝 (0 : ℝ)]
      ((fun z => φ (M * P ElementaryDirection κb Lb z)) ∘ fun t : ℝ => hs.localInverse Pv _ 0 (NormedSpace.exp (t • Y))) := by
    filter_upwards [hev1] with t ht
    simp only [Function.comp]
    congr 2
    ext1
    rw [U_val]; exact ht.symm
  have := hGs.congr_of_eventuallyEq hev
  refine this.congr_deriv ?_
  show (List.map (fun b => (κb b).smulRight (D b M)) (Finset.univ : Finset (Fin r × Fin r × Bool)).toList).sum _ = _
  rw [Finset.sum_map_toList, ContinuousLinearMap.sum_apply]
  rfl

end ArtinGaloisProofs.RightTranslatePreservesGood
