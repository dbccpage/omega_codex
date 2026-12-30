import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.DirectionLinearity
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness

variable {W : Type} [Fintype W] [DecidableEq W] {r : ℕ}

def AdjointCoordinates₃ (y : ComplexGLProduct W r) (a : W × I0 r) (q : I0 r) : ℝ :=
  realImagCoordinates ((((y a.1)⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * RealBasisMatrix a.2 * ((y a.1 : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) q

theorem conj_oneParameterSubgroup (y : ComplexGLProduct W r) (a : W × I0 r) (t : ℝ) : y⁻¹ * Q a t * y =
    Pi.mulSingle a.1 (eU ((t : ℂ) • ((((y a.1)⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * RealBasisMatrix a.2 * ((y a.1 : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)))) := by
  funext w'
  simp only [Pi.mul_apply, Pi.inv_apply, Q]
  by_cases h : w' = a.1
  · subst h
    simp only [Pi.mulSingle_eq_same]
    ext : 1
    rw [Units.val_mul, Units.val_mul, expUnit_val₂, expUnit_val₂]
    have := Matrix.exp_units_conj ((y a.1)⁻¹) ((t : ℂ) • RealBasisMatrix a.2)
    rw [inv_inv] at this
    rw [← this, Matrix.mul_smul, Matrix.smul_mul]
  · simp [Pi.mulSingle_eq_of_ne h]

theorem c1_of (G : ComplexGLProduct W r → ℂ) (hG : IsSmoothAlongBasis G) : C1 G := ⟨(hG []).2, fun a => (hG [a]).1⟩

theorem hdR {G : ComplexGLProduct W r → ℂ} (hG : C1 G) (y z : ComplexGLProduct W r) (a : W × I0 r) :
    HasDerivAt (fun t => G (z * Q a t * y)) (∑ q : I0 r, (AdjointCoordinates₃ y a q : ℂ) * dr (a.1, q) G (z * y)) 0 := by
  have := hasDerivAt_exp_direction_sum hG (z * y) a.1 ((((y a.1)⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * RealBasisMatrix a.2 * ((y a.1 : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ))
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show G (z * Q a t * y) = G (z * y * Pi.mulSingle a.1 _)
  rw [← conj_oneParameterSubgroup]
  simp only [mul_assoc, mul_inv_cancel_left]

theorem basisDeriv_rightTranslate {G : ComplexGLProduct W r → ℂ} (hG : C1 G) (y : ComplexGLProduct W r) (a : W × I0 r) :
    dr a (fun c => G (c * y)) = fun z => ∑ q : I0 r, (AdjointCoordinates₃ y a q : ℂ) * dr (a.1, q) G (z * y) := by
  funext z
  exact (hdR hG y z a).deriv

theorem derl_append_singleton (l : List (W × I0 r)) (b : W × I0 r) (G : ComplexGLProduct W r → ℂ) :
    iteratedBasisDeriv (l ++ [b]) G = iteratedBasisDeriv l (dr b G) := by
  simp [iteratedBasisDeriv, List.foldr_append]

theorem aSmo_dr_of_aSmo {G : ComplexGLProduct W r → ℂ} (hG : IsSmoothAlongBasis G) (b : W × I0 r) : IsSmoothAlongBasis (dr b G) := fun l => by
  rw [← derl_append_singleton]; exact hG (l ++ [b])

theorem derl_finset_sum_const_mul {ι : Type} (s : Finset ι) (c : ι → ℂ) (F : ι → ComplexGLProduct W r → ℂ) (l : List (W × I0 r))
    (hd : ∀ l' : List (W × I0 r), l'.length < l.length → ∀ i ∈ s, ∀ b g,
      DifferentiableAt ℝ (fun t => iteratedBasisDeriv l' (F i) (g * Q b t)) 0) :
    iteratedBasisDeriv l (fun x => ∑ i ∈ s, c i * F i x) = fun x => ∑ i ∈ s, c i * iteratedBasisDeriv l (F i) x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have ih' := ih (fun l' hl' => hd l' (by simp; omega))
    show dr b (iteratedBasisDeriv l _) = _
    rw [ih']
    funext x
    have h := HasDerivAt.fun_sum (u := s) (fun i hi => ((hd l (by simp) i hi b x).hasDerivAt).const_mul (c i))
    show deriv (fun t => ∑ i ∈ s, c i * iteratedBasisDeriv l (F i) (x * Q b t)) 0 =
      ∑ i ∈ s, c i * deriv (fun t => iteratedBasisDeriv l (F i) (x * Q b t)) 0
    exact h.deriv

theorem rightTranslate_smooth_iteratedBasisDeriv (y : ComplexGLProduct W r) : ∀ n (l : List (W × I0 r)), l.length = n → ∀ G : ComplexGLProduct W r → ℂ, IsSmoothAlongBasis G →
    Continuous (iteratedBasisDeriv l (fun c => G (c * y))) ∧
      ∀ b g, DifferentiableAt ℝ (fun t => iteratedBasisDeriv l (fun c => G (c * y)) (g * Q b t)) 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hl G hG
  rcases List.eq_nil_or_concat l with h | ⟨l0, a, rfl⟩
  · subst h
    refine ⟨((hG []).1).comp (continuous_id.mul continuous_const), fun b g => (hdR (c1_of G hG) y g b).differentiableAt⟩
  · rw [List.concat_eq_append] at hl ⊢
    have hl0 : l0.length < n := by simp at hl; omega
    have hq : ∀ q : I0 r, IsSmoothAlongBasis (dr (a.1, q) G) := fun q => aSmo_dr_of_aSmo hG _
    have key : iteratedBasisDeriv (l0 ++ [a]) (fun c => G (c * y)) =
        fun z => ∑ q ∈ (Finset.univ : Finset (I0 r)), (AdjointCoordinates₃ y a q : ℂ) * iteratedBasisDeriv l0 (fun c => dr (a.1, q) G (c * y)) z := by
      rw [derl_append_singleton, basisDeriv_rightTranslate (c1_of G hG)]
      exact derl_finset_sum_const_mul Finset.univ (fun q => (AdjointCoordinates₃ y a q : ℂ)) (fun q c => dr (a.1, q) G (c * y)) l0
        (fun l' hl' q _ b g => (ih l'.length (by omega) l' rfl _ (hq q)).2 b g)
    rw [key]
    refine ⟨continuous_finsetSum _ fun q _ => continuous_const.mul (ih l0.length hl0 l0 rfl _ (hq q)).1,
      fun b g => ?_⟩
    have := DifferentiableAt.fun_sum (u := Finset.univ) (fun q _ =>
      ((ih l0.length hl0 l0 rfl _ (hq q)).2 b g).const_mul (AdjointCoordinates₃ y a q : ℂ))
    exact this

theorem aSmo_comp_mul_right {G : ComplexGLProduct W r → ℂ} (hG : IsSmoothAlongBasis G) (y : ComplexGLProduct W r) : IsSmoothAlongBasis (fun c => G (c * y)) :=
  fun l => rightTranslate_smooth_iteratedBasisDeriv y l.length l rfl G hG

theorem derl_append_comp_mul_right {G : ComplexGLProduct W r → ℂ} (hG : IsSmoothAlongBasis G) (y : ComplexGLProduct W r) (l0 : List (W × I0 r)) (a : W × I0 r) :
    iteratedBasisDeriv (l0 ++ [a]) (fun c => G (c * y)) =
      fun z => ∑ q : I0 r, (AdjointCoordinates₃ y a q : ℂ) * iteratedBasisDeriv l0 (fun c => dr (a.1, q) G (c * y)) z := by
  rw [derl_append_singleton, basisDeriv_rightTranslate (c1_of G hG)]
  exact derl_finset_sum_const_mul Finset.univ (fun q => (AdjointCoordinates₃ y a q : ℂ)) (fun q c => dr (a.1, q) G (c * y)) l0
    (fun l' hl' q _ b g => (aSmo_comp_mul_right (aSmo_dr_of_aSmo hG _) y l').2 b g)

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
