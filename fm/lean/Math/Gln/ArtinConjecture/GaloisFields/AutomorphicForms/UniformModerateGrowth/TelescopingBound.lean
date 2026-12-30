import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.SmallElements
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {W : Type} [Fintype W] [DecidableEq W] {r : ℕ}

theorem foldr_init (L : List (W × I0 r)) (τ : W × I0 r → ℝ) (x : ComplexGLProduct W r) :
    L.foldr (fun b p => p * Q b (τ b)) x = x * OneParameterProduct₃ L τ := by
  induction L with
  | nil => simp [OneParameterProduct₃]
  | cons b L ih => simp only [List.foldr_cons, OneParameterProduct₃] at ih ⊢; rw [ih, mul_assoc]

theorem Ph_append_eq_mul (L1 L2 : List (W × I0 r)) (τ : W × I0 r → ℝ) : OneParameterProduct₃ (L1 ++ L2) τ = OneParameterProduct₃ L2 τ * OneParameterProduct₃ L1 τ := by
  rw [OneParameterProduct₃, List.foldr_append, foldr_init]; rfl

theorem Ph_eq_of_forall_mem_eq (L : List (W × I0 r)) (τ τ' : W × I0 r → ℝ) (h : ∀ b ∈ L, τ b = τ' b) : OneParameterProduct₃ L τ = OneParameterProduct₃ L τ' := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [OneParameterProduct₃, List.foldr_cons] at ih ⊢
    rw [ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), h b List.mem_cons_self]

def oneParameterCoordinates (y : ComplexGLProduct W r) : W × I0 r → ℝ := fun a => psi r (y a.1) a.2

def AllDirections (W : Type) [Fintype W] (r : ℕ) : List (W × I0 r) := (Finset.univ : Finset W).toList.flatMap fun w => lw w

theorem fac_list (y : ComplexGLProduct W r) (hy : ∀ w, PhL (lI r) (psi r ((y w : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) = y w) :
    ∀ ws : List W, ws.Nodup → OneParameterProduct₃ (ws.flatMap fun w => lw w) (oneParameterCoordinates y) = fun w => if w ∈ ws then y w else 1 := by
  intro ws
  induction ws with
  | nil => intro _; funext w; simp [OneParameterProduct₃]
  | cons w0 ws ih =>
    intro hn
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons, Ph_append_eq_mul, ih hn.2]
    have h0 : OneParameterProduct₃ (lw w0) (oneParameterCoordinates y) = Pi.mulSingle w0 (y w0) := by
      rw [Ph_eq_of_forall_mem_eq (lw w0) (oneParameterCoordinates y) (fun a => psi r (y w0) a.2) (fun b hb => by
        simp only [lw, List.mem_map] at hb
        obtain ⟨c, -, rfl⟩ := hb; rfl), lw, oneParameterProduct_single]
      congr 1
      ext : 1
      rw [uP_val, hy]
    rw [h0]
    funext w
    by_cases h : w = w0
    · subst h; simp [hn.1]
    · simp [h]

theorem fac (y : ComplexGLProduct W r) (hy : ∀ w, PhL (lI r) (psi r ((y w : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) = y w) :
    OneParameterProduct₃ (AllDirections W r) (oneParameterCoordinates y) = y := by
  rw [AllDirections, fac_list y hy _ (Finset.nodup_toList _)]
  funext w; simp

theorem region {N : Set (ComplexGLProduct W r)} (hN : N ∈ 𝓝 (1 : ComplexGLProduct W r)) : ∃ η > 0, ∀ L' ∈ (AllDirections W r).tails, ∀ b,
    ∀ (τ : W × I0 r → ℝ) (s : ℝ), ‖τ‖ < η → |s| < η → OneParameterProduct₃ L' τ * Q b s ∈ N := by
  have hev : ∀ᶠ p : (W × I0 r → ℝ) × ℝ in 𝓝 (0, 0), ∀ L' ∈ {L' | L' ∈ (AllDirections W r).tails}, ∀ b,
      OneParameterProduct₃ L' p.1 * Q b p.2 ∈ N := by
    rw [Filter.eventually_all_finite (List.finite_toSet _)]
    intro L' _
    refine Filter.eventually_all.2 fun b => ?_
    have hc : Continuous fun p : (W × I0 r → ℝ) × ℝ => OneParameterProduct₃ L' p.1 * Q b p.2 :=
      ((continuous_oneParameterProduct L').comp continuous_fst).mul ((Q_cont b).comp continuous_snd)
    have h1 : OneParameterProduct₃ L' ((0 : W × I0 r → ℝ), (0:ℝ)).1 * Q b ((0 : W × I0 r → ℝ), (0:ℝ)).2 = 1 := by simp [oneParameterProduct_zero, Q_zero]
    have := hc.continuousAt (x := ((0 : W × I0 r → ℝ), (0:ℝ)))
    rw [ContinuousAt, h1] at this
    exact this.eventually hN
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨η, hη, fun L' hL' b τ s hτ hs => H (y := (τ, s)) ?_ L' hL' b⟩
  rw [Prod.dist_eq]; simp only [dist_zero_right, Real.norm_eq_abs]
  exact max_lt hτ hs

theorem norm_sub_le_telescoping_sum {H : ComplexGLProduct W r → ℂ} (hH : C1 H) (z : ComplexGLProduct W r) (τ : W × I0 r → ℝ) (M : ℝ) : ∀ L : List (W × I0 r),
    (∀ b L', (b :: L') ∈ L.tails → ∀ s ∈ Set.uIcc 0 (τ b), ‖dr b H (z * OneParameterProduct₃ L' τ * Q b s)‖ ≤ M) →
    ‖H (z * OneParameterProduct₃ L τ) - H z‖ ≤ M * (L.map fun b => |τ b|).sum := by
  intro L
  induction L with
  | nil => intro _; simp [OneParameterProduct₃]
  | cons b L ih =>
    intro hM
    have h1 := mv0 hH b (z * OneParameterProduct₃ L τ) (τ b) M (hM b L (by simp))
    have h2 := ih (fun b' L' h s hs => hM b' L' (by simp [h]) s hs)
    simp only [OneParameterProduct₃, List.foldr_cons, List.map_cons, List.sum_cons] at h1 h2 ⊢
    calc ‖H (z * (List.foldr (fun b p => p * Q b (τ b)) 1 L * Q b (τ b))) - H z‖
        ≤ ‖H (z * List.foldr (fun b p => p * Q b (τ b)) 1 L * Q b (τ b)) - H (z * List.foldr (fun b p => p * Q b (τ b)) 1 L)‖ +
          ‖H (z * List.foldr (fun b p => p * Q b (τ b)) 1 L) - H z‖ := by
          rw [← mul_assoc]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ M * |τ b| + M * (L.map fun b => |τ b|).sum := add_le_add h1 h2
      _ = _ := by ring

theorem derl_sub_of_aSmo (F1 F2 : ComplexGLProduct W r → ℂ) (h1 : IsSmoothAlongBasis F1) (h2 : IsSmoothAlongBasis F2) (l : List (W × I0 r)) :
    iteratedBasisDeriv l (fun x => F1 x - F2 x) = fun x => iteratedBasisDeriv l F1 x - iteratedBasisDeriv l F2 x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show dr b (iteratedBasisDeriv l _) = _
    rw [ih]
    funext x
    exact (((h1 l).2 b x).hasDerivAt.sub ((h2 l).2 b x).hasDerivAt).deriv

theorem isSmoothAlongBasis_sub {F1 F2 : ComplexGLProduct W r → ℂ} (h1 : IsSmoothAlongBasis F1) (h2 : IsSmoothAlongBasis F2) : IsSmoothAlongBasis (fun x => F1 x - F2 x) := fun l => by
  rw [derl_sub_of_aSmo F1 F2 h1 h2 l]
  exact ⟨(h1 l).1.sub (h2 l).1, fun b g => ((h1 l).2 b g).sub ((h2 l).2 b g)⟩

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
