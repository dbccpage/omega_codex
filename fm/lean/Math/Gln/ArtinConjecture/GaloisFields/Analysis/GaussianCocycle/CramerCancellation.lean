import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianCocycle.Integrability
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Matrix MeasureTheory ArtinSoluble.Z.K ArtinGalois.Z
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GaussianCocycleRelation
variable {J : Type} [Fintype J] [DecidableEq J]

def gl (α : Frac J) (l u : J → ℂ) : ℂ := α l u * Complex.exp (-(l ⬝ᵥ u))

theorem gl_diff {α : Frac J} (hα : Good α) (l : J → ℂ) : Differentiable ℂ (gl α l) := by
  have : Differentiable ℂ (fun u : J → ℂ => l ⬝ᵥ u) := by unfold dotProduct; fun_prop
  exact (good_diff hα l).mul this.neg.cexp

def FaceMatrixFamily {g : ℕ} (o : J ≃ Fin g) (H : Fin (g + 1) → Matrix J J ℂ) (i : Fin (g + 1)) : J → J → J → ℂ :=
  fun j => (H (i.succAbove (o j)) : J → J → ℂ)

def D (α : Frac J) {g : ℕ} (o : J ≃ Fin g) (H : Fin (g + 1) → Matrix J J ℂ) (i : Fin (g + 1)) (t : Fin (g + 1) → ℝ) : ℂ :=
  deriv (fun s : ℂ => theta α ((T H t : J → J → ℂ) + s • (H i : J → J → ℂ)) (FaceMatrixFamily o H i)) 0

variable [Nonempty J]

theorem ball_dom {X : J → J → ℂ} (hX : X ∈ Dom J) (B : J → J → ℂ) : ∃ ρ > 0, ∀ s : ℂ, ‖s‖ ≤ ρ → X + s • B ∈ Dom J := by
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 dom_open X hX
  refine ⟨ε / (2 * (‖B‖ + 1)), by positivity, fun s hs => hε ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  calc ‖s‖ * ‖B‖ ≤ ε / (2 * (‖B‖ + 1)) * (‖B‖ + 1) := by gcongr; linarith
    _ = ε / 2 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : (‖B‖ + 1) ≠ 0)]
    _ < ε := by linarith

theorem theta_diffAt (h1 : T1a) {α : Frac J} (hα : Good α) {X B : J → J → ℂ} (A : J → J → J → ℂ) {s0 : ℂ}
    (h : X + s0 • B ∈ Dom J) : DifferentiableAt ℂ (fun s : ℂ => theta α (X + s • B) A) s0 := by
  have hd := ((h1 J α hα).1.differentiableAt ((dom_open.prod isOpen_univ).mem_nhds (x := (X + s0 • B, A)) ⟨h, trivial⟩))
  have hl : DifferentiableAt ℂ (fun s : ℂ => ((X + s • B : J → J → ℂ), A)) s0 := by fun_prop
  exact hd.comp s0 hl

theorem term_eq (α : Frac J) (X B : J → J → ℂ) (A : J → J → J → ℂ) (l : J → ℂ) (s : ℂ) :
    α l (Matrix.of (X + s • B) *ᵥ star l) * Complex.exp (-herm (Matrix.of (X + s • B)) l l) *
      (Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det =
    gl α l (Matrix.of X *ᵥ star l + s • (Matrix.of B *ᵥ star l)) * (Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det := by
  simp only [gl, herm, ← of_add_of, ← smul_of, add_mulVec, smul_mulVec]

theorem hasSum_deriv (h1 : T1a) {α : Frac J} (hα : Good α) {X : J → J → ℂ} (hX : X ∈ Dom J) (B : J → J → ℂ)
    (A : J → J → J → ℂ) :
    HasSum (fun l => fderiv ℂ (gl α l) (Matrix.of X *ᵥ star l) (Matrix.of B *ᵥ star l) *
      (Matrix.of fun j => Matrix.of (A j) *ᵥ star l).det) (deriv (fun s : ℂ => theta α (X + s • B) A) 0) := by
  obtain ⟨ρ, ρ0, hρ⟩ := ball_dom hX B
  have cC : IsCompact ((fun s : ℂ => X + s • B) '' Metric.closedBall 0 ρ) :=
    (isCompact_closedBall 0 ρ).image (by fun_prop)
  have hC : (fun s : ℂ => X + s • B) '' Metric.closedBall 0 ρ ⊆ Dom J := by
    rintro _ ⟨s, hs, rfl⟩; exact hρ s (mem_closedBall_zero_iff.1 hs)
  obtain ⟨b, hb, hb'⟩ := term_bound h1 hα hC cC
  set F : (J → ℂ) → ℂ → ℂ := fun l s => gl α l (Matrix.of X *ᵥ star l + s • (Matrix.of B *ᵥ star l)) *
    (Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det with hF
  have key := Complex.hasSum_deriv_of_summable_norm (F := F) (U := Metric.ball 0 ρ) (z := 0) (hb.mul_left _)
    (fun l => ((gl_diff hα l).comp (by fun_prop)).mul_const _ |>.differentiableOn) Metric.isOpen_ball
    (fun l w hw => by
      rw [hF]; dsimp only; rw [← term_eq]
      exact hb' _ ⟨w, Metric.ball_subset_closedBall hw, rfl⟩ A l) (Metric.mem_ball_self ρ0)
  have e2 : (fun w => ∑' l, F l w) = (fun s : ℂ => theta α (X + s • B) A) :=
    funext fun s => by rw [theta]; exact tsum_congr fun l => (term_eq α X B A l s).symm
  rw [e2] at key
  have hd : ∀ l, deriv (F l) 0 = fderiv ℂ (gl α l) (Matrix.of X *ᵥ star l) (Matrix.of B *ᵥ star l) *
      (Matrix.of fun j => Matrix.of (A j) *ᵥ star l).det := fun l => by
   have hl : HasDerivAt (fun s : ℂ => Matrix.of X *ᵥ star l + s • (Matrix.of B *ᵥ star l)) (Matrix.of B *ᵥ star l) 0 := by
     simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of B *ᵥ star l)).const_add (Matrix.of X *ᵥ star l)
   have := (((gl_diff hα l) (Matrix.of X *ᵥ star l)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)).mul_const
     (Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det
   exact this.deriv
  rw [show (fun l => deriv (F l) 0) = _ from funext hd] at key
  exact key

theorem clm_eq (L : (J → ℂ) →L[ℂ] ℂ) (w : J → ℂ) : L w = ∑ j, w j * L (fun k => if j = k then 1 else 0) := by
  conv_lhs => rw [pi_eq_sum_univ w]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

theorem cramer_sum (h1 : T1a) {α : Frac J} (hα : Good α) {g : ℕ} (o : J ≃ Fin g) (H : Fin (g + 1) → Matrix J J ℂ)
    (hH : ∀ k, (H k : J → J → ℂ) ∈ Dom J) (t : Fin (g + 1) → ℝ) (ht : ∀ k, 0 < t k) :
    ∑ i : Fin (g + 1), (-1 : ℂ) ^ (i : ℕ) * D α o H i t = 0 := by
  have hX : (T H t : J → J → ℂ) ∈ Dom J := dom_sum (fun k => (H k : J → J → ℂ)) hH t (fun k => (ht k).le) 0 (ht 0)
  have hs := hasSum_sum (s := Finset.univ) fun i _ =>
    (hasSum_deriv h1 hα hX (H i : J → J → ℂ) (FaceMatrixFamily o H i)).mul_left ((-1 : ℂ) ^ (i : ℕ))
  refine hs.unique ?_
  convert hasSum_zero with l
  generalize fderiv ℂ (gl α l) (Matrix.of (T H t : J → J → ℂ) *ᵥ star l) = L
  show ∑ i : Fin (g + 1), (-1 : ℂ) ^ (i : ℕ) * (L ((fun k => Matrix.of (H k : J → J → ℂ) *ᵥ star l) i) *
    (Matrix.of fun j => (fun k => Matrix.of (H k : J → J → ℂ) *ᵥ star l) (i.succAbove (o j))).det) = 0
  generalize (fun k => Matrix.of (H k : J → J → ℂ) *ᵥ star l) = v
  have cr := fun j => ArtinSoluble.L.Op.Th.cramer o v j
  have eL := clm_eq L
  calc ∑ i : Fin (g + 1), (-1 : ℂ) ^ (i : ℕ) * (L (v i) * (Matrix.of fun j => v (i.succAbove (o j))).det)
      = ∑ i : Fin (g + 1), (-1 : ℂ) ^ (i : ℕ) * ((∑ j, v i j * L (fun k => if j = k then 1 else 0)) *
          (Matrix.of fun j => v (i.succAbove (o j))).det) := Finset.sum_congr rfl fun i _ => by rw [eL (v i)]
    _ = ∑ j, L (fun k => if j = k then 1 else 0) *
          ∑ i : Fin (g + 1), (-1 : ℂ) ^ (i : ℕ) * v i j * (Matrix.of fun j => v (i.succAbove (o j))).det := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [cr j, mul_zero]

end ArtinGaloisProofs.GaussianCocycleRelation
