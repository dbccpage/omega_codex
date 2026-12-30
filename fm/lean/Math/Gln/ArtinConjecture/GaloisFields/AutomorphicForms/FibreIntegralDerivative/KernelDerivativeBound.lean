import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.CoordinateDerivativeBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
open scoped Classical ContDiff ComplexOrder Nat
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem differentiableAt_kc_and_Q (s : ℂ) (b c : X.δ) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) :
    DifferentiableAt ℝ (fun y' => kc X s x y') x' ∧ DifferentiableAt ℝ (fun y' => X.Q x y' 1 b c) x' := by
  have hn : (x, x') ∈ ArtinGaloisProofs.FiberIntegralSmoothness.C2 X := ⟨hx, hx'⟩
  have ho : ArtinGaloisProofs.FiberIntegralSmoothness.C2 X ∈ nhds (x, x') :=
    ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)).mem_nhds hn
  have hin : DifferentiableAt ℝ (fun y' : X.H => (x, y')) x' :=
    (differentiableAt_const x).prodMk differentiableAt_id
  exact ⟨(((ArtinGaloisProofs.FiberIntegralSmoothness.contDiffOn_kc X s).contDiffAt ho).differentiableAt (by simp)).comp x' hin,
    (((ArtinGaloisProofs.FiberIntegralSmoothness.contDiffOn_Q_entry X b c).contDiffAt ho).differentiableAt (by simp)).comp x' hin⟩

theorem norm_fderiv_kernelForm_le (s : ℂ) (b c : X.δ) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) {B3 C4 : ℝ}
    (hB3 : 0 ≤ B3) (hC4 : 0 ≤ C4) (h3 : ∀ w σ i j, ‖X.du x x' 1 w σ i j‖ ≤ B3 * ‖w‖)
    (h4 : ∀ (w : X.H × X.H) (σ : X.Φ) (a b' : Fin N), ∃ L : X.H →L[ℝ] ℂ,
      HasFDerivAt (fun y' => X.du x y' 1 w σ a b') L x' ∧ ∀ h, ‖L h‖ ≤ C4 * ‖w‖ * ‖h‖)
    (q : Fin (Fintype.card X.ι) → X.H × X.H) (h : X.H) :
    ‖fderiv ℝ (fun y' => kf X s b c (x, y') q) x' h‖ ≤
      (‖kc X s x x' * X.Q x x' 1 b c‖ *
          (Fintype.card X.ι * ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * (B3 + C4) ^ Fintype.card X.ι) +
        ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ * (B3 + C4) ^ Fintype.card X.ι *
          ‖fderiv ℝ (fun y' => kc X s x y' * X.Q x y' 1 b c) x'‖) * ‖h‖ * ∏ r, ‖q r‖ := by
  set R := B3 + C4
  set D := (detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)
  set Φ : X.H → Fin (Fintype.card X.ι) → X.ι → ℂ := fun y' r j => X.du x y' 1 (q r) j.1 j.2.1 j.2.2 with hΦ
  set g : X.H → ℂ := fun y' => kc X s x y' * X.Q x y' 1 b c with hg
  have hkf : (fun y' => kf X s b c (x, y') q) = fun y' => Psi X s b c (U X (x, y')) * D (Φ y') := by
    funext y'
    rw [kf_apply]
    congr 1
    congr 1
    funext r
    rw [U_fderiv X (z := (x, y')) hx]
  have hev : (fun y' => Psi X s b c (U X (x, y')) * D (Φ y')) =ᶠ[nhds x'] (fun y' => g y' * D (Φ y')) := by
    filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx'] with y hy
    rw [Psi_U X s b c (z := (x, y)) ⟨hx, hy⟩]
  obtain ⟨hkcd, hQd⟩ := differentiableAt_kc_and_Q X s b c hx hx'
  have hgd : DifferentiableAt ℝ g x' := hkcd.mul hQd
  choose L hL hLb using fun (p : Fin (Fintype.card X.ι) × X.ι) => h4 (q p.1) p.2.1 p.2.2.1 p.2.2.2
  have hΦ' : HasFDerivAt Φ (ContinuousLinearMap.pi fun r => ContinuousLinearMap.pi fun j => L (r, j)) x' :=
    hasFDerivAt_pi.2 fun r => hasFDerivAt_pi.2 fun j => hL (r, j)
  have hD := (D.toContinuousMultilinearMap.hasFDerivAt (Φ x')).comp x' hΦ'
  have hP := hgd.hasFDerivAt.mul hD
  have hP' : HasFDerivAt (fun y' => g y' * D (Φ y')) _ x' := hP
  rw [hkf, hev.fderiv_eq, hP'.fderiv]
  set Φ' := (ContinuousLinearMap.pi fun r => ContinuousLinearMap.pi fun j => L (r, j) :
    X.H →L[ℝ] Fin (Fintype.card X.ι) → X.ι → ℂ) with hΦ'd
  have hRC : C4 ≤ R := le_add_of_nonneg_left hB3
  have hRB : B3 ≤ R := le_add_of_nonneg_right hC4
  have hR0 : 0 ≤ R := by positivity
  have hΦx : ∀ r, ‖Φ x' r‖ ≤ R * ‖q r‖ := fun r =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
      (h3 _ _ _ _).trans (mul_le_mul_of_nonneg_right hRB (norm_nonneg _))
  have hΦh : ∀ r, ‖Φ' h r‖ ≤ R * ‖q r‖ * ‖h‖ := fun r =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (hLb (r, j) h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRC (norm_nonneg _)) (norm_nonneg _))
  have hDh : ∀ r, ‖D (Function.update (Φ x') r (Φ' h r))‖ ≤
      ‖D‖ * (R ^ Fintype.card X.ι * ‖h‖ * ∏ r', ‖q r'‖) := by
    intro r
    refine (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc ∏ r', ‖Function.update (Φ x') r (Φ' h r) r'‖
        ≤ ∏ r', (R * ‖q r'‖ * (if r' = r then ‖h‖ else 1)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r' _ => by
            by_cases hr : r' = r
            · subst hr; simpa using hΦh r'
            · simpa [Function.update_of_ne hr, hr] using hΦx r'
      _ = R ^ Fintype.card X.ι * ‖h‖ * ∏ r', ‖q r'‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_eq']
          simp; ring
  have hsum : ‖D.toContinuousMultilinearMap.linearDeriv (Φ x') (Φ' h)‖ ≤
      Fintype.card X.ι * (‖D‖ * (R ^ Fintype.card X.ι * ‖h‖ * ∏ r', ‖q r'‖)) := by
    rw [ContinuousMultilinearMap.linearDeriv_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖D.toContinuousMultilinearMap (Function.update (Φ x') r (Φ' h r))‖
        ≤ ∑ _r : Fin (Fintype.card X.ι), ‖D‖ * (R ^ Fintype.card X.ι * ‖h‖ * ∏ r', ‖q r'‖) :=
          Finset.sum_le_sum fun r _ => hDh r
      _ = _ := by simp
  have hΦb : ‖D (Φ x')‖ ≤ ‖D‖ * (R ^ Fintype.card X.ι * ∏ r, ‖q r‖) := by
    refine (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc ∏ r, ‖Φ x' r‖ ≤ ∏ r, (R * ‖q r‖) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => hΦx r
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hg' : ‖fderiv ℝ g x' h‖ ≤ ‖fderiv ℝ g x'‖ * ‖h‖ := (fderiv ℝ g x').le_opNorm h
  change ‖g x' * D.toContinuousMultilinearMap.linearDeriv (Φ x') (Φ' h) + D (Φ x') * fderiv ℝ g x' h‖ ≤ _
  calc ‖g x' * D.toContinuousMultilinearMap.linearDeriv (Φ x') (Φ' h) + D (Φ x') * fderiv ℝ g x' h‖
      ≤ ‖g x'‖ * ‖D.toContinuousMultilinearMap.linearDeriv (Φ x') (Φ' h)‖ + ‖D (Φ x')‖ * ‖fderiv ℝ g x' h‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_); simp only [norm_mul]
    _ ≤ ‖g x'‖ * (Fintype.card X.ι * (‖D‖ * (R ^ Fintype.card X.ι * ‖h‖ * ∏ r', ‖q r'‖))) +
        ‖D‖ * (R ^ Fintype.card X.ι * ∏ r, ‖q r‖) * (‖fderiv ℝ g x'‖ * ‖h‖) := by gcongr
    _ = _ := by simp only [hg]; ring

end ArtinGaloisProofs.FiberIntegralDerivative
