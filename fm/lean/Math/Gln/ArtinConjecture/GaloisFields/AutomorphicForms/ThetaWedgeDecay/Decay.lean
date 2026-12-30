import Gln.ArtinConjecture.GaloisFields.Parts.Omleibe
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizDecay
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy ArtinGaloisProofs.OmegaIntegrability ArtinGalois.ThetaKernelLeibniz
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem dec (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) (hP : PullbackHasSum) {φ : Setup.Test (K := K) (N := N)} (η : X.ValuedDifferentialForm X.q)
    (hη : X.Closed false η) (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone)
    {C : Set X.H} (hCc : C ⊆ X.cone) (hC : IsCompact C) (M : ℕ) :
    ∃ c : ℝ, ∀ x' ∈ C, ∀ r : ℝ, 0 < r → ∀ (W : X.ι ⊕ Fin X.q → X.H × X.H) (y : X.H),
      ‖omW X φ η a a' (x, r • x') W‖ ≤ c * min r r⁻¹ ^ M * ∏ s, ‖W s‖ ∧
      ‖fderiv ℝ (fun y' => omW X φ η a a' (x, y') W) (r • x') y‖ ≤
        c * min r r⁻¹ ^ M * (∏ s, ‖W s‖) * ‖y‖ := by
  obtain ⟨P, hPol⟩ := (hP K N X).1
  have hθ : ∀ s t : X.δ, ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ C, ∀ r : ℝ, 0 < r → ∀ w : X.ι → X.H × X.H,
      ‖Θf X (αf X P φ a a' s t) w (r • y) x‖ ≤
        c * ((max 1 r) ^ (Fintype.card X.ι + 1) * max 1 r⁻¹) *
          (min r r⁻¹) ^ (M + (Fintype.card X.ι + 1) + (X.q + 2)) * ∏ i, ‖w i‖ ∧
      DifferentiableAt ℝ (fun y' => Θf X (αf X P φ a a' s t) w y' x) (r • y) ∧
      ‖fderiv ℝ (fun y' => Θf X (αf X P φ a a' s t) w y' x) (r • y)‖ ≤
        c * ((max 1 r) ^ (Fintype.card X.ι + 1) * max 1 r⁻¹) *
          (min r r⁻¹) ^ (M + (Fintype.card X.ι + 1) + (X.q + 2)) * ∏ i, ‖w i‖ := fun s t =>
    thDec X hD (good_of X hP hPol hφ a a' s t) (dom_of X hP hPol hφ a x hx) hC hCc _
  choose cθ hcθ0 hcθ using hθ
  obtain ⟨cη, hcη0, hcη⟩ := etaDec X hη a' hC hCc
  have hK00 : 0 ≤ ‖(cst X)⁻¹‖ := norm_nonneg _
  have hCθ0 : 0 ≤ ∑ s, ∑ t, cθ s t := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => hcθ0 s t
  refine ⟨(Fintype.card (Equiv.Perm (X.ι ⊕ Fin X.q)) : ℝ) * (2 * ‖(cst X)⁻¹‖ * cη * ∑ s, ∑ t, cθ s t),
    fun x' hx' r hr W y => ?_⟩
  have hrx : r • x' ∈ X.cone := smul_cone X hr (hCc hx')
  have hm0 : 0 ≤ min r r⁻¹ := le_min hr.le (inv_nonneg.2 hr.le)
  have hab := absorb hr M (Fintype.card X.ι + 1) (X.q + 2)
  have hW0 : 0 ≤ ∏ s, ‖W s‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hT : ∀ τ d s t, ‖ThetaWedgeTerm X P φ η a a' x W τ d s t (r • x')‖ ≤
        2 * ‖(cst X)⁻¹‖ * cη * cθ s t * (min r r⁻¹ ^ M * ∏ s, ‖W s‖) ∧
      DifferentiableAt ℝ (ThetaWedgeTerm X P φ η a a' x W τ d s t) (r • x') ∧
      ‖fderiv ℝ (ThetaWedgeTerm X P φ η a a' x W τ d s t) (r • x')‖ ≤
        2 * ‖(cst X)⁻¹‖ * cη * cθ s t * (min r r⁻¹ ^ M * ∏ s, ‖W s‖) := by
    intro τ d s t
    obtain ⟨he0, hed, he1⟩ := hcη x' hx' r hr (fun i => (W (τ (.inr i))).2) t
    obtain ⟨hθ0, hθd, hθ1⟩ := hcθ s t x' hx' r hr (wl X W τ)
    have hc0 := hcθ0 s t
    have hkK := k_le X τ d s
    have hfun : ThetaWedgeTerm X P φ η a a' x W τ d s t = fun y' =>
        ((cst X)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ) * sg X * (Pi.single d 1 : X.δ → ℂ) s) *
          (η y' a' (fun i => (W (τ (.inr i))).2) t * Θf X (αf X P φ a a' s t) (wl X W τ) y' x) := by
      funext y'; simp only [ThetaWedgeTerm, cw]; ring
    have hPr : 0 ≤ ∏ i, ‖(W (τ (.inr i))).2‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hPl : 0 ≤ ∏ i, ‖wl X W τ i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hPP : (∏ i, ‖wl X W τ i‖) * (∏ i, ‖(W (τ (.inr i))).2‖) ≤ ∏ s, ‖W s‖ := by
      rw [← prod_norm_inl_mul_prod_norm_inr X W τ]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun i _ => norm_snd_le _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hA := arith (n := Fintype.card X.ι + 1) (q := X.q + 1) (M := M) hcη0 hc0 hm0 hPl hPr hab hPP
    have hX : 0 ≤ cη * cθ s t * min r r⁻¹ ^ M * ∏ s, ‖W s‖ := by positivity
    have hd : DifferentiableAt ℝ (fun y' => η y' a' (fun i => (W (τ (.inr i))).2) t *
        Θf X (αf X P φ a a' s t) (wl X W τ) y' x) (r • x') := hed.mul hθd
    have hnorm := mul_fd hed hθd
    refine ⟨?_, ?_, ?_⟩
    · rw [hfun, norm_mul, norm_mul (η (r • x') a' (fun i => (W (τ (.inr i))).2) t)]
      calc _ ≤ ‖(cst X)⁻¹‖ * ((cη * max 1 r⁻¹ ^ (X.q + 1) * ∏ i, ‖(W (τ (.inr i))).2‖) *
            (cθ s t * ((max 1 r) ^ (Fintype.card X.ι + 1) * max 1 r⁻¹) *
              (min r r⁻¹) ^ (M + (Fintype.card X.ι + 1) + (X.q + 2)) * ∏ i, ‖wl X W τ i‖)) := by
            gcongr
        _ ≤ ‖(cst X)⁻¹‖ * (cη * cθ s t * min r r⁻¹ ^ M * ∏ s, ‖W s‖) := by gcongr
        _ ≤ 2 * (‖(cst X)⁻¹‖ * (cη * cθ s t * min r r⁻¹ ^ M * ∏ s, ‖W s‖)) := by
            linarith [mul_nonneg hK00 hX]
        _ = _ := by ring
    · rw [hfun]; exact hd.const_mul _
    · rw [hfun, (hd.hasFDerivAt.const_mul _).fderiv]
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      calc _ ≤ ‖(cst X)⁻¹‖ * (((cη * max 1 r⁻¹ ^ (X.q + 1) * ∏ i, ‖(W (τ (.inr i))).2‖) *
            (cθ s t * ((max 1 r) ^ (Fintype.card X.ι + 1) * max 1 r⁻¹) *
              (min r r⁻¹) ^ (M + (Fintype.card X.ι + 1) + (X.q + 2)) * ∏ i, ‖wl X W τ i‖)) +
            ((cθ s t * ((max 1 r) ^ (Fintype.card X.ι + 1) * max 1 r⁻¹) *
              (min r r⁻¹) ^ (M + (Fintype.card X.ι + 1) + (X.q + 2)) * ∏ i, ‖wl X W τ i‖) *
            (cη * max 1 r⁻¹ ^ (X.q + 1) * ∏ i, ‖(W (τ (.inr i))).2‖))) := by
            gcongr
            refine hnorm.trans ?_
            gcongr
        _ ≤ ‖(cst X)⁻¹‖ * ((cη * cθ s t * min r r⁻¹ ^ M * ∏ s, ‖W s‖) +
            (cη * cθ s t * min r r⁻¹ ^ M * ∏ s, ‖W s‖)) :=
            mul_le_mul_of_nonneg_left (add_le_add hA (by rw [mul_comm]; exact hA)) hK00
        _ = _ := by ring
  have hrep : ∀ y' ∈ X.cone, omW X φ η a a' (x, y') W =
      fun d => ∑ τ, ∑ s, ∑ t, ThetaWedgeTerm X P φ η a a' x W τ d s t y' :=
    fun y' hy' => funext fun d => repW X hP hPol hφ η a a' hx hy' W d
  have hsum : (∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q), ∑ s : X.δ, ∑ t : X.δ,
      2 * ‖(cst X)⁻¹‖ * cη * cθ s t * (min r r⁻¹ ^ M * ∏ s, ‖W s‖)) =
      (Fintype.card (Equiv.Perm (X.ι ⊕ Fin X.q)) : ℝ) * (2 * ‖(cst X)⁻¹‖ * cη * ∑ s, ∑ t, cθ s t) *
        min r r⁻¹ ^ M * ∏ s, ‖W s‖ := by
    have e : ∑ s : X.δ, ∑ t : X.δ, 2 * ‖(cst X)⁻¹‖ * cη * cθ s t * (min r r⁻¹ ^ M * ∏ s, ‖W s‖) =
        2 * ‖(cst X)⁻¹‖ * cη * (∑ s, ∑ t, cθ s t) * (min r r⁻¹ ^ M * ∏ s, ‖W s‖) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, e]
    ring
  have hc0 : 0 ≤ (Fintype.card (Equiv.Perm (X.ι ⊕ Fin X.q)) : ℝ) *
      (2 * ‖(cst X)⁻¹‖ * cη * ∑ s, ∑ t, cθ s t) * min r r⁻¹ ^ M * ∏ s, ‖W s‖ := by positivity
  refine ⟨?_, ?_⟩
  · rw [hrep _ hrx]
    refine (pi_norm_le_iff_of_nonneg hc0).2 fun d => ?_
    calc ‖∑ τ, ∑ s, ∑ t, ThetaWedgeTerm X P φ η a a' x W τ d s t (r • x')‖
        ≤ ∑ τ, ∑ s, ∑ t, ‖ThetaWedgeTerm X P φ η a a' x W τ d s t (r • x')‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun s _ => norm_sum_le _ _))
      _ ≤ _ := Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
          (hT τ d s t).1
      _ = _ := hsum
  · have heq : (fun y' => omW X φ η a a' (x, y') W) =ᶠ[nhds (r • x')]
        fun y' d => ∑ τ, ∑ s, ∑ t, ThetaWedgeTerm X P φ η a a' x W τ d s t y' :=
      Filter.eventuallyEq_of_mem ((cone_open X).mem_nhds hrx) hrep
    have hcomp : ∀ d, HasFDerivAt (fun y' => ∑ τ, ∑ s, ∑ t, ThetaWedgeTerm X P φ η a a' x W τ d s t y')
        (∑ τ, ∑ s, ∑ t, fderiv ℝ (ThetaWedgeTerm X P φ η a a' x W τ d s t) (r • x')) (r • x') := fun d =>
      HasFDerivAt.fun_sum fun τ _ => HasFDerivAt.fun_sum fun s _ => HasFDerivAt.fun_sum fun t _ =>
        (hT τ d s t).2.1.hasFDerivAt
    have hG := hasFDerivAt_pi.2 hcomp
    rw [heq.fderiv_eq, hG.fderiv]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc0 (norm_nonneg y))).2 fun d => ?_
    rw [ContinuousLinearMap.pi_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    calc ‖∑ τ, ∑ s, ∑ t, fderiv ℝ (ThetaWedgeTerm X P φ η a a' x W τ d s t) (r • x')‖
        ≤ ∑ τ, ∑ s, ∑ t, ‖fderiv ℝ (ThetaWedgeTerm X P φ η a a' x W τ d s t) (r • x')‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun s _ => norm_sum_le _ _))
      _ ≤ _ := Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
          (hT τ d s t).2.2
      _ = _ := hsum

end ArtinGaloisProofs.OmegaLeibnizDecay
