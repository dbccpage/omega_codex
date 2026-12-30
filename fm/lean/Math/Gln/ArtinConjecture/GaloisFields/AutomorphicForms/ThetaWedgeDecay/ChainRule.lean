import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaWedgeDecay.ThetaCoefficient
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizDecay
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy ArtinGaloisProofs.OmegaIntegrability ArtinGalois.ThetaKernelLeibniz
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

abbrev PointWithPairFamily : Type := X.H × (X.ι → X.H × X.H)

def Ψj (x : X.H) (q : PointWithPairFamily X) : E3 X := Ψ3 X q.2 (x, q.1)

lemma contDiff_psi_j (x : X.H) : ContDiff ℝ ∞ (Ψj X x) := by
  have hy : ∀ σ a b, ContDiff ℝ ∞ fun q : PointWithPairFamily X => hm (q.1 σ) a b := fun σ a b =>
    (contDiff_hm_entry₂ X σ a b).comp contDiff_fst
  have hw1 : ∀ i σ a b, ContDiff ℝ ∞ fun q : PointWithPairFamily X => hm ((q.2 i).1 σ) a b := fun i σ a b =>
    (contDiff_hm_entry₂ X σ a b).comp (((contDiff_apply ℝ (X.H × X.H) i).comp contDiff_snd).fst)
  have hw2 : ∀ i σ a b, ContDiff ℝ ∞ fun q : PointWithPairFamily X => hm ((q.2 i).2 σ) a b := fun i σ a b =>
    (contDiff_hm_entry₂ X σ a b).comp (((contDiff_apply ℝ (X.H × X.H) i).comp contDiff_snd).snd)
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [Setup.form, Matrix.of_apply]
    split_ifs
    · exact (hy _ _ _).mul contDiff_const
    · exact contDiff_const
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
    simp only [Setup.formDerivative, Matrix.mul_apply]
    split_ifs
    · exact contDiff_const.sub ((hy _ _ _).mul (ContDiff.sum fun c _ =>
        (ContDiff.sum fun e _ => contDiff_const.mul (hw1 _ _ _ _)).mul contDiff_const))
    · exact contDiff_const
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
    simp only [Setup.formDerivative, Matrix.mul_apply]
    split_ifs
    · exact ((hw2 _ _ _ _).mul contDiff_const).sub ((hy _ _ _).mul contDiff_const)
    · exact contDiff_const

lemma Ψj_bd (x : X.H) {C : Set X.H} (hC : IsCompact C) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ C,
    ∀ w : X.ι → X.H × X.H, (∀ i, ‖w i‖ ≤ 1) →
      ‖Ψj X x (y, w)‖ ≤ B ∧ ‖fderiv ℝ (Ψj X x) (y, w)‖ ≤ B := by
  have hS : IsCompact (C ×ˢ closedBall (0 : X.ι → X.H × X.H) 1) := hC.prod (isCompact_closedBall _ _)
  obtain ⟨B, hB0, hB⟩ := bd_iter isOpen_univ (contDiff_psi_j X x).contDiffOn hS (Set.subset_univ _) 1
  refine ⟨B, hB0, fun y hy w hw => ?_⟩
  have hmem : (y, w) ∈ C ×ˢ closedBall (0 : X.ι → X.H × X.H) 1 :=
    ⟨hy, by rw [mem_closedBall_zero_iff]; exact (pi_norm_le_iff_of_nonneg zero_le_one).2 hw⟩
  refine ⟨?_, ?_⟩
  · have h := hB _ hmem 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero] at h
  · have h := hB _ hmem 1 le_rfl
    rwa [norm_iteratedFDeriv_one] at h

lemma hasFDerivAt_psij_left (x y : X.H) (w : X.ι → X.H × X.H) :
    HasFDerivAt (fun y' => Ψj X x (y', w))
      ((fderiv ℝ (Ψj X x) (y, w)).comp (ContinuousLinearMap.inl ℝ X.H (X.ι → X.H × X.H))) y :=
  by
  have h := (((contDiff_psi_j X x).differentiable (by simp)) (y, w)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) y w)
  exact h

lemma hasD {α : Frac X.ι} {x y : X.H} {r : ℝ} (hr : 0 < r) (w : X.ι → X.H × X.H)
    (hTd : DifferentiableAt ℝ (T X α) (ThetaPieceScaling X r (Ψj X x (y, w)))) :
    HasFDerivAt (fun y' => Θf X α w y' x) ((((max 1 r : ℝ) : ℂ) ^ Fintype.card X.ι) •
      ((fderiv ℝ (T X α) (ThetaPieceScaling X r (Ψj X x (y, w)))).comp ((ThetaPieceScaling X r).comp
        (((fderiv ℝ (Ψj X x) (y, w)).comp (ContinuousLinearMap.inl ℝ X.H (X.ι → X.H × X.H))).comp
          (r⁻¹ • ContinuousLinearMap.id ℝ X.H))))) (r • y) := by
  have e : (fun y' => Θf X α w y' x) =
      fun y' => (((max 1 r : ℝ) : ℂ) ^ Fintype.card X.ι) * T X α (ThetaPieceScaling X r (Ψj X x (r⁻¹ • y', w))) := by
    funext y'
    have h := Θf_eq X α w r (r⁻¹ • y') x
    rw [smul_inv_smul₀ hr.ne'] at h
    exact h
  rw [e]
  have h1 : HasFDerivAt (fun y' : X.H => r⁻¹ • y') (r⁻¹ • ContinuousLinearMap.id ℝ X.H) (r • y) :=
    (hasFDerivAt_id _).const_smul r⁻¹
  have h2 : HasFDerivAt (fun y' => Ψj X x (y', w))
      ((fderiv ℝ (Ψj X x) (y, w)).comp (ContinuousLinearMap.inl ℝ X.H (X.ι → X.H × X.H))) (r⁻¹ • r • y) := by
    rw [inv_smul_smul₀ hr.ne']; exact hasFDerivAt_psij_left X x y w
  have h3 := h2.comp (r • y) h1
  have h4 := (ThetaPieceScaling X r).hasFDerivAt.comp (r • y) h3
  have h5 : HasFDerivAt (T X α) (fderiv ℝ (T X α) (ThetaPieceScaling X r (Ψj X x (y, w))))
      (ThetaPieceScaling X r (Ψj X x (r⁻¹ • r • y, w))) := by
    rw [inv_smul_smul₀ hr.ne']; exact hTd.hasFDerivAt
  exact (h5.comp (r • y) h4).const_mul _

end ArtinGaloisProofs.OmegaLeibnizDecay
