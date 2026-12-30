import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.StokesStep
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)

lemma slotArguments_eq_update (e' : Fin X.q → X.H) (x0 y : X.H) (u : Fin X.q' → X.H) :
    RayFormVectors X b e' x0 y u =
      Function.update (Aof (radialIndex X b) (eb X b) (fun k => X.formDerivative x0 y (SplitVectorFamily e' u k))) (radialIndex X b) (fm X x0 y) := by
  funext i
  by_cases h : i = radialIndex X b
  · subst h
    simp only [Function.update_self, RayFormVectors, radialIndex, Equiv.apply_symm_apply, Sum.elim_inr]
  · rw [Function.update_of_ne h]
    have hi : i = b.symm (slotOf X ((eb X b).symm ⟨i, h⟩)) := by
      have := congrArg Subtype.val ((eb X b).apply_symm_apply ⟨i, h⟩)
      rw [coe_slotEquiv] at this; exact this.symm
    have hb : b i = slotOf X ((eb X b).symm ⟨i, h⟩) := by
      conv_lhs => rw [hi]
      rw [Equiv.apply_symm_apply]
    simp only [RayFormVectors, hb, Aof, h, dif_neg, not_false_eq_true]
    unfold slotOf SplitVectorFamily
    split_ifs <;> rfl

section ker
variable (h1a : T1a) (h1b : ThetaDecayAtZero) (hP : PullbackHasSum)
  {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
  {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ)

lemma ray_eq_pulledBackRayForm (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (e' : Fin X.q → X.H) {x0 y : X.H} (hx0 : x0 ∈ X.cone)
    (hy : y ∈ X.cone) (u : Fin X.q' → X.H) :
    ray (radialIndex X b) (X.frac P φ a a' v' v) (fm X x0 y) (RayFormVectors X b e' x0 y u) =
      PulledBackRayForm X b h1a h1b hP hPol hφ a a' v' v (x0, y) (SplitVectorFamily e' u) := by
  rw [pulledBackRayForm_apply X b h1a h1b hP hPol hφ a a' v' v (p := (x0, y)) ⟨hx0, hy⟩, slotArguments_eq_update, ray_update_self]
  rfl

set_option maxHeartbeats 800000 in
lemma raySimplex_eq_integral_pulledBackRayForm (z' : X.SimplexChains X.q) (hz' : ∀ c' ∈ z'.support, ∀ i, c'.2 i ∈ X.cone) (a' : FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ)
    {y : X.H} (hy : y ∈ X.cone) (u : Fin X.q' → X.H) :
    rayForm₂ X b φ z' y a' u v = z'.sum fun c' v' => (-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2)) *
      ∫ t in Setup.simp X.q, PulledBackRayForm X b h1a h1b hP hPol hφ c'.1 a' v' v (X.pt c'.2 t, y)
        (SplitVectorFamily (fun j => c'.2 j.succ - c'.2 0) u) := by
  rw [rayForm_eq]
  refine Finsupp.sum_congr fun c' hc' => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (simp_compact _).measurableSet fun t ht => ?_
  have hx0 := pt_mem X _ (hz' c' hc') t ht
  rw [G_eq X hP hPol hφ b c'.1 a' _ hx0 hy u (z' c') v, ray_eq_pulledBackRayForm X b h1a h1b hP hPol hφ _ a' _ v _ hx0 hy]

end ker

lemma int_deriv (hT : DifferentialFormLemmas) (R : HermitianPairSpace X → ℂ) (hR : ContDiffOn ℝ ∞ R (O2 X)) {m : ℕ} (y : Fin (m + 1) → X.H)
    (hy : ∀ i, y i ∈ X.cone) :
    ContDiffOn ℝ ∞ (fun x' => ∫ t in Setup.simp m, R (X.pt y t, x')) X.cone ∧
      ∀ x' ∈ X.cone, ∀ w, fderiv ℝ (fun x' => ∫ t in Setup.simp m, R (X.pt y t, x')) x' w =
        ∫ t in Setup.simp m, fderiv ℝ R (X.pt y t, x') ((0 : X.H), w) := by
  have hO := isOpen_pairDomain X
  have hcone := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  have hsm : MeasurableSet (Setup.simp m) := (simp_compact _).measurableSet
  have hpt : Continuous fun t : Fin m → ℝ => X.pt y t :=
    continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
  have hfeq : ∀ t, (fun x' => R (X.pt y t, x')) =
      fun x' => R ((X.pt y t, (0 : X.H)) + ContinuousLinearMap.inr ℝ X.H X.H x') := fun t => by
    funext x'; simp
  have hD := hT.2.2.2.1 X.H X.cone hcone ℂ (Fin m → ℝ) (volume.restrict (Setup.simp m))
    (fun x' t => R (X.pt y t, x')) ?_ ?_ ?_
  rotate_left
  · refine (ae_restrict_iff' hsm).2 (Filter.Eventually.of_forall fun t ht => ?_)
    exact hR.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x' hx' => ⟨pt_mem X y hy t ht, hx'⟩
  · intro x' hx'
    refine ContinuousOn.aestronglyMeasurable ?_ hsm
    exact hR.continuousOn.comp (hpt.continuousOn.prodMk continuousOn_const) fun t ht => ⟨pt_mem X y hy t ht, hx'⟩
  · intro x₀ hx₀ k
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcone x₀ hx₀
    have hcb : Metric.closedBall x₀ (ε / 2) ⊆ X.cone := fun z hz =>
      hball (Metric.closedBall_subset_ball (by linarith) hz)
    have hKc : IsCompact (Setup.simp m ×ˢ Metric.closedBall x₀ (ε / 2)) :=
      (simp_compact _).prod (isCompact_closedBall _ _)
    have hIt : ContinuousOn (iteratedFDeriv ℝ k R) (O2 X) :=
      (hR.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hO.uniqueDiffOn).congr
        fun z hz => (iteratedFDerivWithin_of_isOpen k hO hz).symm
    have hc2 : ContinuousOn (fun p : (Fin m → ℝ) × X.H => iteratedFDeriv ℝ k R (X.pt y p.1, p.2))
        (Setup.simp m ×ˢ Metric.closedBall x₀ (ε / 2)) :=
      hIt.comp ((hpt.comp continuous_fst).continuousOn.prodMk continuous_snd.continuousOn)
        fun p hp => ⟨pt_mem X y hy _ hp.1, hcb hp.2⟩
    obtain ⟨B1, hB1⟩ := hKc.exists_bound_of_continuousOn hc2
    refine ⟨fun _ => B1 * ‖ContinuousLinearMap.inr ℝ X.H X.H‖ ^ k, ?_, ?_⟩
    · have : IsFiniteMeasure (volume.restrict (Setup.simp m)) :=
        isFiniteMeasure_restrict.2 (simp_compact m).measure_lt_top.ne
      exact integrable_const _
    · filter_upwards [Metric.closedBall_mem_nhds x₀ (by linarith : 0 < ε / 2)] with x' hx'
      refine (ae_restrict_iff' hsm).2 (Filter.Eventually.of_forall fun t ht => ?_)
      rw [hfeq t]
      have hmem : (X.pt y t, (0 : X.H)) + ContinuousLinearMap.inr ℝ X.H X.H x' ∈ O2 X := by
        simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
        exact ⟨pt_mem X y hy t ht, hcb hx'⟩
      refine (norm_iteratedFDeriv_comp_affine_le R hO hR _ _ hmem k).trans ?_
      have h1 := hB1 (t, x') ⟨ht, hx'⟩
      simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  refine ⟨hD.1, fun x' hx' w => ?_⟩
  obtain ⟨hi, he⟩ := hD.2 x' hx'
  have he' : fderiv ℝ (fun x' => ∫ t in Setup.simp m, R (X.pt y t, x')) x' =
      ∫ t in Setup.simp m, fderiv ℝ (fun x' => R (X.pt y t, x')) x' := he
  have hi' : Integrable (fun t => fderiv ℝ (fun x' => R (X.pt y t, x')) x') (volume.restrict (Setup.simp m)) := hi
  rw [he', ContinuousLinearMap.integral_apply hi']
  refine setIntegral_congr_fun hsm fun t ht => ?_
  have hd : DifferentiableAt ℝ R (X.pt y t, x') :=
    (hR.contDiffAt (hO.mem_nhds (show (X.pt y t, x') ∈ O2 X from ⟨pt_mem X y hy t ht, hx'⟩))).differentiableAt
      (by simp)
  have hc : HasFDerivAt (fun x' : X.H => (X.pt y t, x')) (ContinuousLinearMap.inr ℝ X.H X.H) x' :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hcomp := hd.hasFDerivAt.comp x' hc
  rw [show (fun x' => R (X.pt y t, x')) = R ∘ (fun x' : X.H => (X.pt y t, x')) from rfl, hcomp.fderiv]
  simp

end ArtinGaloisProofs.RayFormClosedness
