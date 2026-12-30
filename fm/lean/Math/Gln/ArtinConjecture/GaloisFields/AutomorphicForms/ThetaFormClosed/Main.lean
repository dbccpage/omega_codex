import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormClosed.PullbackSmooth
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology Set
open scoped Classical ContDiff ComplexOrder
noncomputable section
open ArtinGalois.Z ArtinGaloisProofs.ThetaSmoothness ArtinGaloisProofs.OmegaLeibnizTheta

theorem ArtinGalois.ThetaKernelLeibniz.thClN_holds : ArtinGalois.ThetaKernelLeibniz.ThetaClosedOfConvergence := by
  unfold ArtinGalois.ThetaKernelLeibniz.ThetaClosedOfConvergence
  exact ArtinGaloisProofs.OmegaLeibnizTheta.thCl

theorem ArtinGalois.ThetaKernelLeibniz.thetaKernelSmooth_holds : ArtinGalois.ThetaKernelLeibniz.ThetaKernelSmooth := by
  unfold ArtinGalois.ThetaKernelLeibniz.ThetaKernelSmooth
  intro hD h1a hPS K _ _ N X φ hφ a a'
  obtain ⟨P, hP⟩ := (hPS K N X).1
  have hα : ∀ b b', Good (als X P φ a a' b b') := fun b b' => ((hPS K N X).2 P φ a a' _ _ hP hφ).1
  exact ⟨pull X h1a P φ a a' hα, pull_smooth X hD h1a hPS P hP φ hφ a a' hα,
    fun p hp W => pull_hasSum X h1a hPS P hP φ hφ a a' hα hp W⟩

theorem ArtinGalois.ThetaKernelLeibniz.kerCl_holds : ArtinGalois.ThetaKernelLeibniz.KerCl := by
  unfold ArtinGalois.ThetaKernelLeibniz.KerCl
  intro hCl hD h1a hPS K _ _ N X φ hφ a a' T _ hsum p hp
  obtain ⟨P, hP⟩ := (hPS K N X).1
  have hα : ∀ b b', Good (als X P φ a a' b b') := fun b b' => ((hPS K N X).2 P φ a a' _ _ hP hφ).1
  have hdom : ∀ q ∈ X.cone ×ˢ X.cone, fF X q ∈ Dom X.ι := fun q hq =>
    (((hPS K N X).2 P φ a a' 0 0 hP hφ).2 q.1 hq.1 q.2 hq.2).1
  haveI := iota_ne X
  have heq : T =ᶠ[𝓝 p] pull X h1a P φ a a' hα := by
    filter_upwards [(isOpen_cone_prod_cone X).mem_nhds hp] with q hq
    ext W' : 1
    have h1 := hsum q hq (fun i => W' (Fintype.equivFin X.ι i))
    have h2 := pull_hasSum X h1a hPS P hP φ hφ a a' hα hq (fun i => W' (Fintype.equivFin X.ι i))
    simp only [Equiv.apply_symm_apply] at h1 h2
    exact h1.unique h2
  rw [heq.extDeriv_eq]
  have hω : DifferentiableAt ℝ (ThetaAlternatingForm h1a (als X P φ a a') hα (sg X) (Fintype.equivFin X.ι)) (fF X p) :=
    ((Th_smooth h1a hD _ hα _ _).differentiableOn (by simp)).differentiableAt (dom_open.mem_nhds (hdom p hp))
  have hf : ContDiffAt ℝ 2 (fF X) p :=
    ((contDiffOn_fF X).contDiffAt ((isOpen_cone_prod_cone X).mem_nhds hp)).of_le two_le_infty
  have hr : minSmoothness ℝ 2 ≤ 2 := by rw [minSmoothness_of_isRCLikeNormedField]
  have hpb := extDeriv_pullback hω hf hr
  show extDeriv (fun x => (ThetaAlternatingForm h1a (als X P φ a a') hα (sg X) (Fintype.equivFin X.ι) (fF X x)).compContinuousLinearMap
    (fderiv ℝ (fF X) x)) p = 0
  rw [hpb, Th_closed hCl h1a hD _ hα _ _ (hdom p hp)]
  ext v
  simp
