import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.DerivativeIntegrable
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

theorem rayFormClosed_of (hH : ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth) : RayFormClosed := by
  intro hT h1a h1b h2 hP K _ _ N X b φ z' β hφ hz' hs hv a' x hx
  obtain ⟨P, hPol⟩ := (hP K N X).1
  have hO := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  have hd : DifferentiableAt ℝ (β · a') x := ((hs a').contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  refine ContinuousAlternatingMap.ext fun U => ?_
  refine vec_ext X _ _ fun w => ?_
  rw [show ((0 : X.H [⋀^Fin (X.q' + 1)]→L[ℝ] (X.δ → ℂ)) U) = 0 from rfl, zero_dotProduct]
  let Lw : (X.δ → ℂ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun p => p ⬝ᵥ w
      map_add' := fun p p' => add_dotProduct p p' w
      map_smul' := fun r p => smul_dotProduct r p w }
  change Lw (extDeriv (β · a') x U) = 0
  have key : ∀ (W : Fin X.q' → X.H) (u : X.H), Lw (fderiv ℝ (fun y => β y a' W) x u) =
      ∑ c ∈ z'.support, (-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2)) * ∫ t in Setup.simp X.q,
        fderiv ℝ (fun p => PulledBackRayForm X b h1a h1b hP hPol hφ c.1 a' (z' c) w p (SplitVectorFamily (fun j => c.2 j.succ - c.2 0) W))
          (X.pt c.2 t, x) ((0 : X.H), u) := by
    intro W u
    have hf : DifferentiableAt ℝ (fun y => β y a' W) x := by
      have h0 := ((ContinuousAlternatingMap.apply ℝ X.H (X.δ → ℂ) W).contDiff.comp_contDiffOn (hs a')).contDiffAt
        (hO.mem_nhds hx)
      exact h0.differentiableAt (by simp)
    have e1 : Lw (fderiv ℝ (fun y => β y a' W) x u) = fderiv ℝ (fun y => β y a' W ⬝ᵥ w) x u := by
      rw [show (fun y => β y a' W ⬝ᵥ w) = Lw ∘ (fun y => β y a' W) from rfl,
        (Lw.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
      rfl
    rw [e1]
    have e2 : (fun y => β y a' W ⬝ᵥ w) =ᶠ[𝓝 x] fun y => ∑ c ∈ z'.support,
        (-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2)) * ∫ t in Setup.simp X.q,
          PulledBackRayForm X b h1a h1b hP hPol hφ c.1 a' (z' c) w (X.pt c.2 t, y) (SplitVectorFamily (fun j => c.2 j.succ - c.2 0) W) := by
      filter_upwards [hO.mem_nhds hx] with y hy
      rw [hv y hy a' W w, raySimplex_eq_integral_pulledBackRayForm X b h1a h1b hP hPol hφ z' hz'.1 a' w hy W]
      rfl
    have hID := fun c (hc : c ∈ z'.support) => int_deriv X hT
      (fun p => PulledBackRayForm X b h1a h1b hP hPol hφ c.1 a' (z' c) w p (SplitVectorFamily (fun j => c.2 j.succ - c.2 0) W))
      (contDiffOn_Om_apply X b h1a h1b hP hPol hφ hH h2 c.1 a' (z' c) w _) c.2 (hz'.1 c hc)
    have hGd : ∀ c ∈ z'.support, DifferentiableAt ℝ (fun y => ∫ t in Setup.simp X.q,
        PulledBackRayForm X b h1a h1b hP hPol hφ c.1 a' (z' c) w (X.pt c.2 t, y) (SplitVectorFamily (fun j => c.2 j.succ - c.2 0) W)) x :=
      fun c hc => (((hID c hc).1).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    rw [e2.fderiv_eq, fderiv_fun_sum (fun c hc => (hGd c hc).const_mul _), ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [fderiv_const_mul (hGd c hc), ContinuousLinearMap.smul_apply, smul_eq_mul, (hID c hc).2 x hx u]
  rw [extDeriv_apply hd U, map_sum]
  simp only [map_zsmul, key]
  have hcore := core X hT.1 (fun a v' => PulledBackRayForm X b h1a h1b hP hPol hφ a a' v' w)
    (fun a v' => contDiffOn_pulledBackRayForm X b h1a h1b hP hPol hφ hH h2 a a' v' w)
    (fun a v' p hp => extDeriv_pulledBackRayForm X b h1a h1b hP hPol hφ h2 a a' v' w hp)
    (fun a v₁ v₂ p W hp => Om_add_vector X b h1a h1b hP hPol hφ a a' v₁ v₂ w hp.1 hp.2 W)
    (fun a c v₁ p W hp => Om_smul_vector X b h1a h1b hP hPol hφ a a' c v₁ w hp.1 hp.2 W)
    (fun a g u0 hu0 x0 x hx0 hx v' W => Om_equivariant X b h1a h1b hP hPol hφ a a' g hu0 hx0 hx v' w W)
    z' hz'.1 hz'.2 hx U
  rw [Finsupp.sum] at hcore
  have hint : ∀ c ∈ z'.support, ∀ k : Fin (X.q' + 1), IntegrableOn (fun t =>
      fderiv ℝ (fun p => PulledBackRayForm X b h1a h1b hP hPol hφ c.1 a' (z' c) w p
        (SplitVectorFamily (fun j => c.2 j.succ - c.2 0) (Fin.removeNth k U))) (X.pt c.2 t, x) ((0 : X.H), U k)) (Setup.simp X.q) :=
    fun c hc k => term_int X b h1a h1b hP hPol hφ hH h2 c.1 a' (z' c) w _ c.2 (hz'.1 c hc) hx _
  have e3 : ∀ c ∈ z'.support, (∫ t in Setup.simp X.q, ∑ k : Fin (X.q' + 1), (-1 : ℂ) ^ k.val *
      fderiv ℝ (fun p => PulledBackRayForm X b h1a h1b hP hPol hφ c.1 a' (z' c) w p
        (SplitVectorFamily (fun j => c.2 j.succ - c.2 0) (Fin.removeNth k U))) (X.pt c.2 t, x) ((0 : X.H), U k)) =
      ∑ k : Fin (X.q' + 1), (-1 : ℂ) ^ k.val * ∫ t in Setup.simp X.q,
        fderiv ℝ (fun p => PulledBackRayForm X b h1a h1b hP hPol hφ c.1 a' (z' c) w p
          (SplitVectorFamily (fun j => c.2 j.succ - c.2 0) (Fin.removeNth k U))) (X.pt c.2 t, x) ((0 : X.H), U k) := by
    intro c hc
    rw [integral_finsetSum _ (fun k _ => (hint c hc k).const_mul _)]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  rw [Finset.sum_congr rfl e3] at hcore
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e4 : ∀ c ∈ z'.support, (∑ k : Fin (X.q' + 1), (-1 : ℂ) ^ k.val *
      ((-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2)) * ∫ t in Setup.simp X.q,
        fderiv ℝ (fun p => PulledBackRayForm X b h1a h1b hP hPol hφ c.1 a' (z' c) w p
          (SplitVectorFamily (fun j => c.2 j.succ - c.2 0) (Fin.removeNth k U))) (X.pt c.2 t, x) ((0 : X.H), U k))) =
      (-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2)) * ∑ k : Fin (X.q' + 1), (-1 : ℂ) ^ k.val *
        ∫ t in Setup.simp X.q, fderiv ℝ (fun p => PulledBackRayForm X b h1a h1b hP hPol hφ c.1 a' (z' c) w p
          (SplitVectorFamily (fun j => c.2 j.succ - c.2 0) (Fin.removeNth k U))) (X.pt c.2 t, x) ((0 : X.H), U k) := by
    intro c _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl e4, ← Finset.mul_sum, hcore, mul_zero]

end ArtinGaloisProofs.RayFormClosedness

theorem ArtinGalois.RayForm.rayFormClosedOfTheta_holds : ArtinGalois.RayForm.RayFormClosedOfTheta := by
  unfold ArtinGalois.RayForm.RayFormClosedOfTheta
  intro _ hH
  exact ArtinGaloisProofs.RayFormClosedness.rayFormClosed_of hH
