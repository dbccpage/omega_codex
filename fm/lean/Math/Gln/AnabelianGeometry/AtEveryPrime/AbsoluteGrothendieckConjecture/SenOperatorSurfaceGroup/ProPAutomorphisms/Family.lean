import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.ProPAutomorphisms.Family
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.ProPAutomorphisms.Continuity

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fam_main_atEveryPrime (hMatchingFunctoriality : AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.NonEigenvectorNeighborhoodBound p) : AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceFamilyHypothesesAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hG d hd
  have hcont : ∀ σ : H0, Continuous (ρ σ) := fun σ => (pro_main_atEveryPrime p H0 F ρ hG σ).1
  obtain ⟨-, hH0, hF, hfr, hAct, -⟩ := hG
  by_contra hcon
  push Not at hcon
  apply hd
  intro V hV hdV
  obtain ⟨⟨h, π, hπ, hsurj, hrep⟩, -⟩ :=
    (surfaceGroupSecondMoment_holds p F (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hF hfr) V hV).1
  obtain ⟨W, hWo, hWV, hWN, hWπ⟩ := exists_open_subgroup_norm_chart_le p hF hfr V hV π hπ
  refine ⟨fhH p H0 ρ W, isOpen_trivialModSubgroup p hH0 hAct hWo, fun τ hτ => hτ.1, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨hτ, -, h2⟩ := hσ
    exact keeps_of_inv_mul_mem₂ hWV (ρ σ) h2
  · intro σ hσ
    obtain ⟨hτ, h1, h2⟩ := hσ
    have h1' : AbsoluteGrothendieck.SenOperatorFreeProP.cyclotomicCharPadicInt₃ p σ ∈ U2 p := h1
    have h2' : ∀ x : F, x⁻¹ * ρ σ x ∈ W := h2
    have hI : σ ∈ AbsoluteGrothendieck.SenOperatorFreeProP.NearIdentityGaloisElements p ρ := ⟨h1', fun x => hWN (h2' x)⟩
    have hZ := hcon σ hI
    set T : MulAut F := ρ σ with hTdef
    have hT : Continuous T := hcont σ
    have hK : Keeps T V := keeps_of_inv_mul_mem₂ hWV T h2'
    have hsmall : ∀ i, ∀ x ∈ V, ‖π i (T x) - π i x‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
      intro i x hx
      have hm := (hπ i).2 x hx (x⁻¹ * T x) (hWV (h2' x))
      rw [mul_inv_cancel_left] at hm
      rw [hm, add_sub_cancel_left]
      exact hWπ _ (h2' x) i
    obtain ⟨L, hL⟩ := exists_chart_coords_eq_one_add_sq_smul p hπ hsurj hrep T hT hK hsmall
    have hit : ∀ m : ℕ, ∀ x ∈ V,
        (fun i => π i ((T ^ m) x)) = (One p 2 L ^ m) (fun i => π i x) := by
      intro m
      induction m with
      | zero => intro x _; simp
      | succ m ih =>
        intro x hx
        rw [pow_succ T m, MulAut.mul_apply, ih (T x) ((hK x).mpr hx), pow_succ (One p 2 L) m,
          Module.End.mul_apply]
        exact congrArg _ (hL x hx)
    by_contra hns
    have hne : ¬ Eig p (One p 2 L) (fun i => π i d) := by
      rintro ⟨u, hu⟩
      apply hns
      refine ⟨u, fun lam hlam => ?_⟩
      obtain ⟨c, hc⟩ := hrep lam hlam
      rw [hc _ ((hK d).2 hdV), hc d hdV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h5 := congrFun (hL d hdV) i
      rw [hu] at h5
      simp only [Pi.smul_apply, smul_eq_mul] at h5
      rw [h5]
      ring
    have hall := not_eigenvector_pow_of_not_eigenvector₂ p hMatchingFunctoriality L _ hne
    obtain ⟨j, u, -, he⟩ := hZ V hV hdV
    apply hall j
    refine ⟨u, ?_⟩
    rw [← hit (p ^ j) d hdV]
    funext i
    exact he (π i) (hπ i)

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms
