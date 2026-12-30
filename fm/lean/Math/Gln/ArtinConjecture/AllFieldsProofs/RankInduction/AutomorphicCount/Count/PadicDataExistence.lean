import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.PadicTransport.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem padExD_holds : PadExD := by
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hC h₁ hCW hDec G
  let _ := UnitaryBaseChange.DefiniteFrameBoxes.dS (↥k) n
  let _ := UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra (↥k) n
  obtain ⟨hn, hAF, -, hκ, hwt, hsplit, hpw₁, -, -, hW₀p, -⟩ := hC
  obtain ⟨E, dξ, ξ, e, Y, hok⟩ := hCW k n unr so p ι κ l W₀ hn hκ hwt hsplit hW₀p
  obtain ⟨-, d2, -, d4, -, -, -⟩ := hDec k n unr so w₁ h₁ hn (hsplit w₁ hpw₁)
  let τ :=
    (Matrix.reindexAlgEquiv (AutomorphyLiftingStatement.Ql p) (AutomorphyLiftingStatement.Ql p) e).toRingEquiv.toMonoidHom.comp ξ
  have hτ : ∀ g, τ g = Matrix.reindex e e (ξ g) := fun g => rfl
  have hτe : ∀ g r s, τ g r s = ξ g (e.symm r) (e.symm s) := fun g r s => rfl
  have hρ : ∀ γ, Y.val * (τ (UnitaryBaseChange.rationalUnitaryInclusion γ)).map ι = l.ρ γ * Y.val := by
    intro γ
    have h := hok.rat γ
    rw [hτ]
    exact h
  refine ⟨⟨E, hok.fin, τ, ArtinAllFieldsProofs.PadicTransport.trL ι τ Y i, ArtinAllFieldsProofs.PadicTransport.padicTransport_injective ι τ Y i hAF.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro y δ ⟨γ, rfl⟩ x
    exact ArtinAllFieldsProofs.PadicTransport.padicTransport_left_invariant ι τ Y i (UnitaryBaseChange.rationalUnitaryInclusion γ) (l.ρ γ) (hρ γ) y
      (fun x => ((hAF.2.1 (i y)).mp (LinearMap.mem_range_self i y)).1 γ x) x
  · intro y g x
    exact ArtinAllFieldsProofs.PadicTransport.padicTransport_right_equivariant ι τ Y i y (M.π g y) g (fun x => hAF.2.2 g y x) x
  · rintro f hf ⟨U, hU, hUf⟩
    obtain ⟨y, hy⟩ := (hAF.2.1 (ArtinAllFieldsProofs.PadicTransport.cF ι τ Y f)).mpr
      ⟨fun γ g => ArtinAllFieldsProofs.PadicTransport.cF_mul_left_eq_mulVec ι τ Y f (UnitaryBaseChange.rationalUnitaryInclusion γ) (l.ρ γ) (hρ γ) (fun x => hf _ ⟨γ, rfl⟩ x) g,
        ⟨U, hU, fun u hu g => ArtinAllFieldsProofs.PadicTransport.cF_mul_right_invariant ι τ Y f u (hUf u hu) g⟩⟩
    exact ⟨y, ArtinAllFieldsProofs.PadicTransport.padicTransport_eq_of_eq_complexForm ι τ Y i f y hy⟩
  · intro u hu r c
    rw [hτe]
    exact hok.int u ((G.hU' u).mp hu).2 _ _
  · intro u hu r c
    rw [hτe, G.hj]
    refine hok.int _ (fun w => ?_) _ _
    have hK : u ∈ SymplecticTransfer.IntegralGLSubgroup w₁ (Fin (2 * n + 1)) :=
      (Subgroup.closure_le _).mpr (fun g hg => hg.1) hu
    have h1 := (d4 u).mpr hK
    by_cases hw : w = w₁
    · subst hw; exact h1
    by_cases hw' : w = UnitaryLift.cP w₁
    · subst hw'
      have h2 := (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K_star w₁ _ h1
      have hu' := (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁ u).2
      have hs : star (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁ u).1 = (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁ u).1⁻¹ :=
        eq_inv_of_mul_eq_one_left hu'
      rw [hs, map_inv] at h2
      exact (Subgroup.inv_mem_iff _).mp h2
    · rw [d2 u w hw hw']
      exact Subgroup.one_mem _
  · intro g hg
    rw [hτ, hok.coefficientTrivialAwayFromP g hg]
    ext r s
    simp [Matrix.one_apply]
  · intro w₀ hw₀ h₀ a ha x hx y hy r s
    rw [hτe]
    exact hok.w0 w₀ hw₀ h₀ a ha x hx y hy _ _

end ArtinAllFieldsProofs.EligibleFormCount.Count
