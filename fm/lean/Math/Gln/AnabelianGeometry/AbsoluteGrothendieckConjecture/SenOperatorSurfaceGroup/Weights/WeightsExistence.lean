import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsExist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.CohomologyWeightsExistence

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem exists_hasCohomologyWeights_of_preservesSubgroupChar (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hyp : GalHypS p H0 F ρ)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) (ψ : V →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p V ψ)
    (hKH : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
        PreservesSubgroupChar p ρ H V ψ) :
    ∃ (d : ℕ) (ks : Fin d → ℤ), HasCohomologyWeights p ρ V ψ d ks := by
  classical
  obtain ⟨H, hHo, hHH0, hK⟩ := hKH
  have hG1 := hyp.2.2.2.2.2
  obtain ⟨hlc, n, hn⟩ := hψ
  set U := characterKerInAmbient V ψ with hU_def
  have hUV : U ≤ V := characterKerInAmbient_le V ψ
  have hUo : IsOpen (U : Set F) := characterKerInAmbient_open hV hlc
  have hNU := characterKerInAmbient_normal V ψ
  have hψU : ∀ u : U, ψ ⟨u, hUV u.2⟩ = 1 := fun u => (characterKerInAmbient_mem V ψ _).1 u.2
  have hψN : ∀ m ∈ U.subgroupOf V, ψ m = 1 :=
    fun m hm => (characterKerInAmbient_mem V ψ m).1 (Subgroup.mem_subgroupOf.mp hm)
  have : CompactSpace V :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen V hV).isCompact
  have hNo : IsOpen ((U.subgroupOf V : Subgroup V) : Set V) := hUo.preimage continuous_subtype_val
  have : Finite (V ⧸ U.subgroupOf V) := Subgroup.quotient_finite_of_isOpen _ hNo
  let _ : Fintype (V ⧸ U.subgroupOf V) := Fintype.ofFinite _
  have : FiniteDimensional ℂ_[p] (continuousHomSubmodule p U) :=
    (show continuousHomSubmodule p U = ContinuousPadicComplexHoms p U from Submodule.ext fun _ => Iff.rfl) ▸ AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd (p := p) ρ hyp U hUo
  obtain ⟨H1, hH1o, _, hH1K, hdec⟩ := hG1 U hUo
  set H2 := H ⊓ H1 ⊓ cyclotomicCongruenceSubgroupSucc p n with hH2
  have hm : ∀ σ : padicInertiaSubgroup p, σ ∈ H2 → σ ∈ H ∧ σ ∈ H1 ∧ σ ∈ cyclotomicCongruenceSubgroupSucc p n := by
    intro σ hσ
    simp only [hH2, Subgroup.mem_inf] at hσ
    exact ⟨hσ.1.1, hσ.1.2, hσ.2⟩
  have hH2o : IsOpen (H2 : Set (padicInertiaSubgroup p)) := by
    simp only [hH2, Subgroup.coe_inf]
    exact (hHo.inter hH1o).inter (cyclotomicCongruenceSubgroupSucc_open p n)
  have hH2H0 : H2 ≤ H0 := fun σ hσ => hHH0 (hm σ hσ).1
  have hK2 : PreservesSubgroupChar p ρ H2 V ψ :=
    ⟨fun σ hσ => hK.1 σ (hm _ hσ).1, fun σ hσ => hK.2 σ (hm _ hσ).1⟩
  obtain ⟨d, fi, ks, hfW, hfE, hfli, hfspan⟩ := exists_eigenvector_basis_homPsiPart hNU ψ hψN ρ H1 H2 hdec
    (fun σ hσ => (hm _ hσ).2.1) (fun σ hσ => hK.1 σ (hm _ hσ).1)
    (fun σ hσ => hH1K σ (hm _ hσ).2.1) (fun σ hσ => hK.2 σ (hm _ hσ).1)
  have hres := crossedHom_restriction_iso_psiPart p F V U hUV hV hUo hNU ψ ⟨hlc, n, hn⟩ hψU
  choose φs hφZ hφU using fun i => hres.2 (fi i) (hfW i).1 (hfW i).2
  refine ⟨d, ks, H2, hH2o, hH2H0, hK2, φs, hφZ, fun c hc => ?_, fun f hf => ?_,
    fun σ hσ i => ?_⟩
  · have hZ : (∑ i, c i • φs i) ∈ crossedHomSubmodule p V ψ :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hφZ i))
    have h0 := (hres.1 _ hZ).2 hc
    have hsum : ∑ i, c i • fi i = 0 := by
      funext u
      have := h0 u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφU] at this
      simpa [Finset.sum_apply] using this
    funext i
    exact Fintype.linearIndependent_iff.mp hfli c hsum i
  · obtain ⟨c, hc⟩ := hfspan _ (crossedHom_restrict_mem_homPsiPart hUV hNU ψ hψU hf)
    refine ⟨c, (hres.1 _ ((crossedHomSubmodule p V ψ).sub_mem hf
      (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hφZ i))))).1 (fun u => ?_)⟩
    have := congrFun hc u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφU, this, sub_self]
  · have hfix : ∀ v : V, (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) = ψ v := fun v =>
      cyclotomicCongruenceSubgroupSucc_fix p n _ (hm _ hσ).2.2 _ (by rw [← Units.val_pow_eq_pow_val, hn v, Units.val_one])
    refine tw_B hUV hV hUo ψ ρ σ (ks i) (hK.1 σ (hm _ hσ).1) (hH1K σ (hm _ hσ).2.1)
      (hK.2 σ (hm _ hσ).1) hfix (hφZ i) (fun u h => ?_)
    rw [hφU i ⟨_, h⟩, hφU i u]
    exact (hfE i).2 σ hσ u h

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.CohomologyWeightsExistence
