import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.RestrictionIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.CharacterKernel

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.LargeGenusSubgroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem card_weights_le_finrank_isotypic_eigenspace (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hyp : GalHypS p H0 F ρ) (V : Subgroup F) (hV : IsOpen (V : Set F))
    (ψ : V →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p V ψ) (m : ℕ) (ks : Fin m → ℤ)
    (hW : HasCohomologyWeights p ρ V ψ m ks) :
    ∃ M : Subgroup F, IsOpen (M : Set F) ∧ M.Normal ∧ M ≤ V ∧ (∀ v : V, (v : F) ∈ M → ψ v = 1) ∧
      ∃ Th, ThSpec p ρ M Th ∧ ∀ k : ℤ, Fintype.card {i // ks i = k} ≤ Module.finrank ℂ_[p]
        (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) := by
  classical
  obtain ⟨H, hHo, hHH0, hK, φ, hφZ, hφli, -, hφtw⟩ := hW
  have hlc := hψ.1
  set U := characterKerInAmbient V ψ with hU_def
  have hUV : U ≤ V := characterKerInAmbient_le V ψ
  have hUo : IsOpen (U : Set F) := characterKerInAmbient_open hV hlc
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set M := U.normalCore with hM_def
  have hMo : IsOpen (M : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen hUo))
  have hMn : M.Normal := Subgroup.normalCore_normal U
  have hMU : M ≤ U := U.normalCore_le
  have hMV : M ≤ V := hMU.trans hUV
  have hψM : ∀ v : V, (v : F) ∈ M → ψ v = 1 := fun v hv => (characterKerInAmbient_mem V ψ v).1 (hMU hv)
  obtain ⟨Th, -, hTh, -⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.Top.surfaceSenConjOperatorsExist_unconditional p H0 F ρ hyp M hMn hMo 1
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M) := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd (p := p) ρ hyp M hMo
  obtain ⟨H1, hH1o, -, hH1K, -⟩ := hyp.2.2.2.2.2 M hMo
  refine ⟨M, hMo, hMn, hMV, hψM, Th, hTh, fun k => ?_⟩
  have hone : ∀ i, φ i 1 = 0 := by
    intro i
    have := (hφZ i).2 1 1
    simpa using this
  let f : Fin m → ContinuousPadicComplexHoms p M := fun i => ⟨fun x => φ i ⟨x, hMV x.2⟩,
    (hφZ i).1.comp (Continuous.subtype_mk continuous_subtype_val _), fun x y => by
      have := (hφZ i).2 ⟨x, hMV x.2⟩ ⟨y, hMV y.2⟩
      rw [hψM ⟨x, hMV x.2⟩ x.2, Units.val_one, one_mul] at this
      exact this⟩
  have hres := crossedHom_restriction_iso_psiPart p F V M hMV hV hMo (fun v _ u hu => hMn.conj_mem u hu v) ψ hψ
    (fun u => hψM _ u.2)
  have lif : LinearIndependent ℂ_[p] f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hZ : (∑ i, c i • φ i) ∈ crossedHomSubmodule p V ψ :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hφZ i))
    have := hφli c ((hres.1 _ hZ).1 (fun u => by
      have h1 := congrFun (congrArg Subtype.val hc) u
      simpa [f, Finset.sum_apply] using h1))
    exact fun i => congrFun this i
  have li2 : LinearIndependent ℂ_[p] (fun i : {i // ks i = k} => f i) :=
    lif.comp _ Subtype.val_injective
  rw [← finrank_span_eq_card li2]
  refine Submodule.finrank_mono ?_
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    refine hTh (H ⊓ H1) k _ (by rw [Subgroup.coe_inf]; exact hHo.inter hH1o)
      (fun σ hσ => hHH0 hσ.1) (fun σ hσ => hH1K σ hσ.2) ⟨(f i).2, ?_⟩
    intro σ hσ u h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hφtw σ hσ.1 i)
    have h2 := congrFun hc ⟨u, hMV u.2⟩
    have h3 : ρ σ ((⟨u, hMV u.2⟩ : V) : F) ∈ V := hMV h
    simp only [Pi.smul_apply, hψM ⟨u, hMV u.2⟩ u.2, Units.val_one, sub_self, smul_zero, twistedEquivarianceDefect] at h2
    rw [dif_pos h3, i.2] at h2
    exact (sub_eq_zero.1 h2.symm)
  · intro v x y hxy
    show φ i ⟨y, hMV y.2⟩ = (ψ v : ℂ_[p]) * φ i ⟨x, hMV x.2⟩
    have e : (⟨y, hMV y.2⟩ : V) = v * (⟨x, hMV x.2⟩ * v⁻¹) := Subtype.ext (by
      rw [hxy]; simp [mul_assoc])
    have h1 := (hφZ i).2 v v⁻¹
    rw [mul_inv_cancel, hone] at h1
    rw [e, (hφZ i).2, (hφZ i).2, hψM ⟨x, hMV x.2⟩ x.2, Units.val_one, one_mul]
    linear_combination -h1

theorem uniformMultiplicitiesBoundWeights_holds : UniformMultiplicitiesBoundWeights p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hyp s S hU hs0 hsS h0S h1S V hV ψ hψ m ks hW
  obtain ⟨M, hMo, hMn, hMV, hψM, Th, hTh, hc⟩ := card_weights_le_finrank_isotypic_eigenspace p H0 F ρ hyp V hV ψ hψ m ks hW
  have hU2 := hU V M hV hMo hMn hMV ψ hψM Th hTh
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := hc (ks i)
    rw [hU2] at h1
    by_contra hS
    have h3 : s (ks i) = 0 := by
      by_contra h
      exact hS (hsS _ h)
    have h4 : ks i ≠ 0 := fun h => hS (h ▸ h0S)
    have h5 : ks i ≠ 1 := fun h => hS (h ▸ h1S)
    simp [h3, h4, h5] at h1
  · have h1 := hc 0
    rw [hU2, hs0, Fintype.card_subtype] at h1
    simp only [mul_zero, zero_add, if_true, zero_ne_one, if_false, add_zero] at h1
    convert h1
end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.LargeGenusSubgroups
