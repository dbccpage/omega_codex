import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Moments.RestrictionCompatibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.EigenBasis
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.SenWeightsSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weightsOnInvariantPart_holds : WeightsOnInvariantPart p := by
  intro H0 F _ _ _ _ _ _ ρ hG1 V M hV hM hMn hMV hfd ThV Th hThV hTh k
  have hinj := restrictContinuousHoms_injective p V M hMV hV hM hMn
  have hfdV : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) :=
    FiniteDimensional.of_injective (restrictContinuousHoms p hMV) hinj
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_basis ρ hG1 V hV
  have hcomm := sen_operator_comp_restriction p ρ hG1 V M hMV hM ThV Th hThV
    (fun T hT => AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_unique ρ V bs w H hH hHH0 hK hw T ThV hT hThV) hTh
  have hpt : ∀ x, Th (restrictContinuousHoms p hMV x) = restrictContinuousHoms p hMV (ThV x) := fun x =>
    LinearMap.congr_fun hcomm x
  have heq : (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V 1 : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) =
      (Module.End.eigenspace ThV (k : ℂ_[p])).map (restrictContinuousHoms p hMV) := by
    ext φ
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨lam, hlam⟩ := (exists_extension_of_conj_invariant p V M hMV hV hM hMn).2 φ (fun n hn x y hxy => by
        have := h2 ⟨n, hn⟩ x y hxy
        simpa using this)
      have hφ : restrictContinuousHoms p hMV lam = φ := Subtype.ext (funext hlam)
      refine ⟨lam, ?_, hφ⟩
      have h1' := Module.End.mem_eigenspace_iff.1 h1
      refine Module.End.mem_eigenspace_iff.2 (hinj ?_)
      rw [← hpt, hφ, h1', map_smul, hφ]
    · rintro ⟨lam, h1, rfl⟩
      have h1' := Module.End.mem_eigenspace_iff.1 h1
      refine ⟨Module.End.mem_eigenspace_iff.2 (by rw [hpt, h1', map_smul]), ?_⟩
      intro v x y hxy
      have h3 : Subgroup.inclusion hMV y = v * Subgroup.inclusion hMV x * v⁻¹ := Subtype.ext hxy
      rw [restrictContinuousHoms_apply, restrictContinuousHoms_apply, h3, AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_hom_conj lam.2.2]
      simp
  rw [heq, mult]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top
