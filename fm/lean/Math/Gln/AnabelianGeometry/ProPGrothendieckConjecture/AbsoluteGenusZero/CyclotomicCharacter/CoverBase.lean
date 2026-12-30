import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.CoverLift
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.UnitBall

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.B PadicSections.G.LocalCurveModels AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_bs_j_eq_algebraMap (p : ℕ) [Fact p.Prime] : ∃ (κ : Type) (_ : Field κ) (b : ConstantFieldWithResidueMap p (Qb p) κ), b.j = algebraMap _ _ :=
  ⟨IsLocalRing.ResidueField (EmbeddingUnitBall₂ (algebraMap (Qb p) ℂ_[p])), inferInstance,
    ⟨algebraMap _ _, EmbeddingUnitBall₂ _, IsLocalRing.residue _, ⟨inferInstance, isAlgClosed_residueField_valuationSubring _, inferInstance⟩, IsLocalRing.residue_surjective, fun _ => Iff.rfl,
      fun z => ⟨fun ⟨c, e⟩ => e ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c).algebraMap,
        mem_range_of_isAlgebraic_padic _ (fun a => ⟨algebraMap _ _ a, (IsScalarTower.algebraMap_apply _ _ _ a).symm⟩) z⟩⟩, rfl⟩
theorem constantsAndNormalCovering_holds : ConstantsAndNormalCovering := by
  intro p _ F _ _ _ C h
  refine ⟨?_, fun k _ => ?_⟩
  · obtain ⟨κ, f, b, e⟩ := exists_bs_j_eq_algebraMap p
    refine ⟨κ, f, b, MulSemiringAction.toRingAut (padicAbsGaloisGroup p) ℂ_[p], e, fun _ _ => rfl, fun σ => ⟨fun o => ?_, ?_⟩⟩
    · exact (exists_galois_smul_eq_of_isometry σ o).imp fun g v => RingEquiv.ext v
    · rintro ⟨g, rfl⟩ z
      exact norm_padicAbsGalois_smul g z
  · obtain ⟨X, t, l, c, r, o⟩ := exists_cover_with_automorphism_lifts (k := k) h
    refine ⟨X, t, l, c, r, fun g v => ?_⟩
    obtain ⟨a, s, e, u, w⟩ := o g fun c => v c c.2
    have q : ∀ c, s (algebraMap _ X c) = algebraMap _ X (a.1.2 c) := fun c => Subtype.ext ((w _).symm.trans (a.2 c))
    exact ⟨a, ⟨s, fun c => ⟨_, q c⟩, fun c => ⟨a.1.2.symm c, by rw [RingEquiv.symm_apply_eq, q, RingEquiv.apply_symm_apply]⟩⟩, e, u, w⟩
end ProPGrothendieck.AbsoluteGenusZero.N
