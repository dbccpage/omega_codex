import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.StableExtensions.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Cocycles

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussFieldAbelConverse AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem isAlgebraicOverSubfield_io_of_finiteDimensional {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S) (M : IntermediateField (completedMaxUnramified p) ℂ_[p])
    [FiniteDimensional (completedMaxUnramified p) M] (y : M) : isAlgebraicOverSubfield A.H (A.io (y : ℂ_[p])) := by
  have hint : IsIntegral (completedMaxUnramified p) (y : ℂ_[p]) :=
    (Algebra.IsIntegral.isIntegral (R := completedMaxUnramified p) y).map M.val
  obtain ⟨f, hmon, hf⟩ := hint
  refine ⟨f.map (A.io.comp (completedMaxUnramified p).subtype), (hmon.map _).ne_zero, fun n => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact re_H0_le A (re_fix_H0 A (mem_fixSet_of_mem_completedMaxUnramified A (f.coeff n).2))
  · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂]
    show A.io (f.eval₂ (algebraMap (completedMaxUnramified p) ℂ_[p]) (y : ℂ_[p])) = 0
    rw [hf, map_zero]

theorem exists_finset_restriction_mem_of_fixed {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S) (res : isometricAutFixing A.H →* A.U)
    (hres : IsRes A res) :
    ∀ V : Subgroup (padicInertiaSubgroup p), IsOpen (V : Set (padicInertiaSubgroup p)) → ∃ T : Finset CC,
      finsetAlgebraicOver A.H T ∧ ∀ σ : isometricAutFixing A.H, (∀ s ∈ T, σ.1 s = s) → (res σ : padicInertiaSubgroup p) ∈ V := by
  classical
  intro V hV
  obtain ⟨M, hfd, -, hfix⟩ := AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence.openSubgroupContainsFixer_holds p V hV
  haveI := hfd
  haveI : Module.Free (completedMaxUnramified p) M := Module.Free.of_divisionRing _ _
  let b := Module.finBasis (completedMaxUnramified p) M
  refine ⟨Finset.univ.image (fun i => A.io ((b i : M) : ℂ_[p])), ?_, ?_⟩
  · intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    exact isAlgebraicOverSubfield_io_of_finiteDimensional A M (b i)
  · intro σ hσ
    apply hfix
    intro y hy
    refine AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.inertia_smul_eq_of_fixes_basis b (res σ : padicInertiaSubgroup p) (fun i => ?_) ⟨y, hy⟩
    apply A.io.injective
    rw [← hres σ]
    exact hσ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

end AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

end
