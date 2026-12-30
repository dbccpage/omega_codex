import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.ClosedBox
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NumberField.AdelicHaarMeasure
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem isCompact_setOf_norm_le_completion (w : InfinitePlace k) (m : ℝ) : IsCompact {x : w.Completion | ‖x‖ ≤ m} := by
  have hi := NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w
  have e : {x : w.Completion | ‖x‖ ≤ m} = NumberField.InfinitePlace.Completion.extensionEmbedding w ⁻¹' Metric.closedBall 0 m := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, mem_closedBall_zero_iff]
    rw [hi.norm_map_of_map_zero (map_zero _)]
  rw [e]
  exact hi.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 m)

def BoundedDenominatorFiniteAdeles (R : ℕ) : Set (FiniteAdeleRing (𝓞 k) k) :=
  (fun y => algebraMap k (FiniteAdeleRing (𝓞 k) k) ((R : k)⁻¹) * y) ''
    Set.range (RestrictedProduct.structureMap (fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
      (fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) Filter.cofinite)

theorem isCompact_Bfin (R : ℕ) : IsCompact (BoundedDenominatorFiniteAdeles (k := k) R) := by
  have : ∀ v : RamanujanSelberg.Pl k, CompactSpace ((v.adicCompletionIntegers k : Set (v.adicCompletion k))) := fun v =>
    inferInstanceAs (CompactSpace (v.adicCompletionIntegers k))
  exact (isCompact_range RestrictedProduct.isEmbedding_structureMap.continuous).image (continuous_const.mul continuous_id)

theorem finiteAdeleRing_natCast_apply (R : ℕ) (v : RamanujanSelberg.Pl k) : (R : FiniteAdeleRing (𝓞 k) k) v = (R : v.adicCompletion k) := by
  induction R with
  | zero => rfl
  | succ n ih => push_cast; rw [← ih]; rfl

theorem mem_Bfin_of_valued_mul_le_one (R : ℕ) (hR : 0 < R) (y : FiniteAdeleRing (𝓞 k) k)
    (hy : ∀ v : RamanujanSelberg.Pl k, Valued.v ((R : v.adicCompletion k) * y v) ≤ 1) : y ∈ BoundedDenominatorFiniteAdeles (k := k) R := by
  refine ⟨(R : FiniteAdeleRing (𝓞 k) k) * y, ?_, ?_⟩
  · refine ⟨fun v => ⟨((R : FiniteAdeleRing (𝓞 k) k) * y) v, ?_⟩, by ext v; rfl⟩
    change (R : FiniteAdeleRing (𝓞 k) k) v * y v ∈ v.adicCompletionIntegers k
    rw [finiteAdeleRing_natCast_apply]; exact hy v
  · show algebraMap k (FiniteAdeleRing (𝓞 k) k) ((R : k)⁻¹) * ((R : FiniteAdeleRing (𝓞 k) k) * y) = y
    rw [← mul_assoc, ← map_natCast (algebraMap k (FiniteAdeleRing (𝓞 k) k)) R, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hR.ne'), map_one, one_mul]

end ArtinGaloisProofs.SlicePoincareMembership
