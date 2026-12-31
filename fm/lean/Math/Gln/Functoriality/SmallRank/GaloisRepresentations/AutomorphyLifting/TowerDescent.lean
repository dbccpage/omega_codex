import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DescentStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AttachedRepresentations

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation

theorem towerDescentOddRank_of_galoisRepresentationExists (I : PolarisedDeformation.IsobaricInputs) (hG : AutomorphyLifting.GaloisRepresentationExistsOddRank) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) : AutomorphyLifting.TowerDescentOddRank := by
  intro l n e _ K K' _ _ ι π' R odd h1n fd tw csd' ra' r _ pol irr h'
  have hn : 0 < n := lt_trans zero_lt_one h1n
  have hle : K ≤ K' := (ke.fieldTower_isUnramifiedCMField_and_le tw fd).2
  have main : Fd K → IsRep (Gal K) R → IsPolarisedOnTraces₂ (2 * e) (kp K) K (eps l) (gen R) →
      ∃ π : Cusp K (Fin n), IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ IsAttachedIntegerExponent π ι e R ∧ (π'.Wt 0 → π.Wt 0) := by
    refine da.fieldTower_induction_bottom (K' := K') (Q := fun a _ _ => Fd a → IsRep (Gal a) R →
      IsPolarisedOnTraces₂ (2 * e) (kp a) a (eps l) (gen R) →
      ∃ π : Cusp a (Fin n), IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ IsAttachedIntegerExponent π ι e R ∧ (π'.Wt 0 → π.Wt 0))
      (fun _ _ _ => ⟨π', csd', ra', h', id⟩) (fun a a' _ _ _ _ d s σ η C h st _ _ _ ih fa ra pa => ?_) tw hle
    obtain ⟨π₁, c1, r1, a1, w1⟩ := ih st.2.1 (hu.isRep_mono (Gal_anti C.le) ra) (hu.isPolarisedOnTraces_mono fa st.2.1 C.le pa)
    obtain ⟨π₀, c0, r0, a0, w0⟩ := DescentStepTower.step I hG hUp st odd h1n c1 r1 ra pa (hu.irr_mono (Gal_anti h) irr) a1
    exact ⟨π₀, c0, r0, a0, fun w => w0 (w1 w)⟩
  obtain ⟨π, c, ra, a, w⟩ := main fd r pol
  exact ⟨π, c, ra, ((hAt l n K ι π e R hn c.1 a).1 K' π' hle).2 h', a, w⟩

end AutomorphyLifting
