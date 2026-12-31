import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.GeneralizedEigenfunctions
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.FixedVectors
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BoundedMeasurableKey

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem isOpen_integralGL₃ (v : RamanujanSelberg.Pl k) : IsOpen ((RamanujanSelberg.KO v r : Subgroup _) : Set (GL (Fin r) (v.adicCompletion k))) :=
  ArtinGaloisProofs.FixedVectorsInvariantFunctionals.isOpen_integralMaximalCompact (x := LocalCorrespondence.lf v) (n := r)

theorem isCompact_integralGL₃ (v : RamanujanSelberg.Pl k) : IsCompact ((RamanujanSelberg.KO v r : Subgroup _) : Set (GL (Fin r) (v.adicCompletion k))) :=
  ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ (x := LocalCorrespondence.lf v) r

theorem orbit_finite (v : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k)) :
    (MulAction.orbit (RamanujanSelberg.KO v r) (t : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)).Finite := by
  set q : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r := (QuotientGroup.mk t : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) with hq
  have : CompactSpace (RamanujanSelberg.KO v r) := isCompact_iff_compactSpace.1 (isCompact_integralGL₃ v)
  have hst : IsOpen ((MulAction.stabilizer (RamanujanSelberg.KO v r) q : Subgroup (RamanujanSelberg.KO v r)) : Set (RamanujanSelberg.KO v r)) := by
    have : ((MulAction.stabilizer (RamanujanSelberg.KO v r) q : Subgroup (RamanujanSelberg.KO v r)) : Set (RamanujanSelberg.KO v r)) =
        (fun a : RamanujanSelberg.KO v r => t⁻¹ * ((a : GL (Fin r) (v.adicCompletion k)))⁻¹ * t) ⁻¹'
          ((RamanujanSelberg.KO v r : Subgroup _) : Set (GL (Fin r) (v.adicCompletion k))) := by
      ext a
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mem_preimage, q]
      rw [show (a • (QuotientGroup.mk t : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)) =
        QuotientGroup.mk ((a : GL (Fin r) (v.adicCompletion k)) * t) from rfl, QuotientGroup.eq, mul_inv_rev]
    rw [this]
    exact (isOpen_integralGL₃ v).preimage ((continuous_const.mul continuous_subtype_val.inv).mul continuous_const)
  haveI : Finite (RamanujanSelberg.KO v r ⧸ MulAction.stabilizer (RamanujanSelberg.KO v r) q) := Subgroup.quotient_finite_of_isOpen _ hst
  haveI : Finite (MulAction.orbit (RamanujanSelberg.KO v r) q) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer (RamanujanSelberg.KO v r) q).symm
  exact Set.toFinite _

end ArtinGaloisProofs.BoundedMeasurableKey
