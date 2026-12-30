import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GeometricSide
import Gln.ArtinConjecture.GaloisFields.Adeles.UnitaryGroups.AdelicTopology
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.MatrixContinuity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.SliceCentralCharacter
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

instance locallyCompactSpace_adele : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstanceAs (LocallyCompactSpace (ArtinGalois.UGrp.A k))
instance adT2 : T2Space (RamanujanSelberg.Ad k) := inferInstanceAs (T2Space (ArtinGalois.UGrp.A k))
instance secondCountableTopology_adele : SecondCountableTopology (RamanujanSelberg.Ad k) := inferInstanceAs (SecondCountableTopology (ArtinGalois.UGrp.A k))
instance adSig : SigmaCompactSpace (RamanujanSelberg.Ad k) := sigmaCompactSpace_of_locallyCompact_secondCountable
instance adBorel : BorelSpace (RamanujanSelberg.Ad k) := ⟨rfl⟩

theorem am_eq (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) : ((AntiInvariantAdeles c : AddSubgroup (RamanujanSelberg.Ad k)) : Set (RamanujanSelberg.Ad k)) = {x | c x = -x} := by
  let S : AddSubgroup (RamanujanSelberg.Ad k) :=
    { carrier := {x | c x = -x}
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq] at *; rw [map_add, ha, hb, neg_add]
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq] at *; rw [map_neg, ha] }
  have : AntiInvariantAdeles c = S := AddSubgroup.closure_eq S
  rw [this]; rfl

theorem mem_am (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (x : RamanujanSelberg.Ad k) : x ∈ AntiInvariantAdeles c ↔ c x = -x := by
  rw [← SetLike.mem_coe, am_eq]; rfl

theorem am_closed (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : Continuous c) :
    IsClosed ((AntiInvariantAdeles c : AddSubgroup (RamanujanSelberg.Ad k)) : Set (RamanujanSelberg.Ad k)) := by
  rw [am_eq]
  have : {x : RamanujanSelberg.Ad k | c x = -x} = {x | c x + x = 0} := by
    ext x; simp [add_eq_zero_iff_eq_neg]
  rw [this]
  exact isClosed_eq (hc.add continuous_id) continuous_const

theorem am_sc (g : GlobalChoices k) : SigmaCompactSpace (AntiInvariantAdeles g.c) :=
  (am_closed g.c g.hc.1).isClosedEmbedding_subtypeVal.sigmaCompactSpace

theorem sigmaFinite_antiFixed_haarMeasure (g : GlobalChoices k) : SigmaFinite g.μm := by
  haveI := am_sc g
  haveI := g.hμm.1
  infer_instance

end ArtinGaloisProofs.LocalOrbitalIntegrals
