import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.BreakCriterion.FrobeniusCoefficients
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.Uniqueness
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineSlopes.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopeZeroMultiplicity.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedRepresentation.Existence
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusFixedPeriods.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.AdicCohomologyLimit
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.Main
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.PolarisedBlocks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BreakFrobeniusDegree
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFieldsProofs.EligibleFormCount

theorem breakUnit : ArtinGalois.BMid.BreakUnit :=
  ArtinGalois.AutomorphyLiftingGlobalData.breakUnitOfSlopesUnique_holds
    (ArtinGalois.AutomorphyLiftingGlobalData.crystallineSlopeLemmaOfCount_holds ArtinGalois.AutomorphyLiftingGlobalData.slNonneg_holds (ArtinGalois.AutomorphyLiftingGlobalData.j_cnt_holds ArtinGalois.AutomorphyLiftingGlobalData.unrRepEx_holds ArtinGalois.AutomorphyLiftingGlobalData.fixFS_holds))
    ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds ArtinGalois.AutomorphyLiftingGlobalData.exteriorTwistWeilDeligne_holds

theorem esymm_map {R S : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (s : Multiset R) (i : ℕ) :
    φ (s.esymm i) = (s.map φ).esymm i := by
  simp [Multiset.esymm, map_multiset_sum, Multiset.powersetCard_map, Multiset.map_map,
    map_multiset_prod]

variable {p : ℕ} [Fact p.Prime]

theorem exists_frobenius_mem_localGaloisGroup (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] (g : 𝔾 p) (v : RamanujanSelberg.Pl k)
    (hv : ∀ x : 𝓞 k, x ∈ v.asIdeal ↔ ‖C.B.j (toAbsoluteGalois p g ((x : k) : Qb))‖ < 1) :
    ∃ f : ℕ, 0 < f ∧ RamanujanSelberg.q v = (p : ℝ) ^ f ∧ ∃ γ ∈ localGaloisGroupAt C k g, PadicHodge.Deg γ 0 f := by
  let j' : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p := C.B.j.comp (toAbsoluteGalois p g : Qb ≃ₐ[ℚ] Qb).toRingEquiv.toRingHom
  obtain ⟨P, hmax, hmem, hind⟩ := (PadicHodge.trans p).ind j'
  have ov : v.asIdeal = Ideal.comap (algebraMap (𝓞 k) CharactersWithLocalConditions.Zb) P :=
    Ideal.ext fun x => by rw [Ideal.mem_comap, hind]; exact hv x
  obtain ⟨⟨f, hf⟩, h⟩ := EichlerShimuraIwahori.rDw p k v ⟨P, hmax, ov⟩ hmem
  obtain ⟨hRD, γ, hγ, hd, -⟩ := h j' hind f hf
  refine ⟨f, hRD.1, ?_, γ, ?_, hd⟩
  · have e : Ideal.absNorm v.asIdeal = p ^ f := hf ▸ rfl
    show ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) = _
    rw [e, Nat.cast_pow]
  · refine (IntermediateField.le_iff_le _ _).1 le_rfl ?_
    rw [Subgroup.mem_comap]
    show toAbsoluteGalois p (C.B.dec g γ) ∈ k.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨σ, e, hσ⟩ := C.B.dec₀_spec γ
    have hg : PadicHodge.res j' γ x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ.2 x hx
    have h2 : γ (j' x) = j' x := by
      have := PadicHodge.res_spec j' γ x
      rw [hg] at this
      exact this.symm
    rw [Base.dec_apply, map_mul, map_mul, map_inv, e, toAbsGaloisRat_ofAbsGaloisRat]
    have h3 : σ (toAbsoluteGalois p g x) = toAbsoluteGalois p g x := C.B.j.injective ((hσ _).trans h2)
    show (toAbsoluteGalois p g)⁻¹ (σ (toAbsoluteGalois p g x)) = x
    rw [h3]
    exact AlgEquiv.symm_apply_apply _ x

end ArtinAllFieldsProofs.BreakFrobeniusDegree
