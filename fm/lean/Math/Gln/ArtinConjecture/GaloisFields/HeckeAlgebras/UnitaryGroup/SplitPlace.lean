import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.UnitaryGroupProperties
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.WeightsExist
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open scoped Matrix Classical Topology DefiniteUnitaryGroup UnitaryBaseChange
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG splitPlaceProjection)
open AutomorphyLiftingStatement (conjPlace)
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceHeckeEigenvalues
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}

theorem totallyDisconnectedSpace_Bw (w : Pl k) : TotallyDisconnectedSpace (DefiniteUnitaryGroup.LocalAlgebraAt B w) := by
  have : IsModuleTopology (DefiniteUnitaryGroup.Ew k w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) := ⟨rfl⟩
  let e := (Module.finBasis (DefiniteUnitaryGroup.Ew k w) (DefiniteUnitaryGroup.LocalAlgebraAt B w)).equivFun
  exact ⟨isTotallyDisconnected_of_image
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap).continuousOn e.injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem totallyDisconnectedSpace_GA {F : DefiniteUnitaryGroup.Frame N B C S} (FF : DefiniteUnitaryGroup.FrameFacts F) : TotallyDisconnectedSpace (FiniteAdelicUnitaryGroup₄ B C) := by
  haveI : ∀ w : Pl k, TotallyDisconnectedSpace (DefiniteUnitaryGroup.LocalAlgebraAt B w) := fun w => totallyDisconnectedSpace_Bw w
  refine ⟨isTotallyDisconnected_of_image
    (f := fun g : FiniteAdelicUnitaryGroup₄ B C => fun w : Pl k => ((prG C w g : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) : DefiniteUnitaryGroup.LocalAlgebraAt B w)) ?_ ?_
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  · exact (continuous_pi fun w => Units.continuous_val.comp (FF.projectionContinuous₂ w)).continuousOn
  · intro a b h
    exact FF.ext_unitaryComponent fun w => Units.ext (congrFun h w)

theorem lGrp_GA_of_frameFacts {F : DefiniteUnitaryGroup.Frame N B C S} (FF : DefiniteUnitaryGroup.FrameFacts F) : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicUnitaryGroup₄ B C) := by
  intro U hU
  haveI := FF.top
  haveI := FF.t2
  haveI := totallyDisconnectedSpace_GA FF
  haveI : CompactSpace F.K := isCompact_iff_compactSpace.1 FF.K_cpt
  obtain ⟨V, hVU, hVo, hV1⟩ := mem_nhds_iff.1 hU
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := F.K)
    (U := Subtype.val ⁻¹' V) (hVo.preimage continuous_subtype_val) hV1
  refine ⟨H.toSubgroup.map F.K.subtype, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact FF.K_open.isOpenMap_subtype_val _ H.isOpen
  · rw [Subgroup.coe_map]
    exact (H.toOpenSubgroup.isClosed.isCompact).image continuous_subtype_val
  · rw [Subgroup.coe_map]
    rintro _ ⟨x, hx, rfl⟩
    exact hVU (hH hx)

section jw
variable (F : DefiniteUnitaryGroup.Frame N B C S) {w : Pl k} (hw : w ∉ S) (hc : conjPlace k w ≠ w)
include hc

theorem splitPlaceEmbedding_eq : ArtinGalois.DC.jw F w hw = (Classical.choose ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc)).comp
    (Units.map (F.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom) := by
  unfold ArtinGalois.DC.jw; rw [dif_pos hc]

theorem splitPlaceEmbedding_leftInverse (x : GLv (Fin N) w) : splitPlaceProjection C (F.ψ w hw) (ArtinGalois.DC.jw F w hw x) = x := by
  obtain ⟨-, -, h1, -⟩ := Classical.choose_spec ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc)
  rw [splitPlaceEmbedding_eq F hw hc]
  apply Units.ext
  change (F.ψ w hw) ((prG C w _ : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) : DefiniteUnitaryGroup.LocalAlgebraAt B w) = x.val
  rw [MonoidHom.comp_apply, h1]
  exact (F.ψ w hw).apply_symm_apply _

theorem splitPlaceEmbedding_mem (x : GLv (Fin N) w) : ArtinGalois.DC.jw F w hw x ∈ LocalUnitarySubgroup₂ B C w := by
  obtain ⟨-, h2, -, -⟩ := Classical.choose_spec ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc)
  have hm : (Classical.choose ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc))
      ((Units.map (F.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom) x) ∈
      (Classical.choose ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc)).range := ⟨_, rfl⟩
  rw [h2] at hm
  rw [splitPlaceEmbedding_eq F hw hc]; exact hm

theorem jw_iw_of_mem_Gv {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalUnitarySubgroup₂ B C w) : ArtinGalois.DC.jw F w hw (splitPlaceProjection C (F.ψ w hw) g) = g := by
  obtain ⟨-, h2, h1, -⟩ := Classical.choose_spec ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc)
  rw [← h2] at hg
  obtain ⟨y, rfl⟩ := hg
  rw [splitPlaceEmbedding_eq F hw hc, MonoidHom.comp_apply]
  congr 1
  apply Units.ext
  change (F.ψ w hw).symm ((F.ψ w hw) ((prG C w _ : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) : DefiniteUnitaryGroup.LocalAlgebraAt B w)) = y.val
  rw [h1]
  exact (F.ψ w hw).symm_apply_apply _

theorem continuous_splitPlaceEmbedding₂ : Continuous (ArtinGalois.DC.jw F w hw) := by
  obtain ⟨h0, -, -, -⟩ := Classical.choose_spec ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w hc)
  rw [splitPlaceEmbedding_eq F hw hc]
  have : IsModuleTopology (DefiniteUnitaryGroup.Ew k w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) := ⟨rfl⟩
  have : IsModuleTopology (DefiniteUnitaryGroup.Ew k w) (Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew k w)) :=
    inferInstanceAs (IsModuleTopology (DefiniteUnitaryGroup.Ew k w) (Fin N → Fin N → DefiniteUnitaryGroup.Ew k w))
  exact h0.comp (Units.continuous_map (IsModuleTopology.continuous_of_linearMap (F.ψ w hw).symm.toLinearMap))

theorem spl_w : UnitaryBaseChange.LocA.Spl (ArtinGalois.DC.jw F w hw) (splitPlaceProjection C (F.ψ w hw)) := by
  have FF := DefiniteUnitaryGroup.tFacts N k B C S F
  refine ⟨continuous_splitPlaceEmbedding₂ F hw hc, FF.continuous_splitMatrixComponent _, splitPlaceEmbedding_leftInverse F hw hc, fun a b hb => ?_, lGrp_GA_of_frameFacts FF⟩
  have hb' : prG C w b = 1 := by
    apply Units.ext
    have := congrArg Units.val hb
    change (F.ψ w hw) ((prG C w b : DefiniteUnitaryGroup.LocalAlgebraAt B w)) = 1 at this
    rw [← map_one (F.ψ w hw)] at this
    simpa using (F.ψ w hw).injective this
  refine FF.comm fun u => ?_
  by_cases h1 : u = w
  · subst h1; exact .inr hb'
  by_cases h2 : u = conjPlace k w
  · subst h2; exact .inr (TameTaylorWilesSystems.UnitaryFormsExistence.localComponent_conj_eq_one FF w b hb')
  · exact .inl (DefiniteUnitaryGroup.mem_Gv'.1 (splitPlaceEmbedding_mem F hw hc a) u h1 h2)
end jw
end ArtinGaloisProofs.SplitPlaceHeckeEigenvalues
