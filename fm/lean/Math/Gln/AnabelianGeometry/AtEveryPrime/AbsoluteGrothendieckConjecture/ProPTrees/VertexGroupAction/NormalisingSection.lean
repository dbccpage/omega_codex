import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.NormalisingSection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem sec_main_atEveryPrime : ExistsNormalisingSectionAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ0 g n α β x hM D hD ⟨H, hHo, hH, hk⟩
  let ρ : H →* MulAut F := ρ0.comp (Subgroup.inclusion hH)
  have hA : Continuous fun q : H × F => ρ q.1 q.2 :=
    Continuous.comp (g := fun q : H0 × F => ρ0 q.1 q.2) hM.1.2.2.2.2.1
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)
  have := isTopologicalGroup_actionSemidirect ρ hA
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hHo).isCompact
  have : CompactSpace (ActionSemidirect ρ) := (semidirectHomeomorphProd ρ).symm.compactSpace
  have : T2Space (ActionSemidirect ρ) := (semidirectHomeomorphProd ρ).symm.t2Space
  have : TotallyDisconnectedSpace (ActionSemidirect ρ) := (semidirectHomeomorphProd ρ).symm.totallyDisconnectedSpace
  have hac := continuous_semidirectAction ρ hA
  have hE : IsClosed (semidirectSubgroupStabiliser ρ D : Set (ActionSemidirect ρ)) := by
    have : (semidirectSubgroupStabiliser ρ D : Set (ActionSemidirect ρ)) = ⋂ d ∈ D, ((fun q => semidirectAction₃ ρ q d) ⁻¹' D ∩
        (fun q => semidirectAction₃ ρ q⁻¹ d) ⁻¹' D) := by
      ext q
      simp only [Set.mem_iInter]
      rfl
    rw [this]
    exact isClosed_biInter fun d _ => (hD.preimage (hac.comp (continuous_id.prodMk continuous_const))).inter
      (hD.preimage (hac.comp (continuous_inv.prodMk continuous_const)))
  have : CompactSpace (semidirectSubgroupStabiliser ρ D) := isCompact_iff_compactSpace.1 hE.isCompact
  let π : semidirectSubgroupStabiliser ρ D →* H := (semidirectRight ρ).comp (semidirectSubgroupStabiliser ρ D).subtype
  have hπ : Continuous π := (continuous_semidirectRight ρ).comp continuous_subtype_val
  have hsurj : Function.Surjective π := by
    intro σ
    obtain ⟨f, hf⟩ := hk ⟨σ, hH σ.2⟩ σ.2
    refine ⟨⟨semidirectMk₂ ρ f σ, fun d hd => ⟨(hf d).2 hd, (hf _).1 ?_⟩⟩, rfl⟩
    change semidirectAction₃ ρ (semidirectMk₂ ρ f σ) (semidirectAction₃ ρ (semidirectMk₂ ρ f σ)⁻¹ d) ∈ D
    rwa [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  have hker : ProP p π.ker := by
    have : CompactSpace π.ker :=
      isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hπ).isCompact
    have hr : ∀ q : π.ker, semidirectRight ρ q.1.1 = 1 := fun q => q.2
    let j : π.ker →* F := MonoidHom.mk' (fun q => semidirectLeft ρ q.1.1) fun a b => by
      change semidirectLeft ρ (a.1.1 * b.1.1) = _
      rw [semidirectLeft_mul, hr, map_one, MulAut.one_apply]
    have hj : Continuous j := (continuous_semidirectLeft ρ).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hinj : Function.Injective j := fun a b h =>
      Subtype.ext (Subtype.ext ((actionSemidirectEquivProd ρ).injective (Prod.ext h ((hr a).trans (hr b).symm))))
    exact InertiaProjectiveLifting.SectionConsequences.proP_ind p j (hj.isClosedEmbedding hinj).isInducing hM.1.2.2.1
  obtain ⟨s, hs, hsπ⟩ := InertiaProjectiveLifting.inertiaProjectiveProP_holds p H (semidirectSubgroupStabiliser ρ D) π hHo hπ hsurj hker
  have hsr : ∀ σ, semidirectRight ρ (s σ).1 = σ := hsπ
  let ρ1 : H →* MulAut D := MonoidHom.mk' (fun σ =>
    { toFun := fun d => ⟨semidirectAction₃ ρ (s σ).1 d, ((s σ).2 d d.2).1⟩
      invFun := fun d => ⟨semidirectAction₃ ρ (s σ).1⁻¹ d, ((s σ).2 d d.2).2⟩
      left_inv := fun d => Subtype.ext (by
        change semidirectAction₃ ρ (s σ).1⁻¹ (semidirectAction₃ ρ (s σ).1 d) = d
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
      right_inv := fun d => Subtype.ext (by
        change semidirectAction₃ ρ (s σ).1 (semidirectAction₃ ρ (s σ).1⁻¹ d) = d
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
      map_mul' := fun a b => Subtype.ext (map_mul (semidirectAction₃ ρ (s σ).1) (a : F) b) })
    fun σ τ => MulEquiv.ext fun d => Subtype.ext (by
      change semidirectAction₃ ρ (s (σ * τ)).1 d = semidirectAction₃ ρ (s σ).1 (semidirectAction₃ ρ (s τ).1 d)
      rw [map_mul, Subgroup.coe_mul, map_mul, MulAut.mul_apply])
  refine ⟨H, hH, fun σ => semidirectLeft ρ (s σ).1, ρ1, hHo,
    ⟨(continuous_semidirectLeft ρ).comp (continuous_subtype_val.comp hs), fun σ τ => ?_, fun σ d => ?_⟩, ?_⟩
  · change semidirectLeft ρ (s (σ * τ)).1 = _
    rw [map_mul, Subgroup.coe_mul, semidirectLeft_mul, hsr]
    rfl
  · change semidirectAction₃ ρ (s σ).1 d = _
    rw [semidirectAction_apply, hsr]
    rfl
  · exact (hac.comp (((continuous_subtype_val.comp hs).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

end

end AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
