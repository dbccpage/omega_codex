import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConjugatorsNearOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H F : Type} [Group H] [Group F] (ρ : H →* MulAut F)

def ActionSemidirect : Type := F ⋊[ρ] H

instance instGroupActionSemidirect : Group (ActionSemidirect ρ) := inferInstanceAs (Group (F ⋊[ρ] H))
def semidirectLeft (q : ActionSemidirect ρ) : F := SemidirectProduct.left q
def semidirectRight : ActionSemidirect ρ →* H := SemidirectProduct.rightHom
def semidirectMk₂ (f : F) (σ : H) : ActionSemidirect ρ := (⟨f, σ⟩ : F ⋊[ρ] H)
theorem semidirectLeft_mul (q q' : ActionSemidirect ρ) : semidirectLeft ρ (q * q') = semidirectLeft ρ q * ρ (semidirectRight ρ q) (semidirectLeft ρ q') := rfl
theorem semidirectLeft_inv (q : ActionSemidirect ρ) : semidirectLeft ρ q⁻¹ = ρ (semidirectRight ρ q)⁻¹ (semidirectLeft ρ q)⁻¹ := rfl
def actionSemidirectEquivProd : ActionSemidirect ρ ≃ F × H where
  toFun q := (semidirectLeft ρ q, semidirectRight ρ q)
  invFun x := semidirectMk₂ ρ x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl
def semidirectAction₃ : ActionSemidirect ρ →* MulAut F where
  toFun q := MulAut.conj (semidirectLeft ρ q) * ρ (semidirectRight ρ q)
  map_one' := by
    ext z
    have : semidirectLeft ρ 1 = 1 := rfl
    simp [this]
  map_mul' q q' := by
    ext z
    simp [semidirectLeft_mul, mul_assoc]
theorem semidirectAction_apply (q : ActionSemidirect ρ) (z : F) :
    semidirectAction₃ ρ q z = semidirectLeft ρ q * ρ (semidirectRight ρ q) z * (semidirectLeft ρ q)⁻¹ := rfl
def semidirectSubgroupStabiliser (D : Subgroup F) : Subgroup (ActionSemidirect ρ) where
  carrier := {q | ∀ d ∈ D, semidirectAction₃ ρ q d ∈ D ∧ semidirectAction₃ ρ q⁻¹ d ∈ D}
  one_mem' := fun d hd => by simpa using hd
  mul_mem' := fun {a b} ha hb d hd => by
    rw [mul_inv_rev, map_mul, map_mul]
    exact ⟨(ha _ (hb d hd).1).1, (hb _ (ha d hd).2).2⟩
  inv_mem' := fun {a} ha d hd => by rw [inv_inv]; exact (ha d hd).symm

variable [TopologicalSpace H] [TopologicalSpace F]
instance instTopologicalSpaceActionSemidirect : TopologicalSpace (ActionSemidirect ρ) := TopologicalSpace.induced (actionSemidirectEquivProd ρ) inferInstance
def semidirectHomeomorphProd : ActionSemidirect ρ ≃ₜ F × H := (actionSemidirectEquivProd ρ).toHomeomorphOfIsInducing ⟨rfl⟩
theorem continuous_semidirectLeft : Continuous (semidirectLeft ρ) := continuous_fst.comp (semidirectHomeomorphProd ρ).continuous
theorem continuous_semidirectRight : Continuous (semidirectRight ρ) := continuous_snd.comp (semidirectHomeomorphProd ρ).continuous

theorem isTopologicalGroup_actionSemidirect [IsTopologicalGroup H] [IsTopologicalGroup F]
    (hA : Continuous fun q : H × F => ρ q.1 q.2) : IsTopologicalGroup (ActionSemidirect ρ) := by
  have hl := continuous_semidirectLeft ρ
  have hr := continuous_semidirectRight ρ
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
    · exact (hl.comp continuous_fst).mul (hA.comp ((hr.comp continuous_fst).prodMk (hl.comp continuous_snd)))
    · exact (hr.comp continuous_fst).mul (hr.comp continuous_snd)
  · refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
    · exact hA.comp (hr.inv.prodMk hl.inv)
    · exact hr.inv

theorem continuous_semidirectAction [IsTopologicalGroup F] (hA : Continuous fun q : H × F => ρ q.1 q.2) :
    Continuous fun q : ActionSemidirect ρ × F => semidirectAction₃ ρ q.1 q.2 :=
  (((continuous_semidirectLeft ρ).comp continuous_fst).mul
    (hA.comp (((continuous_semidirectRight ρ).comp continuous_fst).prodMk continuous_snd))).mul
    ((continuous_semidirectLeft ρ).comp continuous_fst).inv
end

theorem sec_main : ExistsNormalisingSection p := by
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
