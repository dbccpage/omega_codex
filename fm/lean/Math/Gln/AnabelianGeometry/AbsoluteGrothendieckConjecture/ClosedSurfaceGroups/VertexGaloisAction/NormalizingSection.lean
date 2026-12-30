import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H F : Type} [Group H] [Group F] (ρ : H →* MulAut F)

def galoisSemidirect : Type := F ⋊[ρ] H

instance instGroupGaloisSemidirect : Group (galoisSemidirect ρ) := inferInstanceAs (Group (F ⋊[ρ] H))
def galoisSemidirectLeft (q : galoisSemidirect ρ) : F := SemidirectProduct.left q
def galoisSemidirectRight : galoisSemidirect ρ →* H := SemidirectProduct.rightHom
def semidirectMk (f : F) (σ : H) : galoisSemidirect ρ := (⟨f, σ⟩ : F ⋊[ρ] H)
theorem galoisSemidirectLeft_mul (q q' : galoisSemidirect ρ) : galoisSemidirectLeft ρ (q * q') = galoisSemidirectLeft ρ q * ρ (galoisSemidirectRight ρ q) (galoisSemidirectLeft ρ q') := rfl
def galoisSemidirectEquivProd : galoisSemidirect ρ ≃ F × H where
  toFun q := (galoisSemidirectLeft ρ q, galoisSemidirectRight ρ q)
  invFun x := semidirectMk ρ x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl
def semidirectAction : galoisSemidirect ρ →* MulAut F where
  toFun q := MulAut.conj (galoisSemidirectLeft ρ q) * ρ (galoisSemidirectRight ρ q)
  map_one' := by
    ext z
    have : galoisSemidirectLeft ρ 1 = 1 := rfl
    simp [this]
  map_mul' q q' := by
    ext z
    simp [galoisSemidirectLeft_mul, mul_assoc]
theorem semidirectAction_apply₃ (q : galoisSemidirect ρ) (z : F) :
    semidirectAction ρ q z = galoisSemidirectLeft ρ q * ρ (galoisSemidirectRight ρ q) z * (galoisSemidirectLeft ρ q)⁻¹ := rfl
def galoisSemidirectStabilizer (D : Subgroup F) : Subgroup (galoisSemidirect ρ) where
  carrier := {q | ∀ d ∈ D, semidirectAction ρ q d ∈ D ∧ semidirectAction ρ q⁻¹ d ∈ D}
  one_mem' := fun d hd => by simpa using hd
  mul_mem' := fun {a b} ha hb d hd => by
    rw [mul_inv_rev, map_mul, map_mul]
    exact ⟨(ha _ (hb d hd).1).1, (hb _ (ha d hd).2).2⟩
  inv_mem' := fun {a} ha d hd => by rw [inv_inv]; exact (ha d hd).symm

variable [TopologicalSpace H] [TopologicalSpace F]
instance instTopologicalSpaceGaloisSemidirect : TopologicalSpace (galoisSemidirect ρ) := TopologicalSpace.induced (galoisSemidirectEquivProd ρ) inferInstance
def semidirectHomeomorph : galoisSemidirect ρ ≃ₜ F × H := (galoisSemidirectEquivProd ρ).toHomeomorphOfIsInducing ⟨rfl⟩
theorem continuous_galoisSemidirectLeft : Continuous (galoisSemidirectLeft ρ) := continuous_fst.comp (semidirectHomeomorph ρ).continuous
theorem sr_cont : Continuous (galoisSemidirectRight ρ) := continuous_snd.comp (semidirectHomeomorph ρ).continuous

theorem isTopologicalGroup_galoisSemidirect [IsTopologicalGroup H] [IsTopologicalGroup F]
    (hA : Continuous fun q : H × F => ρ q.1 q.2) : IsTopologicalGroup (galoisSemidirect ρ) := by
  have hl := continuous_galoisSemidirectLeft ρ
  have hr := sr_cont ρ
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
    · exact (hl.comp continuous_fst).mul (hA.comp ((hr.comp continuous_fst).prodMk (hl.comp continuous_snd)))
    · exact (hr.comp continuous_fst).mul (hr.comp continuous_snd)
  · refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
    · exact hA.comp (hr.inv.prodMk hl.inv)
    · exact hr.inv

theorem semidirectAction_cont [IsTopologicalGroup F] (hA : Continuous fun q : H × F => ρ q.1 q.2) :
    Continuous fun q : galoisSemidirect ρ × F => semidirectAction ρ q.1 q.2 :=
  (((continuous_galoisSemidirectLeft ρ).comp continuous_fst).mul
    (hA.comp (((sr_cont ρ).comp continuous_fst).prodMk continuous_snd))).mul
    ((continuous_galoisSemidirectLeft ρ).comp continuous_fst).inv
end

theorem exists_twistOn_normalising_section {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ0 : H0 →* MulAut F) (hP : ProP p F) (hA0 : isJointlyContinuousAction p H0 F ρ0) (D : Subgroup F)
    (hD : IsClosed (D : Set F)) (hKS : OpenKeepsSubgroupUpToConj p ρ0 D) :
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut D),
      IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ TwistOn p ρ0 D H1 h f ρ1 ∧ isJointlyContinuousAction p H1 D ρ1 := by
  obtain ⟨H, hHo, hH, hk⟩ := hKS
  let ρ : H →* MulAut F := ρ0.comp (Subgroup.inclusion hH)
  have hA : Continuous fun q : H × F => ρ q.1 q.2 :=
    Continuous.comp (g := fun q : H0 × F => ρ0 q.1 q.2) hA0
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)
  have := isTopologicalGroup_galoisSemidirect ρ hA
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hHo).isCompact
  have : CompactSpace (galoisSemidirect ρ) := (semidirectHomeomorph ρ).symm.compactSpace
  have : T2Space (galoisSemidirect ρ) := (semidirectHomeomorph ρ).symm.t2Space
  have : TotallyDisconnectedSpace (galoisSemidirect ρ) := (semidirectHomeomorph ρ).symm.totallyDisconnectedSpace
  have hac := semidirectAction_cont ρ hA
  have hE : IsClosed (galoisSemidirectStabilizer ρ D : Set (galoisSemidirect ρ)) := by
    have : (galoisSemidirectStabilizer ρ D : Set (galoisSemidirect ρ)) = ⋂ d ∈ D, ((fun q => semidirectAction ρ q d) ⁻¹' D ∩
        (fun q => semidirectAction ρ q⁻¹ d) ⁻¹' D) := by
      ext q
      simp only [Set.mem_iInter]
      rfl
    rw [this]
    exact isClosed_biInter fun d _ => (hD.preimage (hac.comp (continuous_id.prodMk continuous_const))).inter
      (hD.preimage (hac.comp (continuous_inv.prodMk continuous_const)))
  have : CompactSpace (galoisSemidirectStabilizer ρ D) := isCompact_iff_compactSpace.1 hE.isCompact
  let π : galoisSemidirectStabilizer ρ D →* H := (galoisSemidirectRight ρ).comp (galoisSemidirectStabilizer ρ D).subtype
  have hπ : Continuous π := (sr_cont ρ).comp continuous_subtype_val
  have hsurj : Function.Surjective π := by
    intro σ
    obtain ⟨f, hf⟩ := hk ⟨σ, hH σ.2⟩ σ.2
    refine ⟨⟨semidirectMk ρ f σ, fun d hd => ⟨(hf d).2 hd, (hf _).1 ?_⟩⟩, rfl⟩
    change semidirectAction ρ (semidirectMk ρ f σ) (semidirectAction ρ (semidirectMk ρ f σ)⁻¹ d) ∈ D
    rwa [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  have hker : ProP p π.ker := by
    have : CompactSpace π.ker :=
      isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hπ).isCompact
    have hr : ∀ q : π.ker, galoisSemidirectRight ρ q.1.1 = 1 := fun q => q.2
    let j : π.ker →* F := MonoidHom.mk' (fun q => galoisSemidirectLeft ρ q.1.1) fun a b => by
      change galoisSemidirectLeft ρ (a.1.1 * b.1.1) = _
      rw [galoisSemidirectLeft_mul, hr, map_one, MulAut.one_apply]
    have hj : Continuous j := (continuous_galoisSemidirectLeft ρ).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hinj : Function.Injective j := fun a b h =>
      Subtype.ext (Subtype.ext ((galoisSemidirectEquivProd ρ).injective (Prod.ext h ((hr a).trans (hr b).symm))))
    exact InertiaProjectiveLifting.SectionConsequences.proP_ind p j (hj.isClosedEmbedding hinj).isInducing hP
  obtain ⟨s, hs, hsπ⟩ := InertiaProjectiveLifting.inertiaProjectiveProP_holds p H (galoisSemidirectStabilizer ρ D) π hHo hπ hsurj hker
  have hsr : ∀ σ, galoisSemidirectRight ρ (s σ).1 = σ := hsπ
  let ρ1 : H →* MulAut D := MonoidHom.mk' (fun σ =>
    { toFun := fun d => ⟨semidirectAction ρ (s σ).1 d, ((s σ).2 d d.2).1⟩
      invFun := fun d => ⟨semidirectAction ρ (s σ).1⁻¹ d, ((s σ).2 d d.2).2⟩
      left_inv := fun d => Subtype.ext (by
        change semidirectAction ρ (s σ).1⁻¹ (semidirectAction ρ (s σ).1 d) = d
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
      right_inv := fun d => Subtype.ext (by
        change semidirectAction ρ (s σ).1 (semidirectAction ρ (s σ).1⁻¹ d) = d
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
      map_mul' := fun a b => Subtype.ext (map_mul (semidirectAction ρ (s σ).1) (a : F) b) })
    fun σ τ => MulEquiv.ext fun d => Subtype.ext (by
      change semidirectAction ρ (s (σ * τ)).1 d = semidirectAction ρ (s σ).1 (semidirectAction ρ (s τ).1 d)
      rw [map_mul, Subgroup.coe_mul, map_mul, MulAut.mul_apply])
  refine ⟨H, hH, fun σ => galoisSemidirectLeft ρ (s σ).1, ρ1, hHo,
    ⟨(continuous_galoisSemidirectLeft ρ).comp (continuous_subtype_val.comp hs), fun σ τ => ?_, fun σ d => ?_⟩, ?_⟩
  · show galoisSemidirectLeft ρ (s (σ * τ)).1 = galoisSemidirectLeft ρ (s σ).1 * ρ0 ⟨σ, hH σ.2⟩ (galoisSemidirectLeft ρ (s τ).1)
    rw [map_mul, Subgroup.coe_mul, galoisSemidirectLeft_mul, hsr]
    rfl
  · change semidirectAction ρ (s σ).1 d = _
    rw [semidirectAction_apply₃, hsr]
    rfl
  · exact (hac.comp (((continuous_subtype_val.comp hs).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
