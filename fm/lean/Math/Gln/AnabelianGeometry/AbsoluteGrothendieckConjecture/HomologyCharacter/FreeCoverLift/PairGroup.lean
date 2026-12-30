import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.CompatiblePairsGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.RelationCommutatorFilling

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.FreeCoverLift
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
  AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.InertiaProjectiveLifting.Lift Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure freeCoverOfSurfaceGroupAction {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
    {g : ℕ} (gen : Fin g × Fin 2 → Ph) (pr : Ph →* F) : Prop where
  proP : ProP p Ph
  free : FreeSys p (⊤ : Subgroup Ph) (g * 2) (surfaceBasisTop gen)
  projectionProperty : Continuous pr
  projectionDatum : Function.Surjective pr
  ker : ∀ v : Ph, pr v = 1 ↔ v ∈ surfaceRelatorClosure gen
  act : isJointlyContinuousAction p H0 F ρ

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  (ρ : H0 →* MulAut F) {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
  [CompactSpace Ph] [T2Space Ph] {g : ℕ} (gen : Fin g × Fin 2 → Ph) (pr : Ph →* F)

def compatibleAutPairGroup (_hpre : freeCoverOfSurfaceGroupAction p ρ gen pr) : Subgroup (H0 × MulAut Ph) where
  carrier := {q | Continuous q.2 ∧ ∀ v : Ph, pr (q.2 v) = ρ q.1 (pr v)}
  mul_mem' := fun {q q2} hq hq2 => ⟨hq.1.comp hq2.1, fun v => by
    show pr (q.2 (q2.2 v)) = ρ (q.1 * q2.1) (pr v)
    rw [hq.2, hq2.2, map_mul]
    rfl⟩
  one_mem' := ⟨continuous_id, fun v => by simp⟩
  inv_mem' := fun {q} hq => ⟨Continuous.continuous_symm_of_equiv_compact_to_t2 (f := q.2.toEquiv) hq.1,
    fun v => by
      show pr ((q.2⁻¹ : MulAut Ph) v) = ρ q.1⁻¹ (pr v)
      have h1 := hq.2 ((q.2⁻¹ : MulAut Ph) v)
      rw [MulAut.apply_inv_self] at h1
      rw [map_inv, h1, MulAut.inv_apply_self]⟩
end

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (ρ : H0 →* MulAut F) {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
  [CompactSpace Ph] [T2Space Ph] [TotallyDisconnectedSpace Ph] {g : ℕ} (gen : Fin g × Fin 2 → Ph)
  (pr : Ph →* F) (hpre : freeCoverOfSurfaceGroupAction p ρ gen pr)

def compatiblePairCoordinates (q : compatibleAutPairGroup p ρ gen pr hpre) : H0 × (Fin g × Fin 2 → Ph) :=
  (q.1.1, fun s => q.1.2 (gen s))

instance compatibleAutPairGroup_topologicalSpace : TopologicalSpace (compatibleAutPairGroup p ρ gen pr hpre) :=
  TopologicalSpace.induced (compatiblePairCoordinates p ρ gen pr hpre) inferInstance

theorem continuous_pairGroup_inclusion : Continuous (compatiblePairCoordinates p ρ gen pr hpre) := continuous_induced_dom

theorem compatiblePair_apply_eq_endOfBasisImages (q : compatibleAutPairGroup p ρ gen pr hpre) (v : Ph) :
    q.1.2 v = endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) (compatiblePairCoordinates p ρ gen pr hpre q).2 v :=
  DFunLike.congr_fun (endOfBasisImages_uniq p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) _
    q.1.2.toMonoidHom q.2.1 (fun _ => rfl)) v

theorem injective_pairGroup_inclusion : Function.Injective (compatiblePairCoordinates p ρ gen pr hpre) := by
  intro q q' h
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg Prod.fst h : (compatiblePairCoordinates p ρ gen pr hpre q).1 = (compatiblePairCoordinates p ρ gen pr hpre q').1)
  · apply MulEquiv.ext
    intro v
    rw [compatiblePair_apply_eq_endOfBasisImages, compatiblePair_apply_eq_endOfBasisImages, h]

def compatibleCoordinateSet : Set (H0 × (Fin g × Fin 2 → Ph)) :=
  {z | ∀ s : Fin g × Fin 2, pr (z.2 s) = ρ z.1 (pr (gen s))}

include hpre in
theorem c_Z_closed : IsClosed (compatibleCoordinateSet p ρ gen pr) := by
  unfold compatibleCoordinateSet
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun s => isClosed_eq
    (hpre.projectionProperty.comp ((continuous_apply s).comp continuous_snd)) ?_
  exact hpre.act.comp (continuous_fst.prodMk continuous_const)

include hpre in
theorem c_rho_cont (σ : H0) : Continuous (ρ σ) :=
  hpre.act.comp (continuous_const.prodMk continuous_id)

theorem proj_endOfBasisImages_eq_action (hPF : ProP p F) (σ : H0) (u : Fin g × Fin 2 → Ph)
    (hu : ∀ s, pr (u s) = ρ σ (pr (gen s))) (v : Ph) :
    pr (endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) u v) = ρ σ (pr v) :=
  DFunLike.congr_fun (dbl_uniq p gen 1 (universal_property_of_freeSys p gen hpre.free) (map_one _) F hPF
    (pr.comp (endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) u))
    ((ρ σ).toMonoidHom.comp pr)
    (hpre.projectionProperty.comp (endOfBasisImages_cont p gen hpre.proP _ u))
    ((c_rho_cont p ρ gen pr hpre σ).comp hpre.projectionProperty)
    (fun s => by
      simp only [MonoidHom.comp_apply, endOfBasisImages_gen, hu s]
      rfl)) v

theorem endOfBasisImages_surjective_of_lift (hPF : ProP p F) (σ : H0) (u : Fin g × Fin 2 → Ph)
    (hu : ∀ s, pr (u s) = ρ σ (pr (gen s))) :
    Function.Surjective (endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) u) := by
  rw [← MonoidHom.range_eq_top]
  apply eq_top_of_forall_zmod_hom_trivial p hpre.proP
  · rw [MonoidHom.coe_range]
    exact (isCompact_range (endOfBasisImages_cont p gen hpre.proP _ u)).isClosed
  · intro t ht hk
    ext v
    obtain ⟨v', hv'⟩ := hpre.projectionDatum ((ρ σ)⁻¹ (pr v))
    have h1 := proj_endOfBasisImages_eq_action p ρ gen pr hpre hPF σ u hu v'
    rw [hv', MulAut.apply_inv_self] at h1
    have h2 : (endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) u v')⁻¹ * v ∈ surfaceRelatorClosure gen := by
      rw [← hpre.ker, map_mul, map_inv, h1, inv_mul_cancel]
    have h3 := zmod_hom_eq_one_of_mem_relatorSubgroup p gen t ht _ h2
    rw [map_mul, map_inv, hk _ ⟨v', rfl⟩, inv_one, one_mul] at h3
    rw [h3]
    rfl

end
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.FreeCoverLift
