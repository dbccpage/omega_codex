import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.CompleteCurveGroup.QuotientsOfSameType
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.LevelActions.ActionOnLevelField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.LevelActions.TowerIsomorphism

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ChainOfTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain hiding TowerWithResidualKernel
open AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.CompleteCurveGroup
noncomputable section

theorem exists_open_subgroup_seq_inter_trivial {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {g : ℕ} {α β : Fin g → F} (hP : PreAll α β (nil F)) :
    ∃ V : ℕ → Subgroup F, (∀ i : ℕ, IsOpen (V i : Set F)) ∧ ∀ f : F, (∀ i : ℕ, f ∈ V i) → f = 1 := by
  classical
  refine ⟨fun i => ⨅ t : {t : F →* Equiv.Perm (Fin i) // IsLocallyConstant t}, t.1.ker, fun i => ?_, fun f hf => ?_⟩
  · haveI : Finite {t : F →* Equiv.Perm (Fin i) // IsLocallyConstant t} := by
      exact Finite.of_injective (fun t => ((fun j => t.1 (α j)), fun j => t.1 (β j))) fun t t' h => Subtype.ext
        (locallyConstant_hom_ext_closed_surface hP t.2 t'.2 (congrFun (congrArg Prod.fst h)) (congrFun (congrArg Prod.snd h)))
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun t => t.2.isOpen_fiber 1
  · by_contra h1
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := f)) (fun h => h1 (Set.mem_singleton_iff.1 h).symm)
    haveI : Finite (F ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
    let i := Nat.card (F ⧸ N.toSubgroup)
    let eq : (F ⧸ N.toSubgroup) ≃ Fin i := Finite.equivFin _
    let t : F →* Equiv.Perm (Fin i) := (eq.permCongrHom : _ ≃* _).toMonoidHom.comp
      ((MulAction.toPermHom (F ⧸ N.toSubgroup) (F ⧸ N.toSubgroup)).comp (QuotientGroup.mk' N.toSubgroup))
    have hq : IsLocallyConstant (QuotientGroup.mk' N.toSubgroup) := by
      haveI : DiscreteTopology (F ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
      exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
    have ht : IsLocallyConstant t := hq.comp fun a => eq.permCongrHom (MulAction.toPermHom _ (F ⧸ N.toSubgroup) a)
    have h2 : t f = 1 := Subgroup.mem_iInf.1 (hf i) ⟨t, ht⟩
    have h3 : MulAction.toPermHom (F ⧸ N.toSubgroup) (F ⧸ N.toSubgroup) (f : F ⧸ N.toSubgroup) = 1 :=
      eq.permCongrHom.injective (h2.trans (map_one _).symm)
    have h4 : (f : F ⧸ N.toSubgroup) = 1 := by
      have := congrArg (fun s : Equiv.Perm (F ⧸ N.toSubgroup) => s 1) h3
      simpa using this
    exact hN ((QuotientGroup.eq_one_iff f).1 h4) rfl

variable (p : ℕ) [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

structure TowerWithProPResidualKernel (π : E →* Γ) (g : ℕ) : Type 1 where
  U : Subgroup π.ker
  EU : Subgroup E
  F1 : Type
  [iG : Group F1]
  [iT : TopologicalSpace F1]
  [iTG : IsTopologicalGroup F1]
  [iC : CompactSpace F1]
  [iH : T2Space F1]
  [iD : TotallyDisconnectedSpace F1]
  q : U →* F1
  KK : Type
  [iF : Field KK]
  [iA : Algebra (Qb p) KK]
  ac : E →* RingAut KK
  nml : IsOpenNormalInExtension p π U
  opn : IsOpen (EU : Set E)
  mem : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U
  up : Up p U q
  at_ : IsSemilinearTowerAction₂ p π (QuotientKernel q) (nil π.ker) g ac

attribute [instance] TowerWithProPResidualKernel.iG TowerWithProPResidualKernel.iT TowerWithProPResidualKernel.iTG TowerWithProPResidualKernel.iC TowerWithProPResidualKernel.iH TowerWithProPResidualKernel.iD TowerWithProPResidualKernel.iF TowerWithProPResidualKernel.iA

variable [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem exists_level_with_subgroup_eq (hU : ProfiniteSurfaceGroupLocal.Up_Cut) (hSur : Sur_Cut p) (hPl : ProPCurveIsomorphisms.Plc_Cut p) (hTr : Tr_Cut p) (hC : Cmp_Cut p)
    (hp : p ≠ 2) {π : E →* Γ} {g : ℕ} {α β : Fin g → π.ker} (hπ : Continuous π) (hg : 2 ≤ g)
    (hP : PreAll α β (nil π.ker)) {U : Subgroup π.ker} (hN : IsOpenNormalInExtension p π U)
    (hH : Lev p (cC p (U.index * (g - 1) + 1)) π U) : ∃ L : TowerWithProPResidualKernel p π g, L.U = U := by
  have := as_cpt p hπ
  obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hQ, hc⟩ := hH
  have hQ' := hQ
  obtain ⟨q1, q2, q3, q4, q5, -, -, -, -, q10⟩ := hQ'
  have := as_cpt p q4
  obtain ⟨a, b, hM⟩ := hSur π.ker g α β U π1.ker q hg hP hN.1 q10
  obtain ⟨KK, _, _, ac, af, b1, b2, b3, b4⟩ := LevelActions.exists_action_on_level_field p hU hPl hTr hp hπ hN hQ hM hc
  have hlin : Lin (Qb p) (ac.comp π.ker.subtype) := by
    refine ⟨fun f c => ?_, fun z => (b2 z).preimage continuous_subtype_val⟩
    have h := b1 (f : E) c
    rw [show π (f : E) = 1 from f.2] at h
    exact h
  have hg := hC hp π.ker g α β U π1.ker q KK (ac.comp π.ker.subtype) af hg hP hN.1 (as_normal p hN) q10 hlin b3 b4
  exact ⟨{ U := U, EU := EU, F1 := π1.ker, q := q, KK := KK, ac := ac, nml := hN, opn := q1, mem := q2, up := q10,
           at_ := ⟨b1, b2, hg⟩ }, rfl⟩

theorem exists_next_tower_embedding (hU : ProfiniteSurfaceGroupLocal.Up_Cut) (hS : ProfiniteSurfaceGroupLocal.Step_Cut p) (hSur : Sur_Cut p) (hSub : ProfiniteSurfaceGroupLocal.Sub_Cut) (hTr : Tr_Cut p)
    (hp : p ≠ 2) {π : E →* Γ} {g : ℕ} {α β : Fin g → π.ker} (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hs : Function.Surjective π) (hg : 2 ≤ g) (hP : PreAll α β (nil π.ker)) (L L' : TowerWithProPResidualKernel p π g) (hle : L'.U ≤ L.U) :
    ∃ j : L.KK →ₐ[Qb p] L'.KK, (∀ (e : E) (z : L.KK), j (L.ac e z) = L'.ac e (j z)) ∧
      ∀ z : L'.KK, (∀ f ∈ QuotientKernel L.q, L'.ac (f : E) z = z) → ∃ w : L.KK, j w = z := by
  have := as_cpt p hπ
  obtain ⟨-, u2, -, u4, u5⟩ := (hU p π.ker L.U L.nml.1).2 L.F1 L.q L.up
  have hn : ∀ (e : E), ∀ u ∈ QuotientKernel L.q, MulAut.conjNormal e u ∈ QuotientKernel L.q := by
    rintro e _ ⟨u, hu, rfl⟩
    obtain ⟨κ, -, hκ⟩ := u4 (MulAut.conjNormal e) (as_cont p π e) (as_iff p L.nml e)
    refine ⟨⟨_, L.nml.2 e u u.2⟩, ?_, rfl⟩
    have h := hκ u ⟨_, L.nml.2 e u u.2⟩ rfl
    rw [show L.q u = 1 from hu, map_one] at h
    exact h
  obtain ⟨K, _, _, al, i, c1, c2, c3⟩ := hS Γ E π g 0 _ (QuotientKernel L'.q) (QuotientKernel L.q) L'.KK L'.ac hπ L'.at_
    (u5 L'.U L'.F1 L'.q hle L'.nml.1 L'.up) u2 hn
  obtain ⟨θ, hθ⟩ := LevelActions.exists_equivariant_algEquiv_of_towers p hU hSur hSub hTr hp hΓ hπ hs hg hP L.nml L.opn L.mem L.up L.at_ c1
  refine ⟨i.comp θ.toAlgHom, fun e z => ?_, fun z hz => ?_⟩
  · change i (θ _) = L'.ac e (i (θ z))
    rw [hθ, c2]
  · obtain ⟨w, rfl⟩ := c3 z hz
    exact ⟨θ.symm w, by simp⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ChainOfTowers
