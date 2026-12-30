import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem as_seq {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {m : ℕ} (e : Fin m → F) (he : FreeAll e) :
    ∃ V : ℕ → Subgroup F, (∀ i : ℕ, IsOpen (V i : Set F)) ∧ ∀ f : F, (∀ i : ℕ, f ∈ V i) → f = 1 := by
  classical
  refine ⟨fun i => ⨅ t : {t : F →* Equiv.Perm (Fin i) // IsLocallyConstant t}, t.1.ker, fun i => ?_, fun f hf => ?_⟩
  · haveI : Finite {t : F →* Equiv.Perm (Fin i) // IsLocallyConstant t} := by
      refine Finite.of_injective (fun t (j : Fin m) => t.1 (e j)) fun t t' h => Subtype.ext ?_
      obtain ⟨u, -, hu⟩ := he (Equiv.Perm (Fin i)) fun j => t.1 (e j)
      exact (hu t.1 ⟨t.2, fun _ => rfl⟩).trans (hu t'.1 ⟨t'.2, fun j => (congrFun h j).symm⟩).symm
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

structure TowerWithResidualKernel (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) (g : ℕ) : Type 1 where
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
  g1 : ℕ
  n1 : ℕ
  α1 : Fin g1 → F1
  β1 : Fin g1 → F1
  y : Fin n1 → F1
  cb : Fin n1 → Fin n
  tb : Fin n1 → π.ker
  KK : Type
  [iF : Field KK]
  [iA : Algebra (Qb p) KK]
  ac : E →* RingAut KK
  nml : IsOpenNormalInExtension p π U
  opn : IsOpen (EU : Set E)
  mem : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U
  up : Up p U q
  listsCuspDoubleCosets₂ : ListsCuspDoubleCosets x U cb tb
  img : Img x q cb tb y
  mark : MarkSys p α1 β1 y
  at_ : IsSemilinearTowerAction₂ p π (QuotientKernel q) x g ac

attribute [instance] TowerWithResidualKernel.iG TowerWithResidualKernel.iT TowerWithResidualKernel.iTG TowerWithResidualKernel.iC TowerWithResidualKernel.iH TowerWithResidualKernel.iD TowerWithResidualKernel.iF TowerWithResidualKernel.iA

theorem as_normal {π : E →* Γ} {U : Subgroup π.ker} (h : IsOpenNormalInExtension p π U) : U.Normal :=
  ⟨fun u hu f => by
    have h1 := h.2 (f : E) u hu
    have h2 : MulAut.conjNormal (f : E) u = f * u * f⁻¹ := Subtype.ext (by simp)
    rwa [h2] at h1⟩

theorem as_iff {π : E →* Γ} {U : Subgroup π.ker} (h : IsOpenNormalInExtension p π U) (e : E) (f : π.ker) :
    MulAut.conjNormal e f ∈ U ↔ f ∈ U :=
  ⟨fun hf => by simpa using h.2 e⁻¹ _ hf, h.2 e f⟩

theorem as_cont (π : E →* Γ) (e : E) : Continuous (MulAut.conjNormal e : MulAut π.ker) := by
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ (MulAut.conjNormal e : MulAut π.ker)) = fun f : π.ker => e * (f : E) * e⁻¹ := by
    funext f; simp
  rw [this]
  fun_prop

variable [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem as_cpt {π : E →* Γ} (h : Continuous π) : CompactSpace π.ker :=
  isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_singleton.preimage h))

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain
