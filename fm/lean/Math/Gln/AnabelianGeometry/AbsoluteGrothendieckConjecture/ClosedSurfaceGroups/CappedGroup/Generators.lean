import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.CappedGroupWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem closed_subgroup_eq_top_of_generators_mem (hP : ProP p F) (hM : MarkSys p α β x) (S : Subgroup F)
    (hS : IsClosed (S : Set F)) (ha : ∀ i, α i ∈ S) (hb : ∀ i, β i ∈ S) (hx : ∀ c, x c ∈ S) :
    S = ⊤ := by
  rw [eq_top_iff]
  intro z _
  by_contra hz
  have hU : IsOpen {w : F | z * w⁻¹ ∉ S} :=
    (hS.preimage (continuous_const.mul continuous_inv)).isOpen_compl
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    (by simpa using hz)
  obtain ⟨s, hs, hsz⟩ := CuspWeights.exists_mem_coset_of_generators_mem p hP hM S ha hb hx N.toSubgroup N.isOpen' z
  exact hN hsz (by simpa using hs)

theorem x_cusp (c : Fin n) : x c ∈ Cusp x :=
  ⟨c, 1, by
    rw [one_mul, inv_one, mul_one]
    exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩

theorem finrank_capped_homs_le_two_mul_genus (hP : ProP p F) (hM : MarkSys p α β x) :
    Module.finrank ℂ_[p] (HCb p x (⊤ : Subgroup F)) ≤ 2 * g := by
  let L : HCb p x (⊤ : Subgroup F) →ₗ[ℂ_[p]] (Fin g → ℂ_[p]) × (Fin g → ℂ_[p]) :=
    { toFun := fun f => (fun i => ((f : ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : (⊤ : Subgroup F) → ℂ_[p]) ⟨α i, trivial⟩,
        fun i => ((f : ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : (⊤ : Subgroup F) → ℂ_[p]) ⟨β i, trivial⟩)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h1 : ∀ i, ((f : ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : (⊤ : Subgroup F) → ℂ_[p]) ⟨α i, trivial⟩ = 0 :=
      fun i => congrFun (congrArg Prod.fst hf) i
    have h2 : ∀ i, ((f : ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : (⊤ : Subgroup F) → ℂ_[p]) ⟨β i, trivial⟩ = 0 :=
      fun i => congrFun (congrArg Prod.snd hf) i
    have htop := closed_subgroup_eq_top_of_generators_mem p hP hM (CappedGroupWeights.homKernelSubgroup p ⊤ _ f.1.2)
      (CappedGroupWeights.isClosed_homKernelSubgroup p ⊤ isClosed_univ _ f.1.2) (fun i => ⟨trivial, h1 i⟩)
      (fun i => ⟨trivial, h2 i⟩) (fun c => ⟨trivial, f.2 ⟨x c, trivial⟩ (x_cusp c)⟩)
    apply Subtype.ext
    apply Subtype.ext
    funext z
    have hz : (z : F) ∈ CappedGroupWeights.homKernelSubgroup p ⊤ _ f.1.2 := by rw [htop]; trivial
    obtain ⟨_, h0⟩ := hz
    exact h0
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  omega

theorem exists_proper_open_subgroup_containing_cusps (hM : MarkSys p α β x) (hg : 1 ≤ g) :
    ∃ N : Subgroup F, IsOpen (N : Set F) ∧ 2 ≤ N.index ∧ ∀ d ∈ Cusp x, d ∈ N := by
  classical
  let i0 : Fin g := ⟨0, hg⟩
  obtain ⟨t, ⟨ht, hta, -, htx⟩, -⟩ := hM.2.2.2 (Multiplicative (ZMod p))
    (IsPGroup.of_card (n := 1) (by simp)) (fun i => if i = i0 then Multiplicative.ofAdd 1 else 1)
    (fun _ => 1) (fun _ => 1) (by simp [rel])
  have hNo : IsOpen (t.ker : Set F) := ht.isOpen_fiber 1
  have : Finite (F ⧸ t.ker) := t.ker.quotient_finite_of_isOpen hNo
  have : t.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have h0 : t.ker.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have h1 : t.ker.index ≠ 1 := by
    intro h
    rw [Subgroup.index_eq_one] at h
    have hm : α i0 ∈ t.ker := by rw [h]; trivial
    rw [MonoidHom.mem_ker, hta, if_pos rfl] at hm
    exact one_ne_zero (Multiplicative.ofAdd.injective hm : (1 : ZMod p) = 0)
  refine ⟨t.ker, hNo, by omega, ?_⟩
  rintro d ⟨c, s, hd⟩
  refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ?_)
    (t.ker.isClosed_of_isOpen hNo) hd
  rw [MonoidHom.mem_ker, map_mul, map_mul, htx, mul_one, map_inv, mul_inv_cancel]
end

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.CappedGroupWeights₂
