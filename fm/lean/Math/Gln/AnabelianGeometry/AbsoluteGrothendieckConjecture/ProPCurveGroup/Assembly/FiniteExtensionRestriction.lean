import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Rank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {M L Ω : Type} [Field M] [Field L] [Field Ω] [Algebra M L] [Algebra L Ω] [Algebra M Ω] [IsScalarTower M L Ω]

theorem as_open_fix [Algebra.IsAlgebraic L Ω] (z : Ω) : {σ : Ω ≃ₐ[L] Ω | σ z = z} ∈ nhds (1 : Ω ≃ₐ[L] Ω) := by
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨IntermediateField.adjoin L {z}, IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic z).isIntegral, fun σ hσ => ?_⟩
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z (IntermediateField.mem_adjoin_simple_self L z)

theorem as_res_cont [Algebra.IsAlgebraic L Ω] :
    Continuous (AlgEquiv.restrictScalarsHom M : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[M] Ω)) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff M Ω s).1 hs
  let b := Module.finBasis M E
  have : (⋂ i, {σ : Ω ≃ₐ[L] Ω | σ (b i : Ω) = b i}) ∈ nhds (1 : Ω ≃ₐ[L] Ω) :=
    Filter.iInter_mem.2 fun i => as_open_fix _
  refine Filter.mem_map.2 (Filter.mem_of_superset this fun σ hσ => hEs ?_)
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_
  have h1 : ((σ.restrictScalars M).toLinearMap.comp E.val.toLinearMap) = E.val.toLinearMap :=
    b.ext fun i => Set.mem_iInter.1 hσ i
  exact LinearMap.congr_fun h1 ⟨z, hz⟩

theorem as_conj (T : Ω ≃+* Ω) (h : ∀ z : M, ∃ z' : M, T (algebraMap M Ω z') = algebraMap M Ω z) (γ : Ω ≃ₐ[M] Ω) :
    ∃ γ' : Ω ≃ₐ[M] Ω, ∀ z : Ω, γ' (T z) = T (γ z) := by
  refine ⟨AlgEquiv.ofRingEquiv (f := (T.symm.trans γ.toRingEquiv).trans T) fun z => ?_, fun z => by simp⟩
  obtain ⟨z', hz⟩ := h z
  rw [← hz]
  simp

theorem as_quot (T T' : Ω ≃+* Ω) (a : RingAut M) (h : ∀ z : M, T (algebraMap M Ω z) = algebraMap M Ω (a z))
    (h' : ∀ z : M, T' (algebraMap M Ω z) = algebraMap M Ω (a z)) : ∃ δ : Ω ≃ₐ[M] Ω, ∀ z : Ω, δ (T z) = T' z := by
  refine ⟨AlgEquiv.ofRingEquiv (f := T.symm.trans T') fun z => ?_, fun z => by simp⟩
  obtain ⟨z, rfl⟩ := a.surjective z
  have h1 : T.symm (algebraMap M Ω (a z)) = algebraMap M Ω z := by rw [← h, RingEquiv.symm_apply_apply]
  rw [RingEquiv.trans_apply, h1, h']
end

theorem as_lift {G F F' : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group F] [TopologicalSpace F]
    [Group F'] [TopologicalSpace F'] [T2Space F'] (π' : G →* F') (f : G →* F) (hc : Continuous π')
    (hs : Function.Surjective π') (hf : Continuous f) (hk : ∀ γ : G, π' γ = 1 → f γ = 1) :
    ∃ q : F' →* F, Continuous q ∧ ∀ γ : G, q (π' γ) = f γ := by
  have hq := fun γ => π'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) ⟨f, fun γ h => hk γ h⟩ γ
  refine ⟨_, ?_, hq⟩
  rw [(hc.isClosedMap.isQuotientMap hc hs).continuous_iff]
  exact hf.congr fun γ => (hq γ).symm

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem as_eq_one (y : F) (h : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → y ∈ N) : y = 1 := by
  by_contra hy
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := y)) (by simpa using Ne.symm hy)
  exact hN (h N.toSubgroup N.isNormal' N.isOpen') rfl

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]
  {L : Type} [Field L] [Algebra M L] [FiniteDimensional M L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
  [Algebra k L] [IsScalarTower k (RatFunc k) L] [IsScalarTower k M L] [Algebra L Ω] [IsScalarTower M L Ω]

theorem as_over_fin (S : Finset (Place k M)) :
    {W : Place k L | ∃ V ∈ S, W.1.comap (algebraMap M L) = V.1}.Finite := by
  have : {W : Place k L | ∃ V ∈ S, W.1.comap (algebraMap M L) = V.1} =
      ⋃ V ∈ S, {W : Place k L | W.1.comap (algebraMap M L) = V.1} := by
    ext W
    simp
  rw [this]
  refine S.finite_toSet.biUnion fun V _ => ?_
  obtain ⟨t, ht⟩ := cutex_exists_isUnif V
  exact ((fund (k := k) (F := M) L).2 V t ht).1

theorem as_kill [Algebra.IsAlgebraic L Ω] {S : Finset (Place k M)} {S' : Finset (Place k L)} {π : (Ω ≃ₐ[M] Ω) →* F}
    (hπ : Grp p S π) (hP : ProP p F) (hS : ∀ W : Place k L, ∀ V ∈ S, W.1.comap (algebraMap M L) = V.1 → W ∈ S')
    (γ : Ω ≃ₐ[L] Ω) (hγ : FixesMaxProPUnramifiedExtension p S' γ) : π (AlgEquiv.restrictScalarsHom M γ) = 1 := by
  refine as_eq_one _ fun N hN hNo => ?_
  let f : (Ω ≃ₐ[L] Ω) →* F := π.comp (AlgEquiv.restrictScalarsHom M)
  refine hγ (N.comap f) (hN.comap f) (hNo.preimage (hπ.1.comp as_res_cont)) ?_ fun W O δ hW hδ => ?_
  · obtain ⟨e, he⟩ := hP N hNo hN
    have h1 : (N.comap f).index ∣ p ^ e := by
      rw [Subgroup.index_comap, ← he]
      exact Subgroup.relIndex_dvd_index_of_normal _ _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 h1
    exact ⟨j, hj⟩
  · obtain ⟨V, hV⟩ := (fund (k := k) (F := M) L).1 W
    have h1 : π (AlgEquiv.restrictScalarsHom M δ) = 1 := by
      refine (hπ.2.2 _).2 fun N' _ _ _ h => h V O _ (fun hVS => hW (hS W V hVS hV)) ⟨?_, hδ.2⟩
      rw [← hV, ← hδ.1, IsScalarTower.algebraMap_eq M L Ω]
      rfl
    show f δ ∈ N
    rw [show f δ = 1 from h1]
    exact N.one_mem

end
end AbsoluteGrothendieck.CurveSurfaceGroup
