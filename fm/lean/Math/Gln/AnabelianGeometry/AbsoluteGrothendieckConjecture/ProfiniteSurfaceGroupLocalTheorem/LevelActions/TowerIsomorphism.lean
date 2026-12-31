import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Transport.TowerOfCompleteCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.FieldAction.OpenNormalSubgroup

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.LevelActions
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FieldAction₂ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_quotient_action_galois_tower (hSub : ProfiniteSurfaceGroupLocal.Sub_Cut) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1]
    [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] {U N : Subgroup F} {q : U →* F1} {g : ℕ}
    {KK : Type} [Field KK] [Algebra (Qb p) KK] {ac : F →* RingAut KK} (hg : 2 ≤ g) (hU : IsOpen (U : Set F))
    (hq : Up p U q) (hN : QuotientKernel q = N) (h : IsGaloisTowerRamifiedAtCusps (Qb p) ac N (nil F) g) :
    ∃ af : F1 →* RingAut KK, (∀ u : U, ac u = af (q u)) ∧ IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ (nil F1) (U.index * (g - 1) + 1) := by
  obtain ⟨af, g2, a1, a2, a3⟩ := hSub (Qb p) F g 0 (nil F) N U F1 q 0 (nil F1) (nil _) (nil F) KK ac h (malnormal_cusps_of_no_cusps _) hU
    hq.1 hq.2.1 hN (fun c => c.elim0) fun c => c.elim0
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, g = r + 1 := ⟨g - 1, by omega⟩
  obtain rfl : g2 = U.index * (r + 1 - 1) + 1 := by
    rw [Nat.add_sub_cancel]
    push_cast at a3
    zify
    linarith
  exact ⟨af, a1, a2⟩

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
  [T2Space F1] [TotallyDisconnectedSpace F1] {U : Subgroup π.ker} {q : U →* F1} {EU : Subgroup E}

theorem exists_equivariant_algEquiv_of_towers (hUp : ProfiniteSurfaceGroupLocal.Up_Cut) (hSur : Sur_Cut p) (hSub : ProfiniteSurfaceGroupLocal.Sub_Cut) (hTr : Tr_Cut p) (hp : p ≠ 2) {g : ℕ}
    {α β : Fin g → π.ker} {KK : Type} [Field KK] [Algebra (Qb p) KK] {ac : E →* RingAut KK}
    {KK' : Type} [Field KK'] [Algebra (Qb p) KK'] {ac' : E →* RingAut KK'} (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p)))
    (hπ : Continuous π) (hs : Function.Surjective π) (hg : 2 ≤ g) (hP : PreAll α β (nil π.ker)) (hN : IsOpenNormalInExtension p π U)
    (hE : IsOpen (EU : Set E)) (hm : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U) (hq : Up p U q)
    (hA : IsSemilinearTowerAction₂ p π (QuotientKernel q) (nil π.ker) g ac) (hA' : IsSemilinearTowerAction₂ p π (QuotientKernel q) (nil π.ker) g ac') :
    ∃ θ : KK ≃ₐ[Qb p] KK', ∀ (e : E) (z : KK), θ (ac e z) = ac' e (θ z) := by
  have := as_cpt p hπ
  have : CompactSpace EU := isCompact_iff_compactSpace.1 (EU.isClosed_of_isOpen hE).isCompact
  obtain ⟨α1, β1, hM⟩ := hSur π.ker g α β U F1 q hg hP hN.1 hq
  obtain ⟨af, a1, a2⟩ := exists_quotient_action_galois_tower p hSub hg hN.1 hq rfl hA.2.2
  obtain ⟨af', b1, b2⟩ := exists_quotient_action_galois_tower p hSub hg hN.1 hq rfl hA'.2.2
  obtain ⟨κ, hκ⟩ := ac_kap p hUp hπ hN hq
  have ho : IsOpen ((subgroupGaloisProjection p π EU).range : Set (padicAbsGaloisGroup p)) := by
    have h := ac_open p (EU := ⊤) hπ hE le_top isOpen_univ (by
      convert hΓ using 2
      refine le_antisymm ?_ fun σ hσ => ?_
      · rintro _ ⟨e, rfl⟩
        exact (π e).2
      · obtain ⟨e, he⟩ := hs ⟨σ, hσ⟩
        exact ⟨⟨e, trivial⟩, congrArg Subtype.val he⟩)
    rwa [subgroupGaloisProjection, ← MonoidHom.map_range, Subgroup.range_subtype]
  have T := fun e : E => hTr hp F1 _ α1 β1 KK af KK' af' EU (subgroupGaloisProjection p π EU) (ac.comp EU.subtype)
    (ac'.comp EU.subtype) (κ.comp EU.subtype) (π e : padicAbsGaloisGroup p) (κ e) ((hUp p π.ker U hN.1).2 F1 q hq).1 hM a2 b2
    (action_compatible_subgroupGaloisProjection p hπ hq.2.1 hm ho (fun d => hA.1 d) (fun z => (hA.2.1 z).preimage continuous_subtype_val) a1)
    (action_compatible_subgroupGaloisProjection p hπ hq.2.1 hm ho (fun d => hA'.1 d) (fun z => (hA'.2.1 z).preimage continuous_subtype_val) b1)
    (fun d f => ⟨extendedAction_conj_eq p hq.2.1 hm (fun e => (hκ e).2) a1 d f, extendedAction_conj_eq p hq.2.1 hm (fun e => (hκ e).2) b1 d f⟩)
    (hκ e).1 (ac_germ p hπ hN hE hm ho κ e)
  obtain ⟨θ, ⟨t1, t2⟩, -⟩ := T 1
  rw [map_one] at t1 t2
  have t1' : ∀ s : Qb p, θ (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK' s := t1
  have t2' : ∀ (f : F1) (z : KK), θ (af f z) = af' f (θ z) := t2
  refine ⟨AlgEquiv.ofRingEquiv (f := θ) t1', fun e z => ?_⟩
  have cj : ∀ {K : Type} [Field K] {c : E →* RingAut K} {a : F1 →* RingAut K},
      (∀ u : U, c ((u : π.ker) : E) = a (q u)) → ∀ (f : F1) (w : K), c e (a f w) = a (κ e f) (c e w) := by
    intro K _ c a h f w
    obtain ⟨u, rfl⟩ := hq.2.1 f
    rw [← (hκ e).2 u ⟨_, hN.2 e _ u.2⟩ rfl, ← h, ← h, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
    simp
  have h := (T e).unique (y₁ := (ac e : KK ≃+* KK).trans θ) (y₂ := θ.trans (ac' e : KK' ≃+* KK'))
    ⟨fun s => by rw [RingEquiv.trans_apply, hA.1 e s, t1'], fun f w => by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, ← t2']
      exact congrArg θ (cj a1 f w)⟩
    ⟨fun s => by rw [RingEquiv.trans_apply, t1', hA'.1 e s], fun f w => by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, t2']
      exact cj b1 f _⟩
  exact DFunLike.congr_fun h z

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.LevelActions
