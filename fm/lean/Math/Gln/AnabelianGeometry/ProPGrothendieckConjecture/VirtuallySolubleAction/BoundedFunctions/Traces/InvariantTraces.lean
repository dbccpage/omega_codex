import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Traces.AutomorphismClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
theorem exists_lift_basis_of_map {C X Y : Type} [Field C] [AddCommGroup X] [Module C X] [AddCommGroup Y] [Module C Y] (W : Submodule C X) [FiniteDimensional C W] (f : X →ₗ[C] Y) :
    ∃ (r : ℕ) (c : Fin r → X), (∀ i, c i ∈ W) ∧ (LinearIndependent C fun i => f (c i)) ∧ span C (Set.range fun i => f (c i)) = W.map f := by
  let β := finBasis C (W.map f)
  choose c cm ce using fun i => (β i).2
  refine ⟨_, c, cm, by simp only [ce]; exact β.linearIndependent.map' _ (ker_subtype _), ?_⟩
  simp only [ce]; rw [show (fun i => (β i).1) = Submodule.subtype _ ∘ β from rfl, Set.range_comp, span_image, β.span_eq, map_subtype_top]
set_option maxHeartbeats 400000 in
theorem movingPartHasNonzeroTrace_of_hypotheses (bf : BoundedFunctionRingProperties) (_ : SpansStabiliseUniformly) (ul : CommonConstituentsAreRare) (tr : CommutatorsUnipotentOfSubtorus) (a0 : A0) (jz : DerivedLengthBounded) : MovingPartHasNonzeroTrace := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le op M ra tm hy
  have fv := fun O o => (kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 O O o o).1
  have cr := fun O => exists_cr_le_of_fv (U := O) (fv ⊤ isOpen_univ)
  have ke := deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p U (fv U op)
  obtain ⟨_, _, pu, n, x, θ, f4, f5, f6⟩ := fv U op
  have tg := (bf p U _ x θ pu f4 f5 f6).2.1
  have fd := i1_fd (p := p) x f6
  obtain ⟨O₁, d, c₁, ev⟩ := (ke U le op).1 _ _ ra.2 ((ke U le op).1 _ _ tm (ul p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op))
  obtain ⟨O₂, l₂, c₂⟩ := cr (O₁ ⊓ U) (c₁.1.inter op)
  obtain ⟨st, -, -, -, α, nd, ul⟩ := ev O₂ (l₂.trans inf_le_left) d le_rfl c₂
  obtain ⟨W, -, -, -, -, hF⟩ := (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds p Q g a b G₀ h1 h2 h3 h4 h5 U (uc p U) M op (fun _ _ => rfl) fun ψ c => (st ψ c).1).2.1
  rw [ra.1] at hF
  replace hF := (hF _ fun _ => Iff.rfl).1
  obtain ⟨e, jz⟩ := jz (finrank (Br p U) W)
  obtain ⟨ψ, lc, ⟨hy, -, ul⟩, tm, rk⟩ := exists_finiteOrderCharacter_of_generic (generic_at_finiteOrder_and (generic_at_finiteOrder_and hy ul) (tg _ (Th_and_of_isDomain (ev O₂ (l₂.trans inf_le_left) (d + e) (Nat.le_add_right ..) c₂).2.1 hF)))
  have fm := fun χ c => finiteDimensional_of_le (st χ c).2.1
  suffices key : M ψ ≤ TwistedCoboundaries ψ by
    have : HoldsOffThinSet fun χ : Pt p U => finrank ℂ_[p] (TwistedCoboundaries ψ) ≤ finrank ℂ_[p] (TwistedCoboundaries χ) := by
      by_cases n : ∀ y, ψ y = 1
      · exact Th_of_forall_continuous fun _ _ => by rw [TwistedCoboundaries, show (fun u => ψ u - 1) = 0 from funext fun y => sub_eq_zero.2 (n y), span_zero_singleton, finrank_bot]; exact Nat.zero_le _
      obtain ⟨y, n⟩ := not_forall.1 n
      refine ⟨_, sub_mem (character_apply_mem_boundedFunctions y) (character_apply_mem_boundedFunctions 1), ⟨ψ, trivial, lc.continuous, by simpa [sub_eq_zero]⟩, fun χ _ _ o => ?_⟩
      exact ((finrank_span_singleton (Function.ne_iff.2 ⟨y, sub_ne_zero.2 n⟩)).trans (finrank_span_singleton (Function.ne_iff.2 ⟨y, by simpa using o⟩)).symm).le
    refine holdsOffThinSubset_mono (Th_and_of_isDomain hF this) fun χ _ c o => ?_
    have := fm χ c
    rw [← key.antisymm (st ψ lc.continuous).1, rk, ← o.1] at o
    exact (eq_of_le_of_finrank_le (st χ c).1 o.2).symm
  have cψ : Continuous ψ := lc.continuous
  have := fm ψ cψ
  obtain ⟨-, mz, st⟩ := st ψ cψ
  obtain ⟨O, h, ok⟩ : ∃ O ≤ U, O.subgroupOf U = ψ.ker := ⟨_, Subgroup.map_subtype_le ψ.ker, Subgroup.comap_map_eq_self_of_injective U.subtype_injective _⟩
  have o : ∀ y : U, y.1 ∈ O ↔ ψ y = 1 := SetLike.ext_iff.1 ok
  have oo : IsOpen (O : Set Q) := by rw [← Subgroup.map_subgroupOf_eq_of_le h, ok]; exact op.isOpenMap_subtype_val _ (lc {1})
  obtain ⟨O₃, l₃, c₃⟩ := cr O oo
  obtain ⟨n₂, -, k₂⟩ := (ke U le op).2 O₂ (l₂.trans inf_le_right) c₂
  generalize hD : dr (HomologyTrivialStabilizer p κ.range O₂) d = D at ul st
  have dl : D ≤ HomologyTrivialStabilizer p κ.range U := hD ▸ (Subgroup.map_subtype_le _).trans n₂
  obtain ⟨r, r0, r1⟩ := k₂ D dl
  have ek := fun k => extendByZero_comp_aut h o (r1 k).2.1 ((r1 k).2.2 ψ cψ)
  obtain ⟨ν, c, cm, li, sp⟩ := exists_lift_basis_of_map (M ψ) (kaE h)
  have ho := fun i => hom_extendByZero_of_mem_cocycles h o oo (mz (cm i))
  obtain ⟨F, t, ρ, cF, kO, hρ, tu⟩ := hasNoCommonFactor_of_automorphism_closure κ h6 (dl.trans inf_le_left) oo li (fun i => (ho i).1) fun k m => ⟨fun y => ((ek ⟨k, m⟩).1 y).2, fun i => sp ▸ ⟨_, st _ (r0 ▸ ⟨⟨k, m⟩, rfl⟩) _ (cm i), (ek ⟨k, m⟩).2 _⟩⟩
  have : CompactSpace F := isCompact_iff_compactSpace.1 cF.isCompact
  have h6' : Continuous fun z : F × Q => κ.comp F.subtype z.1 z.2 := h6.comp (continuous_subtype_val.prodMap continuous_id)
  obtain ⟨m, hm⟩ := pu ψ.ker (lc {1}) inferInstance
  obtain ⟨σ, cσ, -, -, hσ⟩ := FreeQuotientUniqueCurveFinGen.a1_gal m nd
  have sa : ∀ y, (ψ ^ α) y = σ (ψ y) := fun y => (hσ _ (by rw [pow_succ, pow_mul, ← hm, ← map_pow, show ψ _ = 1 from ψ.ker.pow_index_mem y, one_pow])).symm
  have o' : ∀ y : U, y.1 ∈ O ↔ (ψ ^ α) y = 1 := fun y => by rw [o, sa, map_eq_one_iff _ σ.injective]
  have mz' : ∀ i, σ ∘ c i ∈ ContinuousTwistedCocycles (ψ ^ α) := fun i => mem_continuousTwistedCocycles_iff₂.2 ⟨cσ.comp (mem_continuousTwistedCocycles_iff₂.1 (mz (cm i))).1, fun u v => by rw [sa]; simp [(mem_continuousTwistedCocycles_iff₂.1 (mz (cm i))).2]⟩
  have es : ∀ i q, kaE h (σ ∘ c i) q = σ (kaE h (c i) q) := fun i q => (em (q ∈ O)).elim (fun m => by simp [extendByZero_of_mem₃ h _ m]) fun m => by simp [extendByZero_of_notMem₂ h _ m]
  have li' : LinearIndependent ℂ_[p] fun i => kaE h (σ ∘ c i) := Fintype.linearIndependent_iff.2 fun w z i =>
    (map_eq_zero σ.symm).1 (Fintype.linearIndependent_iff.1 li (σ.symm ∘ w) (funext fun q => σ.injective (by simpa [es] using congrFun z q)) i)
  let ρ' := σ.toRingHom.mapMatrix.toMonoidHom.comp ρ
  have hρ' : ∀ k i, kaE h (σ ∘ c i) ∘ k.1 = ∑ j, ρ' k i j • kaE h (σ ∘ c j) := fun k i => funext fun q => by simpa [es, ρ'] using congrArg σ (congrFun (hρ k i) q)
  obtain ⟨u1, u2⟩ := extendByZero_basis_sub_mem_bc h o (c := fun i => ⟨_, mz (cm i)⟩) li
  obtain ⟨v1, v2⟩ := extendByZero_basis_sub_mem_bc h o' (c := fun i => ⟨_, mz' i⟩) li'
  replace ul := tu _ ρ' (ul D (fun k => r k) _ _ _ _ _ _ r0.symm u1 v1 (fun k i => u2 _ _ _ _ (r1 k).1 (r1 k).2.1 ((r1 k).2.2 ψ cψ) (hρ ⟨k, t k.2⟩ i))
    fun k i => v2 _ _ _ _ (r1 k).1 (r1 k).2.1 ((r1 k).2.2 _ (cψ.pow α)) (hρ' ⟨k, t k.2⟩ i))
  obtain ⟨f, f1, f2⟩ := exists_mem_span_with_common_zeros (M ψ) (fun c m => (mem_continuousTwistedCocycles_iff₂.1 (mz m)).1) c cm Finset.univ
  have f0 : f ∈ M ψ := span_le.2 (Set.range_subset_iff.2 cm) f1
  have fz : f ∘ Subgroup.inclusion h ∈ ContinuousTwistedCocycles (1 : Pt p O) := mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 (mz f0)).1.comp (continuous_inclusion h), fun u v => by
    simp [(mem_continuousTwistedCocycles_iff₂.1 (mz f0)).2, (o (Subgroup.inclusion h u)).1 u.2]⟩
  have fb : ∀ y : O, (f ∘ Subgroup.inclusion h) y = 0 ↔ ∀ i, kaE h (c i) y = 0 := fun y => by
    simp only [extendByZero_of_mem₃ h _ y.2]
    exact ⟨fun z i => f2 _ z i (Finset.mem_univ _), fun z => (span_le (p := LinearMap.ker (LinearMap.proj (Subgroup.inclusion h y)))).2 (Set.range_subset_iff.2 z) f1⟩
  have gl : (κ.comp F.subtype).range ≤ κ.range := by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩
  have nl : HomologyTrivialStabilizer p (κ.comp F.subtype).range O₃ ≤ HomologyTrivialStabilizer p κ.range O₃ ⊓ HomologyTrivialStabilizer p κ.range O := (inf_le_inf_right _ gl).trans (le_inf le_rfl ((ke O (h.trans le) oo).2 O₃ l₃ c₃).1)
  have un := tr p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O (h.trans le) oo _ O₃ (isCutOutByPadicHoms_zeros_of_cocycle (fv O oo) fz) c₃.1 l₃ (by
    obtain ⟨O₄, d', c₄, ev⟩ := hy O h ok f f0
    obtain ⟨O₅, l₅, c₅⟩ := cr (O₄ ⊓ O) (c₄.1.inter oo)
    refine ⟨O₅, d', c₅, fun O' l' j s c' χ m z k y => ?_⟩
    obtain ⟨n₂, -, k₂⟩ := (ke O (h.trans le) oo).2 O' (l'.trans (l₅.trans inf_le_right)) c'
    obtain ⟨r, r0, r1⟩ := k₂ (dr _ j) ((Subgroup.map_subtype_le _).trans n₂)
    have := (fv O oo).1
    obtain ⟨k, rfl⟩ := r0.le y
    exact unipotent_of_tracesInvariantUnderHull (fv O oo) (r1 k).1 (r1 k).2.2 (fun i => r0.ge ⟨k ^ i, congrArg _ (map_pow ..)⟩) fz (ev O' (l'.trans (l₅.trans inf_le_left)) j s c') (IsLocallyConstant.continuous m) z)
  obtain ⟨K, s1, s2, s3, s4⟩ := a0 p Q g a b G₀ h1 h2 h3 h4 h5 F _ h6' (fun k => h7 k) O O₃ _ _ _ ρ ρ' _ _ oo c₃ l₃ kO (fun χ m z k y => un χ m z k (Subgroup.commutator_mono nl nl y))
    (fun i => ⟨ho i, fun y m => (fb y).1 m i, (hρ · i)⟩) (fun i => ⟨hom_extendByZero_of_mem_cocycles h o' oo (mz' i), (hρ' · i)⟩) li li' (fun y => (fb y).trans (by simp [es])) ul
  have j1 : finrank ℂ_[p] ((M ψ).map (kaE h)) ≤ finrank (Br p U) W := (finrank_map_le _ _).trans rk.le
  have j2 : ∀ φ ∈ (M ψ).map (kaE h), IsPolynomialAlongLayer φ ∧ ∀ k ∈ (κ.comp F.subtype).range, φ ∘ k ∈ (M ψ).map (kaE h) := fun φ m => by
    refine ⟨m.elim fun c u => u.2 ▸ pq_of_ho₂ c₃ l₃ (hom_extendByZero_of_mem_cocycles h o oo (mz u.1)), fun k y => (span_le (p := ((M ψ).map (kaE h)).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] k))).2 (Set.range_subset_iff.2 fun i => ?_) (sp.ge m)⟩
    show kaE h (c i) ∘ k ∈ (M ψ).map (kaE h)
    rw [hρ ⟨k, y⟩ i]
    exact sum_mem fun j _ => smul_mem _ _ (mem_map_of_mem (cm j))
  have j3 : IsVirtuallySolubleOn (κ.comp F.subtype).range ((M ψ).map (kaE h) : Set (Q → ℂ_[p])) := ⟨K, s1, s2, s3, fun k y φ m => by
    have := (span_le (p := LinearMap.eqLocus (LinearMap.funLeft ℂ_[p] ℂ_[p] k) LinearMap.id)).2 (fun l u => s4 k y l u) (sp.ge m)
    exact this⟩
  replace jz := jz p Q g a b G₀ h1 h2 h3 h4 h5 F _ h6' (fun k => h7 k) _ inferInstance j1 j2 j3
  refine tm.ge.trans (sup_le le_rfl (span_le.2 ?_))
  rintro _ ⟨k', ⟨k, y, w⟩, c, m, rfl⟩
  have y' : k ∈ D := Subgroup.map_subtype_le _ (dr_add_le hD.le e y)
  obtain rfl : k' = r ⟨k, y'⟩ := funext fun q => Subtype.ext ((w q).trans ((r1 ⟨k, y'⟩).2.1 q).symm)
  exact mem_bc_of_extendByZero_eq_zero h o (sub_mem (comp_aut_mem_zc (r1 _).1 ((r1 _).2.2 ψ cψ) (mz m)) (mz m)) (by rw [map_sub, (ek _).2, jz k (dr_add_le (hD.le.trans t) e y) _ (mem_map_of_mem m), sub_self])
end ProPGrothendieck.VirtuallySolubleAction
