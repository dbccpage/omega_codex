import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.Brackets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.DeepGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.TrivialStepCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Restriction.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical commutatorElement
theorem h3_ex {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G K K' : Subgroup (MulAut Q)} {U O : Subgroup Q} (h : O ≤ U) (o : IsOpen (O : Set Q)) {ψ : Pt p U} (c : Continuous ψ)
    (e : ∀ y : U, y.1 ∈ O ↔ ψ y = 1) (a : h3A p K U) (n : K ≤ HomologyTrivialStabilizer p G U) (l : K' ≤ K) {W} (s : IsStableCocycleSubmodule (rs K U) ψ W) (y : yk (rs K' U) ψ W = W) {T : Submodule ℂ_[p] (Q → ℂ_[p])}
    (b : ∀ ε : (U → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p], (∀ l ∈ W.map ε, IsZeroExtendedHom O l ∧ ∀ k ∈ K, l ∘ k ∈ W.map ε) → ∀ k ∈ K', ∀ l ∈ W.map ε, l ∘ k - l ∈ T) : ∀ c ∈ W, ∃ l ∈ T, IsZeroExtendedHom O l ∧ l ∘ (↑) = c ∘ Subgroup.inclusion h := by
  obtain ⟨ε, e1, e2⟩ : ∃ ε : (U → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p], (∀ c (y : U), y.1 ∈ O → ε c y = c y) ∧ ∀ c, ∀ y ∉ O, ε c y = 0 :=
    ⟨.pi fun y => if m : y ∈ O then .proj ⟨y, h m⟩ else 0, fun c y m => by simp [m], fun c y m => by simp [m]⟩
  obtain ⟨r, r1, r2⟩ := a
  have ho : ∀ c ∈ W, IsZeroExtendedHom O (ε c) := fun c m => by
    obtain ⟨u, v⟩ := mem_Zc_iff_continuous_cocycle.1 (s.2.1 m)
    obtain ⟨f, i, j⟩ := exists_extension_of_additive_on_open o (fun y : O => c ⟨y, h y.2⟩) (u.comp (continuous_subtype_val.subtype_mk _)) fun s t => (v ⟨s, h s.2⟩ ⟨t, h t.2⟩).trans (by rw [(e _).1 s.2, one_mul])
    rwa [show ε c = f from funext fun y => (em (y ∈ O)).elim (fun m => (e1 c ⟨y, h m⟩ m).trans (j ⟨y, m⟩).symm) fun m => (e2 c y m).trans (i.2.1 y m).symm]
  have w : ∀ (k : K) (y : U), k.1 y ∈ O ↔ y.1 ∈ O := fun k y => by rw [← (r2 k).2.1, e, e, (r2 k).2.2 ψ c]
  have q : ∀ (k : K) c, ε c ∘ k.1 = ε (c ∘ r k) := fun k c => funext fun y => (em (y ∈ O)).elim
    (fun m => ((congrArg (ε c) ((r2 k).2.1 ⟨y, h m⟩).symm).trans (e1 c (r k ⟨y, h m⟩) (by rw [(r2 k).2.1]; exact (w k ⟨y, h m⟩).2 m))).trans (e1 (c ∘ r k) ⟨y, h m⟩ m).symm)
    fun m => (e2 c (k.1 y) fun u => m ((w k ⟨y, ((mem_nn_iff.1 (n k.2)).2.1 y).1 (h u)⟩).1 u)).trans (e2 _ y m).symm
  replace b := b ε (by rintro _ ⟨c, m, rfl⟩; exact ⟨ho c m, fun k u => ⟨_, s.2.2 _ (r1.ge ⟨⟨k, u⟩, rfl⟩) c m, (q ⟨k, u⟩ c).symm⟩⟩)
  refine fun c m => ⟨ε c, (y.ge.trans (sup_le (span_le.2 ?_) (span_le.2 ?_)) : W ≤ T.comap ε) m, ho c m, funext fun y => e1 c ⟨y, h y.2⟩ y.2⟩
  · rintro _ rfl
    rw [SetLike.mem_coe, mem_comap, show ε _ = 0 from funext fun y => (em (y ∈ O)).elim (fun m => (e1 _ ⟨y, h m⟩ m).trans (sub_eq_zero.2 ((e _).1 m))) (e2 _ y)]
    exact T.zero_mem
  · rintro _ ⟨f, ⟨k, u, v⟩, c, m, rfl⟩
    rw [show f = r ⟨k, l u⟩ from funext fun y => Subtype.ext ((v y).trans ((r2 ⟨k, l u⟩).2.1 y).symm), SetLike.mem_coe, mem_comap, map_sub, ← q]
    exact b k u _ ⟨c, m, rfl⟩
theorem h3_of' (tv : TrivialStepCharacterConstant) (kc : ConstituentPartsRise) (bf : BoundedFunctionRingProperties) (pe : RisingFamiliesPersist) (sw : SplittingSymmetries) (p1 : P1) (p2 : P2) (kt : TracesOfConstantDeformations) (ka : MovingPartHasNonzeroTrace) (lg' : LogarithmsOnPolynomialFunctions) (c0 : C0) (t0 : T0) : H3 := by
  intro p hp Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9
  have X : ∀ {T}, ForAllGroupsAndCharacteristicLayers T → ∀ U, IsOpenCharacteristicSubgroup U → T p Q κ.range U := fun h U => h p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8
  have XU : ∀ {T}, ForAllGroupsAndSublayers T → ∀ U₁, IsOpenCharacteristicSubgroup U₁ → ∀ U ≤ U₁, IsOpen (U : Set Q) → T p Q κ.range U₁ U := fun h U => h p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8
  have br := fun n => (deep_moves_hom_mem_span_brackets lg' n).imp fun D h => h p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7
  have c : h3C p κ.range := X (h3_c primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds)) U₀ h9
  generalize κ.range = G at *
  obtain ⟨U₁, l1, c1, t0⟩ := X t0 U₀ h9
  have rz := isRisingFamily_sat_cocycles (U₀ := U₁) c
  choose! P hP using fun U l o => (XU c0 U₁ c1 U l o _ True (rz.2 U l o).1).2
  obtain ⟨U₂, l2, c2, m, pP⟩ := (X pe U₁ c1 P).1 (X kc U₁ c1 (fun U l o => (t0 U l o).2) _ P True rz hP)
  obtain ⟨n, pX⟩ := ((X pe U₂ c2 P).2 m pP).1
  obtain ⟨M, rM, hM⟩ := exists_isRisingFamily_eq_movingPart c pX.1
  obtain ⟨U₃, l3, c3, m', pM⟩ := (X pe U₂ c2 M).1 rM
  have l4 := l3.trans l2
  have tt : ∀ U ≤ U₃, IsOpen (U : Set Q) → HoldsForSimpleQuotients G U₁ (P U) := fun U l o => ev_mono₃ (hP U (l.trans l4) o).2.2 fun _ h => holdsOffThinSubset_mono h fun _ _ _ q S' d => (q.1 S' d).2 trivial
  have key : ∀ U ≤ U₃, IsOpen (U : Set Q) → HoldsOffThinSet fun ψ => M U ψ = TwistedCoboundaries ψ := fun U l o => by
    obtain ⟨fv, -, -, -, -, -, A⟩ := c.2.2 U o
    obtain ⟨r, fd⟩ := h3_fd fv
    obtain ⟨D, br⟩ := br r
    have rm := (pM.1.2 U l o).1
    have tm := (hM U (l.trans l3) o).2.1
    obtain ⟨K, ⟨a1, a2, -⟩, s, t⟩ := (A.and (rm.2.ek.and (tm.ek.sh D))).ex
    obtain ⟨_, _, f3, _, x, χ, f4, f5, f6⟩ := fv
    refine XU ka U₃ c3 U l o _ rm tm (h3_gt (XU p2 U₃ c3 U l o M m' pM) ((bf p U _ x χ f3 f4 f5 f6).2.1 _ t) fun ψ u q y O h e z w => ?_)
    have e' : ∀ y : U, y.1 ∈ O ↔ ψ y = 1 := SetLike.ext_iff.1 e
    have o' : IsOpen (O : Set Q) := by rw [← Subgroup.map_subgroupOf_eq_of_le h, e]; exact o.isOpenMap_subtype_val _ (u {1})
    have ab : IsOpenAbelianQuotient O U := ⟨o', h, Subgroup.commutator_le.2 fun x i y j => (e' ⁅(⟨x, i⟩ : U), (⟨y, j⟩ : U)⁆).2 (by rw [commutatorElement_def, map_mul, map_mul, map_mul, mul_right_comm (ψ _), mul_assoc, ← map_mul, ← map_mul]; simp)⟩
    have := (fd ψ).1
    have sz := (s ψ u.continuous).2.1
    have := finiteDimensional_of_le sz
    obtain ⟨f, f1, f2, f3⟩ := h3_ex h o' u.continuous e' a1 a2 (dr_le_self D) (s ψ u.continuous) y (fun ε => br K (a2.trans inf_le_left) O _ o' inferInstance ((finrank_map_le _ _).trans ((finrank_mono sz).trans (fd ψ).2))) z w
    have lo := h.trans l
    obtain ⟨fo, -, S, -, n, sa, -⟩ := c.2.2 O o'
    have := h3_dom fo
    have rp := (hP O (lo.trans l4) o').1
    have tp := h3_tt lo l4 c3.1 (tt O lo o')
    rw [← f3]
    refine XU kt U₃ c3 O lo o' _ _ f rp rp le_rfl (h3_tt le_rfl lo o' tp) (ev_mono₃ (ev_and₂ (hP O (lo.trans l4) o').2.2 (t0 O (lo.trans l4) o').1) fun N i => holdsOffThinSubset_mono (Th_and_of_isDomain n (Th_and_of_isDomain i.1 i.2)) fun χ _ d j S' S k v u =>
      ((j.2.1.2 S' S (v.2.1.2.1.trans (sa χ d j.1)) k v).1 (j.2.2 S' S v u)) trivial) f2 (ev_mono₃ (q O ab _ _ _ (MonoidHom.ext fun y => (e' _).1 y.2) rp rp rp le_rfl tp tp
        (splitting_of_le_orthogonal c o' (XU sw U₃ c3 O lo o') (pM.1.2 O lo o').1 rp (((S _ rp.bl).2.2.2 rp.1).2.2.ge.trans (annihilatorFamily_anti (hM O (lo.trans l3) o').1)) (XU p1 U₃ c3 O lo o' M m' pM (hM O (lo.trans l3) o').2.1)))
      fun N i => holdsOffThinSubset_mono i fun χ _ _ j => j.imp fun B k v u => k v ((span_singleton_le_iff_mem _ _).2 (f3 ▸ mem_map_of_mem w) u)) (.inr f1)
  refine ⟨U₃, l4.trans l1, P, _, c3, isPersistentOfRank_of_le l3 pP, fun U l o => ?_, fun U l o => h3_tt l l4 c3.1 (tt U l o)⟩
  obtain ⟨fv, -, S, B, -, -, A⟩ := c.2.2 U o
  have := h3_dom fv
  obtain ⟨_, fd⟩ := h3_fd fv
  have rp := (hP U (l.trans l4) o).1
  have rx := (pX.1.2 U (l.trans l3) o).1
  have tm : Tm G (P U) := ev_mono₃ (ev_and₂ rp.2 (ev_and₂ (tt U l o) (XU tv U₃ c3 U l o))) fun N i => holdsOffThinSubset_mono (Th_and_of_isDomain i.2.1 i.2.2) fun ψ _ d j => (movingPart_le_self (i.1 ψ d)).eq_of_not_lt fun k => by
    have := (fd ψ).1
    have := finiteDimensional_of_le (i.1 ψ d).2.1
    obtain ⟨S', u, v⟩ := h3_top (stable_movingPart (i.1 ψ d)) (i.1 ψ d) k
    exact not_r2_of_kw U₁ (j.2 _ _ v u) (j.1 S' v)
  have dual : HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ => yk N ψ (ContinuousTwistedCocycles ψ) ≤ P U ψ := (HoldsForDeepAutomorphismGroups.cm ((A.and (hM U (l.trans l3) o).2.2.ek).mono fun K i => holdsOffThinSubset_mono (Th_and_of_isDomain (h3_inv fv (Th_and_of_isDomain i.2 (key U l o))) ((S _ rx.bl).2.2.2 rx.1).2.1) fun ψ _ d j => by
    have d' : Continuous (h3i ψ) := d.comp continuous_inv
    rw [← ((S _ rp.bl).2.2.2 rp.1).2.2, j.2 _ (h3_i ψ)]
    exact movingPart_commutator_le_orthogonal i.1.1 B d d' (h3_i ψ) (h3_sz d') (j.1.1.trans j.1.2).le)).ev
  exact ⟨tm, ev_mono₃ (ev_and₂ rp.2 (ev_and₂ tm dual)) fun N i => holdsOffThinSubset_mono (Th_and_of_isDomain i.2.1 i.2.2) fun ψ _ d j => j.2.antisymm (j.1.ge.trans (h3_yn le_rfl (i.1 ψ d).2.1))⟩
end ProPGrothendieck.VirtuallySolubleAction
