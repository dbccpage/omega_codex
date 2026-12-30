import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.SolubleDerivedLength
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.SplittingSwapLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical commutatorElement
variable {p : ℕ} [Fact p.Prime]
def h3i {V M : Type} [Group V] [CommMonoid M] (ψ : V →* M) : V →* M := ⟨⟨fun y => ψ y⁻¹, by simp⟩, fun a b => by simp [mul_comm]⟩
theorem h3_i {V M : Type} [Group V] [CommMonoid M] (ψ : V →* M) : h3i ψ * ψ = 1 := MonoidHom.ext fun y => (map_mul ψ _ _).symm.trans (by simp)
section
variable {U V : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V] {M M' : Fa p V}
theorem comp_mem_cocycles_comp₂ {ψ : Pt p V} {c} (m : c ∈ ContinuousTwistedCocycles ψ) {j : U →* V} (h : Continuous j) : c ∘ j ∈ ContinuousTwistedCocycles (ψ.comp j) := mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp h, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2]⟩
theorem h3_sz {ψ : Pt p V} (c : Continuous ψ) : sat M ψ ≤ ContinuousTwistedCocycles ψ := sup_le (span_le.2 (by rintro _ rfl; exact mem_Zc_iff_continuous_cocycle.2 ⟨c.sub continuous_const, fun a b => by simp; ring⟩)) (span_le.2 (by rintro _ ⟨s, -, b, -, rfl⟩; exact b ψ c))
theorem sat_mono_of_holdsOffThinSet_le [IsDomain (Br p V)] (h : HoldsOffThinSet fun ψ => M ψ ≤ M' ψ) : sat M ≤ sat M' := fun _ => sup_le_sup_left (span_mono (by rintro _ ⟨s, a, b, c, e⟩; exact ⟨s, a, b, holdsOffThinSubset_mono (Th_and_of_isDomain c h) fun _ _ _ o => o.2 o.1, e⟩)) _
theorem h3_le {W : Submodule (Br p V) (V → Br p V)} (l : W ≤ CocycleSectionsAlongFamily (uc p V)) (h : ∀ Ψ : ContinuousCharacterPoint p V, vs (vl Ψ) W ≤ M Ψ.1) (Ψ : ContinuousCharacterPoint p V) : vs (vl Ψ) W ≤ sat M Ψ.1 := by
  refine span_le.2 ?_
  rintro _ ⟨s, m, rfl⟩
  choose φ a b using fun y => exists_boundedFunction_eq_value (s y)
  have e : ∀ Φ : ContinuousCharacterPoint p V, (fun y => φ y Φ.1) = vl Φ ∘ s := fun Φ => funext fun y => b y Φ
  refine mem_sup_right (subset_span ⟨fun χ y => φ y χ, a, fun χ c => ?_, Th_of_forall_continuous fun χ c => ?_, (e Ψ).symm⟩)
  · have := vl_comp_mem_cocycles ⟨χ, c⟩ (l m)
    rwa [← e, show (vl ⟨χ, c⟩).toMonoidHom.comp (uc p V) = χ from MonoidHom.ext fun _ => rfl] at this
  · have := h ⟨χ, c⟩ (comp_mem_valueSpan _ m)
    rwa [← e] at this
variable [IsTopologicalGroup V] (fv : HasFreeFiniteRankHomology p V)
include fv
theorem h3_dom : IsDomain (Br p V) := (boundedRingNoetherianFactorial_holds p V fv).2.1.1
theorem exists_general_point_univ : ∃ ψ : Pt p V, IsGenericPointOf Set.univ ψ := by
  have := h3_dom fv
  exact ((boundedRingNoetherianFactorial_holds p V fv).2.2.1 ⊥ inferInstance).elim fun Ψ k => ⟨_, Gp_univ_iff_value_injective.2 ((RingHom.injective_iff_ker_eq_bot _).2 k)⟩
theorem h3_fd : ∃ n, ∀ ψ : Pt p V, FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) ∧ finrank ℂ_[p] (ContinuousTwistedCocycles ψ) ≤ n := by
  obtain ⟨-, -, -, n, x, -, -, -, d⟩ := fv
  refine ⟨n, fun ψ => ⟨i1_fd x d ψ, (LinearMap.finrank_le_finrank_of_injective (f := LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles ψ).subtype) ((injective_iff_map_eq_zero _).2 fun ⟨c, m⟩ o => Subtype.ext ?_)).trans_eq (by simp)⟩⟩
  obtain ⟨k, h⟩ := mem_Zc_iff_continuous_cocycle.1 m
  refine k.ext_on d continuous_const fun y n => ?_
  induction n using Subgroup.closure_induction with
  | mem _ a => exact a.elim fun i e => e ▸ congrFun o i
  | one => exact twistedCocycle_one h
  | mul u v _ _ a b => simp [h, a, b]
  | inv u _ a => simp [twistedCocycle_inv h, a]
theorem holdsOffThinSet_pullback_of_surjective [CompactSpace U] {j : U → V} {ω : Pt p V → Pt p U} {ζ} (z : ζ ∈ FiniteOrderCharacters₂ p U) (c : Continuous j) (e : ∀ Ψ y, ω Ψ y = Ψ (j y) * ζ y) (s : ∀ ψ : Pt p U, Continuous ψ → ∃ Ψ : Pt p V, Continuous Ψ ∧ ω Ψ = ψ)
    {R : Pt p U → Prop} (h : HoldsOffThinSet R) : HoldsOffThinSet fun Ψ => R (ω Ψ) := by
  obtain ⟨φ, m, ⟨ψ, -, d, n⟩, h⟩ := h
  obtain ⟨Ψ, d', rfl⟩ := s ψ d
  exact ⟨_, (boundedRingNoetherianFactorial_holds p V fv).2.2.2.2.2 U j ω ζ z c e φ m, ⟨Ψ, trivial, d', n⟩, fun Φ _ a b => h _ trivial (((a.comp c).mul z.continuous).congr fun y => (e Φ y).symm) b⟩
theorem h3_inv {R : Pt p V → Prop} (h : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => R (h3i ψ) :=
  have := fv.1
  holdsOffThinSet_pullback_of_surjective fv (ζ := 1) (IsLocallyConstant.const 1) continuous_inv (fun _ _ => (mul_one _).symm) (fun ψ c => ⟨h3i ψ, c.comp continuous_inv, MonoidHom.ext fun y => congrArg ψ (inv_inv y)⟩) h
theorem h3_tr {O : Subgroup V} (o : IsOpen (O : Set V)) {R : Pt p V → Prop} (h : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => ∀ ζ : Pt p V, O ≤ ζ.ker → R (ψ * ζ) := by
  have := fv.1
  have := h3_dom fv
  have := O.quotient_finite_of_isOpen o
  have := O.finiteIndex_of_finite_quotient
  have k : ∀ ζ : Pt p V, O ≤ ζ.ker → ∀ y : V, ζ (y : V ⧸ O).out = ζ y := fun ζ l y => by obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul O y; rw [e, map_mul, l u.2, mul_one]
  refine holdsOffThinSet_forall_finite (T := {ζ : Pt p V | O ≤ ζ.ker}) (.of_finite_image (f := fun ζ (q : V ⧸ O) => ζ q.out) ((Set.Finite.pi' fun _ => (Polynomial.nthRootsFinset O.normalCore.index (1 : ℂ_[p])).finite_toSet).subset ?_)
    fun a s b t e => MonoidHom.ext fun y => by rw [← k a s, ← k b t]; exact congrFun e _) fun ζ l => ?_
  · rintro _ ⟨ζ, l, rfl⟩ q
    exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) _).2 ((map_pow ζ _ _).symm.trans (l (O.normalCore_le (O.normalCore.pow_index_mem _))))
  · have := QuotientGroup.discreteTopology o
    have z : IsLocallyConstant ζ := funext (k ζ l) ▸ ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk).comp fun q : V ⧸ O => ζ q.out
    exact holdsOffThinSet_pullback_of_surjective fv (ω := (· * ζ)) z continuous_id (fun _ _ => rfl) (fun ψ c => ⟨ψ * h3i ζ, c.mul (z.continuous.comp continuous_inv), by rw [mul_assoc, h3_i, mul_one]⟩) h
theorem h3_sat (k : V ≃* V) (c : Continuous k) (c' : Continuous k.symm) (h : HoldsOffThinSet fun ψ => ∀ c ∈ M ψ, c ∘ k ∈ M' (ψ.comp k)) (ψ : Pt p V) : ∀ c ∈ sat M ψ, c ∘ k ∈ sat M' (ψ.comp k) := by
  have := fv.1
  have := h3_dom fv
  have e : ∀ χ : Pt p V, (χ.comp (k.symm : V →* V)).comp (k : V →* V) = χ ∧ (χ.comp (k : V →* V)).comp (k.symm : V →* V) = χ := fun χ => ⟨by ext; simp, by ext; simp⟩
  refine (sup_le (span_le.2 ?_) (span_le.2 ?_) : _ ≤ (sat M' (ψ.comp k)).comap (LinearMap.funLeft _ _ k))
  · rintro _ rfl
    exact mem_sup_left (sub_one_mem_coboundaries₂ _)
  · rintro _ ⟨s, a, b, d, rfl⟩
    refine mem_sup_right (subset_span ⟨fun χ => s (χ.comp k.symm) ∘ k, fun y => (boundedRingNoetherianFactorial_holds p V fv).2.2.2.2.2 V k.symm (·.comp k.symm) 1 (IsLocallyConstant.const 1) c' (fun _ _ => (mul_one _).symm) _ (a (k y)),
      fun χ o => ?_, holdsOffThinSubset_mono (holdsOffThinSet_pullback_of_surjective fv (ω := (·.comp k.symm)) (ζ := 1) (IsLocallyConstant.const 1) c' (fun _ _ => (mul_one _).symm) (fun χ o => ⟨χ.comp (k : V →* V), o.comp c, (e χ).2⟩) (Th_and_of_isDomain d h)) fun χ _ _ o => ?_, by beta_reduce; rw [(e ψ).2]; rfl⟩)
    · have := comp_mem_cocycles_comp₂ (b (χ.comp (k.symm : V →* V)) (o.comp c')) (j := (k : V →* V)) c
      rwa [(e χ).1] at this
    · have := o.2 _ o.1
      rwa [(e χ).1] at this
end
variable {Q : Type} [Group Q] [TopologicalSpace Q] {G K : Subgroup (MulAut Q)} {U O : Subgroup Q} {R R' : Subgroup (MulAut Q) → Prop}
variable (p G R) in
def HoldsForDeepAutomorphismGroups : Prop := ∃ O d, IsOpenCharacteristicSubgroup O ∧ ∀ O' ≤ O, ∀ d' ≥ d, IsOpenCharacteristicSubgroup O' → R (dr (HomologyTrivialStabilizer p G O') d')
variable (p K U) in
def h3A : Prop := ∃ r : K →* MulAut U, rs K U = Set.range (fun k => ⇑(r k)) ∧ ∀ k, Continuous (r k) ∧ (∀ y, (r k y).1 = k.1 y) ∧ ∀ ψ : Pt p U, Continuous ψ → ∀ y, ψ (r k y) = ψ y
theorem HoldsForDeepAutomorphismGroups.and (h : HoldsForDeepAutomorphismGroups p G R) (h' : HoldsForDeepAutomorphismGroups p G R') : HoldsForDeepAutomorphismGroups p G fun N => R N ∧ R' N :=
  let ⟨O, d, a, b⟩ := h
  let ⟨O', d', a', b'⟩ := h'
  ⟨O ⊓ O', max d d', cr_inf₂ a a', fun W l e m c => ⟨b W (l.trans inf_le_left) e (le_of_max_le_left m) c, b' W (l.trans inf_le_right) e (le_of_max_le_right m) c⟩⟩
theorem HoldsForDeepAutomorphismGroups.mono (h : HoldsForDeepAutomorphismGroups p G R) (k : ∀ N, R N → R' N) : HoldsForDeepAutomorphismGroups p G R' := h.imp fun _ a => a.imp fun _ b => ⟨b.1, fun W l e m c => k _ (b.2 W l e m c)⟩
theorem HoldsForDeepAutomorphismGroups.ex (h : HoldsForDeepAutomorphismGroups p G R) : ∃ K, R K := let ⟨O, d, a, b⟩ := h; ⟨_, b O le_rfl d le_rfl a⟩
theorem HoldsForDeepAutomorphismGroups.sh (h : HoldsForDeepAutomorphismGroups p G R) (n : ℕ) : HoldsForDeepAutomorphismGroups p G fun K => R (dr K n) := h.imp fun _ a => a.imp fun _ b => ⟨b.1, fun W l e m c => by
  have : dr (dr (HomologyTrivialStabilizer p G W) e) n = dr (HomologyTrivialStabilizer p G W) (e + n) := by
    induction n with
    | zero => exact dr_zero
    | succ n i => rw [dr_succ, i, ← add_assoc, dr_succ]
  beta_reduce
  rw [this]
  exact b.2 W l _ (le_add_right m) c⟩
theorem HoldsForDeepAutomorphismGroups.cm (h : HoldsForDeepAutomorphismGroups p G fun K => R ⁅K, K⁆) : HoldsForDeepAutomorphismGroups p G R := let ⟨O, d, a, b⟩ := h; ⟨O, d + 1, a, fun W l e m c => by
  obtain ⟨e, rfl⟩ : ∃ i, e = i + 1 := ⟨e - 1, by omega⟩
  rw [dr_succ]
  exact b W l e (by omega) c⟩
theorem HoldsForDeepAutomorphismGroups.min (hm : ∀ O O', O' ≤ O → IsOpenCharacteristicSubgroup O → IsOpenCharacteristicSubgroup O' → HomologyTrivialStabilizer p G O' ≤ HomologyTrivialStabilizer p G O) (h : HoldsForDeepAutomorphismGroups p G R) (f : Subgroup (MulAut Q) → ℕ) : ∃ K, R K ∧ HoldsForDeepAutomorphismGroups p G fun K' => K' ≤ K ∧ f K ≤ f K' := by
  obtain ⟨O, d, a, b⟩ := h
  obtain ⟨_, ⟨W, l, e, m, c, rfl⟩, o⟩ := (measure f).wf.has_min {K | ∃ W ≤ O, ∃ e ≥ d, IsOpenCharacteristicSubgroup W ∧ K = dr (HomologyTrivialStabilizer p G W) e} ⟨_, O, le_rfl, d, le_rfl, a, rfl⟩
  refine ⟨_, b W l e m c, W, e, c, fun W' l' e' m' c' => ⟨?_, not_lt.1 (o _ ⟨W', l'.trans l, e', le_trans m m', c', rfl⟩)⟩⟩
  refine (Subgroup.map_mono (derivedSeries_antitone _ m')).trans (?_ : dr _ e ≤ _)
  clear m m' o
  induction e with
  | zero => rw [dr_zero, dr_zero]; exact hm _ _ l' c c'
  | succ e i => rw [dr_succ, dr_succ]; exact Subgroup.commutator_mono i i
omit [TopologicalSpace Q] in
theorem restrictedMaps_mono {K' : Subgroup (MulAut Q)} (h : K ≤ K') : rs K U ⊆ rs K' U := fun _ ⟨k, m, e⟩ => ⟨k, h m, e⟩
theorem commutator_acts_trivially_mod (a : h3A p K U) {X Z : Submodule ℂ_[p] (U → ℂ_[p])} (x : ∀ k ∈ rs K U, ∀ c ∈ X, c ∘ k ∈ X) (h : ∀ k ∈ rs K U, ∀ k' ∈ rs K U, ∀ c ∈ X, c ∘ k ∘ k' - c ∘ k' ∘ k ∈ Z) :
    ∀ k ∈ rs ⁅K, K⁆ U, ∀ c ∈ X, c ∘ k - c ∈ Z := by
  obtain ⟨r, e, a⟩ := a
  simp only [e, Set.forall_mem_range] at x h
  let D : Subgroup K := ⟨⟨⟨{k | ∀ c ∈ X, c ∘ r k - c ∈ Z}, fun {s t} u v c m => by simpa [Function.comp_assoc] using add_mem (v _ (x s c m)) (u c m)⟩, by simp⟩,
    fun {s} u c m => by simpa [Function.comp_assoc] using neg_mem (u _ (x s⁻¹ c m))⟩
  rintro f ⟨k, m, o⟩
  obtain ⟨k, n, rfl⟩ := (Subgroup.commutator_le (H₃ := D.map K.subtype)).2 (fun s u t v => ⟨⁅(⟨s, u⟩ : K), (⟨t, v⟩ : K)⁆, fun c m => by
    simpa only [Function.comp_assoc, ← MulAut.coe_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_right, mul_inv_cancel, map_one, MulAut.coe_one, Function.comp_id, commutatorElement_def] using
      h ⟨s, u⟩⁻¹ ⟨t, v⟩⁻¹ _ (x (⟨s, u⟩ * ⟨t, v⟩) c m), rfl⟩) m
  rwa [show f = r k from funext fun y => Subtype.ext ((o y).trans ((a k).2.1 y).symm)]
theorem isRisingFamily_of_le {M : ∀ U : Subgroup Q, Fa p U} (l : O ≤ U) (h : IsRisingFamily G U M) : IsRisingFamily G O M := ⟨fun W a b k m => h.1 W (a.trans l) b k (restrictedMaps_mono (Subgroup.map_mono l) m), fun W a => h.2 W (a.trans l)⟩
theorem isPersistentOfRank_of_le {M : ∀ U : Subgroup Q, Fa p U} {m} (l : O ≤ U) (h : IsPersistentOfRank G U M m) : IsPersistentOfRank G O M (m * O.relIndex U) :=
  ⟨isRisingFamily_of_le l h.1, fun W a b => by rw [mul_assoc, mul_comm (O.relIndex U), Subgroup.relIndex_mul_relIndex _ _ _ a l]; exact h.2 W (a.trans l) b⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
omit [CompactSpace Q] [T2Space Q] in
theorem h3_r2 {W : Subgroup Q} (a : W ≤ O) (l : O ≤ U) (o : IsOpen (O : Set Q)) {N} {ψ : Pt p W} {S' S} (h : R2' U N ψ S' S) : R2' O N ψ S' S := by
  obtain ⟨f, g, u, v, h⟩ := h
  obtain ⟨f', u', e⟩ := exists_extension_of_additive_on_open o (fun y : O => f y) (u.1.comp continuous_subtype_val) fun s t => u.2.2 _ (l s.2) _ (l t.2)
  obtain ⟨g', v', e'⟩ := exists_extension_of_additive_on_open o (fun y : O => g y) (v.1.comp continuous_subtype_val) fun s t => v.2.2 _ (l s.2) _ (l t.2)
  refine ⟨f', g', u', v', fun s t k => h s t ?_⟩
  convert k using 1
  exact funext fun y => congrArg₂ (s • · + t • ·) (e ⟨y, a y.2⟩).symm (e' ⟨y, a y.2⟩).symm
omit [CompactSpace Q] [T2Space Q] in
theorem h3_tt {W : Subgroup Q} (a : W ≤ O) (l : O ≤ U) (o : IsOpen (O : Set Q)) {M : Fa p W} (h : HoldsForSimpleQuotients G U M) : HoldsForSimpleQuotients G O M := ev_mono₃ h fun _ b => holdsOffThinSubset_mono b fun _ _ _ c S d => h3_r2 a l o (c S d)
omit [T2Space Q] in
theorem exists_characteristic_le_of_isOpen {I : Type} [Finite I] {z : I → Q} (dn : ∀ D : Subgroup Q, IsClosed (D : Set Q) → (∀ i, z i ∈ D) → ∀ y, y ∈ D) (u : IsOpen (U : Set Q)) : ∃ N ≤ U, IsOpenCharacteristicSubgroup N := by
  have := U.quotient_finite_of_isOpen u
  have := U.finiteIndex_of_finite_quotient
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (U.isClosed_of_isOpen u))
  have := QuotientGroup.discreteTopology o
  let H := {t : Q →* Q ⧸ U.normalCore // Continuous t}
  have : Finite H := Finite.of_injective (fun t : H => t.1 ∘ z) fun t t' e => Subtype.ext (MonoidHom.ext (dn (t.1.eqLocus t'.1) (isClosed_eq t.2 t'.2) (congrFun e)))
  exact ⟨⨅ t : H, t.1.ker, fun u m => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff u).1 (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩)),
    by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => (isOpen_discrete {1}).preimage q.2, fun κ c u m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp κ.toMonoidHom, t.2.comp c⟩⟩
theorem h3_eq (u : IsOpen (U : Set Q)) {k : U →* U} (m : ⇑k ∈ rs (O.map MulAut.conj) U) : ∃ e : U ≃* U, e = k ∧ Continuous e ∧ Continuous e.symm ∧
    ∀ K : Subgroup (MulAut Q), MulAut.conj.range ≤ Subgroup.normalizer (K : Set (MulAut Q)) → ∀ n ∈ rs K U, e.symm ∘ n ∘ e ∈ rs K U := by
  obtain ⟨_, ⟨q, -, rfl⟩, h⟩ := m
  have := U.quotient_finite_of_isOpen u
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen u).isCompact
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero U.index_ne_zero_of_finite q
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
  have w : ∀ i y, (k^[i] y : Q) = q ^ i * y * (q ^ i)⁻¹ := fun i y => by
    induction i with
    | zero => simp
    | succ i s => rw [Function.iterate_succ_apply', h, s, pow_succ']; simp [mul_assoc]
  let e := MulEquiv.ofBijective k ⟨fun a b o => Subtype.ext ((MulAut.conj q).injective (by rw [← h, ← h, o])), fun y => ⟨k^[n] (⟨_, hn⟩⁻¹ * y * ⟨_, hn⟩), Subtype.ext (by
    rw [← Function.iterate_succ_apply' k, w]; simp [mul_assoc])⟩⟩
  have c : Continuous e := continuous_induced_rng.2 ((show Continuous fun y : U => q * y * q⁻¹ by fun_prop).congr fun y => (h y).symm)
  refine ⟨e, rfl, c, c.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv), fun K l f ⟨g, a, b⟩ => ⟨_, (Subgroup.mem_set_normalizer_iff.1 (inv_mem (l ⟨q, rfl⟩)) g).1 a, fun y => (MulAut.conj q).injective ?_⟩⟩
  rw [← h, inv_inv, MulAut.mul_apply, MulAut.mul_apply, MulAut.apply_inv_self, ← h, ← b]
  exact congrArg Subtype.val (e.apply_symm_apply _)
end ProPGrothendieck.VirtuallySolubleAction
