import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Characters
import Gln.AnabelianGeometry.CoveringTowers.Exact.Fixed.Preliminaries
import Gln.AnabelianGeometry.CoveringTowers.Surface.FixedVectors

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Fixed

open Characters Tower.Profinite

variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {U W : Subgroup E}

section Cocycles

variable {Δ : Type} [Group Δ] [TopologicalSpace Δ] (π : U →ₜ* Δ) (A : Submodule (ZMod p) (Δ → ZMod p))

def cocycles : Submodule (ZMod p) (U → Δ → ZMod p) where
  carrier := {z | Continuous z ∧ (∀ x, z x ∈ A) ∧ ∀ x y, z (x * y) = z x + regular (π x) (z y)}
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun x => A.add_mem (h.2.1 x) (h'.2.1 x), fun x y => by
    simp only [Pi.add_apply, h.2.2, h'.2.2, map_add]; abel⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun x => A.smul_mem c (h.2.1 x), by simp [h.2.2]⟩

variable {π A} {l : Module.Dual (ZMod p) (Δ → ZMod p)}

theorem mem_cocycles_inf_ker {z : U → Δ → ZMod p} :
    z ∈ cocycles π (A ⊓ LinearMap.ker l) ↔ z ∈ cocycles π A ∧ ∀ x, l (z x) = 0 :=
  ⟨fun h => ⟨⟨h.1, fun x => (h.2.1 x).1, h.2.2⟩, fun x => (h.2.1 x).2⟩,
    fun ⟨h, h'⟩ => ⟨h.1, fun x => ⟨h.2.1 x, h' x⟩, h.2.2⟩⟩

variable [Finite Δ]

variable (π) in
def IsTrivialQuotient.character (hl : IsTrivialQuotient A l) : cocycles π A →ₗ[ZMod p] Characters p U where
  toFun z := ⟨fun x => l (z.1 x), continuous_of_discreteTopology.comp z.2.1, fun x y => by
    simp only [z.2.2.2, map_add, hl.invariant _ _ (z.2.2.1 y)]⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ => map_add l _ _
  map_smul' c _ := DFunLike.ext _ _ fun _ => map_smul l c _

variable [DiscreteTopology Δ]

variable (π) in
theorem IsTrivialQuotient.exists_cocycle (hl : IsTrivialQuotient A l) (hU : Surface.IsProjective p U)
    (hΔ : IsPGroup p Δ) (s : Characters p U) : ∃ z ∈ cocycles π A, ∀ x, l (z x) = s x := by
  have : DiscreteTopology (Multiplicative (ZMod p)) := inferInstanceAs (DiscreteTopology (ZMod p))
  have : DiscreteTopology (Multiplicative (ZMod p) × Δ) := instDiscreteTopologyProd
  let left (w : Multiplicative (ZMod p) ≀ᵣ Δ) (d : Δ) := (w.left d).toAdd
  have hmul (a b) : left (a * b) = left a + regular a.right (left b) := rfl
  have hinv (a) : left a⁻¹ = -regular a.right⁻¹ (left a) := by ext; simp [left]
  let B : Subgroup (Multiplicative (ZMod p) ≀ᵣ Δ) :=
    { carrier := {w | left w ∈ A}
      one_mem' := A.zero_mem
      mul_mem' := fun {a _} ha hb => A.add_mem ha (hl.stable a.right _ hb)
      inv_mem' := fun {a} ha => show left a⁻¹ ∈ A from hinv a ▸ A.neg_mem (hl.stable _ _ ha) }
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  obtain ⟨n, hn⟩ := hΔ.exists_card_eq
  obtain ⟨v, hv, h1⟩ := hl.exists_eq_one
  obtain ⟨β, hβ⟩ := hU (A := Multiplicative (ZMod p) × Δ) (B := B)
    (.mk' (fun w => (.ofAdd (l (left w)), w.1.right)) fun a b => by simp [hmul, hl.invariant _ _ b.2])
    ((IsPGroup.of_card (n := p ^ n + n) (by simp [RegularWreathProduct.card, hn, pow_add])).to_subgroup B)
    (fun c => ⟨⟨⟨fun d => .ofAdd ((c.1.toAdd • v) d), c.2⟩, A.smul_mem c.1.toAdd hv⟩,
      Prod.ext (show Multiplicative.ofAdd (l (c.1.toAdd • v)) = c.1 by simp [h1]) rfl⟩)
    (s.toHom.prod π)
  refine ⟨fun x => left (β x), ⟨(continuous_of_discreteTopology (f := fun w : B => left w)).comp β.continuous,
    fun x => (β x).2, fun x y => ?_⟩, fun x => congrArg (·.1.toAdd) (hβ x)⟩
  simp only [map_mul, Subgroup.coe_mul, hmul, show (β x).1.right = π x from congrArg (·.2) (hβ x)]

theorem exists_finite_cocycles (hU : Surface.IsProjective p U) (hΔ : IsPGroup p Δ) {α : U →ₜ* U}
    (hα : ∀ x, π (α x) = π x) (h : HasFiniteCoinvariants (comap (p := p) α))
    (hA : ∀ d, ∀ v ∈ A, regular d v ∈ A) :
    ∃ F : Set (U → Δ → ZMod p), F.Finite ∧ ∀ z ∈ cocycles π A, ∃ w ∈ cocycles π A, z - (w ∘ α - w) ∈ F := by
  obtain ⟨F₀, hF₀, h⟩ := h
  apply regular_induction (A := A) hΔ _ _ hA
  · exact ⟨{0}, Set.finite_singleton _, fun z hz => ⟨0, zero_mem _, funext fun x => by simpa using hz.2.1 x⟩⟩
  rintro A l hl ⟨F, hF, ih⟩
  choose L hL hlL using hl.exists_cocycle π hU hΔ
  refine ⟨_, hF₀.image2 (L · + ·) hF, fun z hz => ?_⟩
  obtain ⟨t, ht⟩ := h (hl.character π ⟨z, hz⟩)
  have hLα : L t ∘ α ∈ cocycles π A :=
    ⟨(hL t).1.comp α.continuous, fun _ => (hL t).2.1 _, by simp [(hL t).2.2, hα]⟩
  obtain ⟨w, hw, hwF⟩ := ih (z - (L t ∘ α - L t) - L (hl.character π ⟨z, hz⟩ - (comap α t - t)))
    (mem_cocycles_inf_ker.2 ⟨sub_mem (sub_mem hz (sub_mem hLα (hL t))) (hL _), fun x => by
      simp only [Pi.sub_apply, map_sub, Function.comp_apply, hlL]
      exact sub_self _⟩)
  refine ⟨L t + w, add_mem (hL t) (mem_cocycles_inf_ker.1 hw).1, _, ht, _, hwF, ?_⟩
  simp only [Pi.add_comp]
  abel

end Cocycles

variable [IsTopologicalGroup E] [U.Normal] [W.Normal]

variable (U) in
def conjInv (e : E) : U →ₜ* U :=
  Profinite.restrict (conjMap e⁻¹) fun x hx => ‹U.Normal›.conj_mem x hx _

theorem coe_conjInv (e : E) (x : U) : (conjInv U e x : E) = e⁻¹ * x * e⁻¹⁻¹ := rfl

variable (U W) in
def deckConj (e : E) : U ⧸ W.subgroupOf U →* U ⧸ W.subgroupOf U :=
  QuotientGroup.map _ _ (conjInv U e).toMonoidHom fun x hx => ‹W.Normal›.conj_mem x hx _

theorem deckConj_mk (e : E) (x : U) : deckConj U W e x = conjInv U e x := rfl

variable (p U W) in
def cochainAction : Representation (ZMod p) E (U → U ⧸ W.subgroupOf U → ZMod p) where
  toFun e := ⟨⟨fun z x d => z (conjInv U e x) (deckConj U W e d), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := LinearMap.ext fun z => funext₂ fun x d => by
    have h (x : U) : conjInv U 1 x = x := Subtype.ext (by simp [coe_conjInv])
    induction d using QuotientGroup.induction_on
    simp [deckConj_mk, h]
  map_mul' a b := LinearMap.ext fun z => funext₂ fun x d => by
    have h (x : U) : conjInv U (a * b) x = conjInv U b (conjInv U a x) :=
      Subtype.ext (by simp [coe_conjInv, mul_assoc])
    induction d using QuotientGroup.induction_on
    simp [deckConj_mk, h]

theorem cochainAction_apply (e : E) (z : U → U ⧸ W.subgroupOf U → ZMod p) (x d) :
    cochainAction p U W e z x d = z (conjInv U e x) (deckConj U W e d) := rfl

variable (p U W) in
abbrev regularCocycles := cocycles (p := p) (quotientMap (W.subgroupOf U)) ⊤

theorem cochainAction_mem (e : E) :
    ∀ z ∈ regularCocycles p U W, cochainAction p U W e z ∈ regularCocycles p U W := fun _ hz =>
  ⟨continuous_pi fun d => (continuous_apply (deckConj U W e d)).comp (hz.1.comp (conjInv U e).continuous),
    fun _ => trivial, fun x y => funext fun d => by simp [cochainAction_apply, hz.2.2, deckConj_mk]⟩

def shapiro (h : W ≤ U) : regularCocycles p U W →ₗ[ZMod p] Characters p W where
  toFun z := ⟨fun w => z.1 (Subgroup.inclusion h w) 1,
    (continuous_apply _).comp (z.2.1.comp (continuous_inclusion h)), fun x y => by
      simp [z.2.2.2, (QuotientGroup.eq_one_iff (N := W.subgroupOf U) (Subgroup.inclusion h x)).2 x.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem act_shapiro (h : W ≤ U) (z : regularCocycles p U W) (u : U) (w : W) :
    act u.1 (shapiro h z) w = z.1 (Subgroup.inclusion h w) u := by
  have : u * conjInv U u (Subgroup.inclusion h w) = Subgroup.inclusion h w * u :=
    Subtype.ext (by simp [coe_conjInv, mul_assoc])
  change z.1 (conjInv U u (Subgroup.inclusion h w)) 1 = _
  simpa [z.2.2.2, (QuotientGroup.eq_one_iff (N := W.subgroupOf U) (Subgroup.inclusion h w)).2 w.2,
    add_comm] using congrArg (z.1 · u) this

section Sum

variable [Fintype (U ⧸ W.subgroupOf U)]

theorem isTrivialQuotient_sum (Δ : Type) [Group Δ] [Fintype Δ] :
    IsTrivialQuotient (p := p) (Δ := Δ) ⊤ (∑ d, LinearMap.proj d) := by
  classical
  exact ⟨by simp, fun d v _ => by simpa using Equiv.sum_comp (.mulLeft d⁻¹) v, Pi.single 1 1, by simp⟩

variable (p U W) in
def corestriction : regularCocycles p U W →ₗ[ZMod p] Characters p U := (isTrivialQuotient_sum _).character _

omit [IsTopologicalGroup E] [U.Normal] in
theorem corestriction_apply (z : regularCocycles p U W) (x : U) : corestriction p U W z x = ∑ d, z.1 x d :=
  LinearMap.sum_apply _ _ _

theorem sum_cochainAction (e : E) (z : U → U ⧸ W.subgroupOf U → ZMod p) (x : U) :
    ∑ d, cochainAction p U W e z x d = ∑ d, z (conjInv U e x) d :=
  (Function.Surjective.of_comp (f := deckConj U W e) (g := QuotientGroup.mk)
    (QuotientGroup.mk_surjective.comp (MulAut.conjNormal (H := U) e⁻¹).surjective)).bijective_of_finite.sum_comp _

variable [IsProP p U]

theorem restrict_corestriction_eq_zero (h : IsOpenIn W U) {z : regularCocycles p U W} {u : U} (hu : u.1 ∉ W)
    (hz : act u.1 (shapiro h.le z) = shapiro h.le z) :
    Characters.restrict h.le (corestriction p U W z) = 0 := by
  refine DFunLike.ext _ _ fun w => (corestriction_apply z (Subgroup.inclusion h.le w)).trans ?_
  rw [← Equiv.sum_comp (.inv _)]
  refine Surface.prod_eq_one_of_periodic (M := Multiplicative (ZMod p))
    (f := fun d => .ofAdd (z.1 (Subgroup.inclusion h.le w) d⁻¹)) (y := (u : U ⧸ W.subgroupOf U)⁻¹)
    (fun d => ?_) fun c => ?_
  · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective d⁻¹
    rw [mul_inv_rev, inv_inv, ← hx, ← QuotientGroup.mk_mul, ← act_shapiro, ← act_shapiro, Subgroup.coe_mul,
      map_mul, Module.End.mul_apply, hz]
  · obtain ⟨k, hk⟩ := (IsProP.isPGroup_quotient p _ h.isOpen).dvd_orderOf
      (mt (QuotientGroup.eq_one_iff (N := W.subgroupOf U) u).1 hu)
    exact Multiplicative.toAdd.injective (by simp [hk])

variable [CompactSpace E] [TotallyDisconnectedSpace E]

theorem infinite_corestriction (hU : Surface.IsProjective p U) (h : IsOpenIn W U) {e : E}
    (hfin : ∀ j ≠ 0, HasFiniteCoinvariants (act (p := p) (U := U) (e ^ j)))
    (hinf : {s : Characters p U | act e s = s}.Infinite) :
    (corestriction p U W '' {z | cochainAction p U W e z = z}).Infinite := by
  have := QuotientGroup.discreteTopology h.isOpen
  have hΔ := IsProP.isPGroup_quotient p _ h.isOpen
  have hl := isTrivialQuotient_sum (p := p) (U ⧸ W.subgroupOf U)
  obtain ⟨j, hj, hdeck⟩ : ∃ j ≠ 0, ∀ d, deckConj U W (e ^ j) d = d := by
    obtain ⟨N, hN⟩ := h.exists_openNormal_commutator_le
    refine ⟨_, (finiteIndex_of_isOpen N.isOpen).index_ne_zero, QuotientGroup.mk_surjective.forall.2 fun x => ?_⟩
    rw [deckConj_mk, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
    exact hN (Subgroup.commutator_mem_commutator (inv_mem (N.toSubgroup.pow_index_mem e)) x.2)
  obtain ⟨F, hF, hcocycles⟩ := exists_finite_cocycles (π := quotientMap (W.subgroupOf U)) hU hΔ
    (α := conjInv U (e ^ j)) (fun x => hdeck x) (hfin j hj) hl.stable_ker
  refine (infinite_image_fixed (corestriction p U W).toAddMonoidHom
    ((cochainAction p U W e).restrict (cochainAction_mem e)).toAddMonoidHom hinf
    (hF.preimage Subtype.val_injective.injOn) fun s hs => ?_).mono
      (Set.image_mono fun _ => congrArg Subtype.val)
  obtain ⟨z, hz, hzs⟩ := hl.exists_cocycle (quotientMap _) hU hΔ s
  simp only [mem_cocycles_inf_ker, LinearMap.sum_apply, LinearMap.proj_apply] at hzs hcocycles
  obtain ⟨w, hw, hwF⟩ := hcocycles (cochainAction p U W e z - z) ⟨sub_mem (cochainAction_mem e z hz) hz,
    fun x => by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_cochainAction, hzs, sub_eq_zero]
      exact DFunLike.congr_fun hs x⟩
  refine ⟨⟨z - ∑ i ∈ .range j, cochainAction p U W (e ^ i) w,
    sub_mem hz (sum_mem fun _ _ => cochainAction_mem _ w hw.1)⟩,
    DFunLike.ext _ _ fun x => (corestriction_apply _ x).trans ?_, ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_apply, hzs]
    rw [Finset.sum_comm]
    simp only [sum_cochainAction, hw.2, Finset.sum_const_zero, sub_zero]
  · have hsum := Finset.sum_range_sub (fun i => cochainAction p U W (e ^ i) w) j
    simp only [pow_succ', map_mul, Module.End.mul_apply, Finset.sum_sub_distrib, pow_zero, map_one,
      Module.End.one_apply] at hsum
    have hw' : cochainAction p U W (e ^ j) w = w ∘ conjInv U (e ^ j) :=
      funext₂ fun x d => congrArg (w _) (hdeck d)
    change cochainAction p U W e (z - _) - (z - _) ∈ F
    rwa [map_sub, sub_sub_sub_comm, map_sum, hsum, hw']

end Sum

theorem exists_fixed_characters [CompactSpace E] [TotallyDisconnectedSpace E] [CompactSpace U] [IsProP p U]
    (hU : Surface.IsProjective p U) (h : IsOpenIn W U) {e : E}
    (hfin : ∀ j ≠ 0, HasFiniteCoinvariants (act (p := p) (U := U) (e ^ j)))
    (hinf : {s : Characters p U | act e s = s}.Infinite) (m : ℕ) :
    ∃ ξ : (Fin m → ZMod p) →ₗ[ZMod p] Characters p W, Function.Injective ξ ∧ (∀ a, act e (ξ a) = ξ a) ∧
      ∀ a ≠ 0, ∀ u ∈ U, act u (ξ a) = ξ a → u ∈ W := by
  have := (W.subgroupOf U).quotient_finite_of_isOpen h.isOpen
  let _ := Fintype.ofFinite (U ⧸ W.subgroupOf U)
  let Z := (LinearMap.eqLocus (cochainAction p U W e) .id).comap (regularCocycles p U W).subtype
  let norm := Characters.restrict h.le ∘ₗ corestriction p U W ∘ₗ Z.subtype
  have hnorm : ¬Module.Finite (ZMod p) (LinearMap.range norm) := fun _ => by
    have := Module.finite_of_finite (ZMod p) (M := LinearMap.range norm)
    refine infinite_corestriction hU h hfin hinf (Set.Finite.of_injOn
      (f := fun s => (Characters.restrict h.le s, fun d : U ⧸ W.subgroupOf U => s d.out))
      (t := LinearMap.range norm ×ˢ .univ) ?_ (fun s _ t _ hst => DFunLike.ext _ _ fun x => ?_)
      (.prod this Set.finite_univ))
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨⟨z, hz⟩, rfl⟩, trivial⟩
    · obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (W.subgroupOf U) x
      have h₁ : s w.1 = t w.1 := congrArg (·.1 ⟨w.1, w.2⟩) hst
      have h₂ : s (x * w) = t (x * w) := hw ▸ congrArg (·.2 x) hst
      rwa [s.map_mul, t.map_mul, h₁, add_left_inj] at h₂
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (n := m)
    (Cardinal.natCast_le_aleph0.trans (not_lt.1 (mt Module.rank_lt_aleph0_iff.1 hnorm)))
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _ (Fintype.linearCombination (ZMod p) v)
    norm.surjective_rangeRestrict
  have hzero (a) (ha : norm (f a) = 0) : a = 0 :=
    (map_eq_zero_iff _ hv.fintypeLinearCombination_injective).1 (hf ▸ Subtype.ext ha)
  refine ⟨shapiro h.le ∘ₗ Z.subtype ∘ₗ f, (injective_iff_map_eq_zero _).2 fun a ha => hzero a ?_,
    fun a => DFunLike.ext _ _ fun w => ?_, fun a ha u hu hfix => by_contra fun hW =>
      ha (hzero a (restrict_corestriction_eq_zero h (u := ⟨u, hu⟩) hW hfix))⟩
  · refine DFunLike.ext _ _ fun w => (corestriction_apply (f a).1 (Subgroup.inclusion h.le w)).trans
      (Finset.sum_eq_zero fun d _ => ?_)
    rw [← d.out_eq', ← act_shapiro, show shapiro h.le (f a).1 = 0 from ha]
    rfl
  · have := congrFun₂ (f a).2 (Subgroup.inclusion h.le w) 1
    rwa [cochainAction_apply, map_one] at this

end MainClauses.AnabelianReciprocity.Tower.Exact.Fixed
