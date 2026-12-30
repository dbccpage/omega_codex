import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.AdditiveFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Coinduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Detection

noncomputable section
namespace ProPGrothendieck.SO.V
open Subgroup Topology Multiplicative AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] {s : Finset B} {O : Subgroup B}
theorem v0_tr [O.Normal] (o : IsOpen (O : Set B)) {x : B} (h : O ⊔ zpowers x = ⊤) (μ : O →* Multiplicative ℤ_[p]) (c : Continuous μ) :
    ∃ τ : B →* Multiplicative ℤ_[p], Continuous τ ∧ τ x = μ ⟨x ^ O.index, O.pow_index_mem x⟩ := by
  classical
  have := finiteIndex_of_isOpen_subgroup o
  have := Fintype.ofFinite (B ⧸ O)
  have := Fintype.ofFinite (Quotient (MulAction.orbitRel (zpowers x) (B ⧸ O)))
  refine ⟨μ.transfer, ?_, ?_⟩
  · obtain ⟨y, gc, e⟩ := (isSumOverFiniteGSet_iff_transfer o).2 ⟨μ, c, rfl⟩
    simp only [finsum_eq_sum_of_fintype] at e
    exact (continuous_finsetSum _ fun q _ => gc.1 q).congr fun g => (e g).symm
  · have cj : ∀ (k : ℕ) y (m : y⁻¹ * x ^ k * y ∈ O), ∃ m', μ ⟨_, m⟩ = μ ⟨x ^ k, m'⟩ := fun k y m => by
      obtain ⟨_, ⟨i, rfl⟩, a, u, rfl⟩ := mem_sup_of_normal_right.1 (show y ∈ zpowers x ⊔ O by rw [sup_comm, h]; trivial)
      have e : x ^ k = a * ((x ^ i * a)⁻¹ * x ^ k * (x ^ i * a)) * a⁻¹ := by group
      have m' : x ^ k ∈ O := e ▸ mul_mem (mul_mem u m) (inv_mem u)
      exact ⟨m', by rw [show (⟨x ^ k, m'⟩ : O) = ⟨a, u⟩ * ⟨_, m⟩ * ⟨a, u⟩⁻¹ from Subtype.ext e, map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩
    choose m hm using fun q : Quotient (MulAction.orbitRel (zpowers x) (B ⧸ O)) => cj _ _ (QuotientGroup.out_conj_pow_minimalPeriod_mem O x q.out)
    have : ∀ T : Finset _, ∃ m', ∏ q ∈ T, μ ⟨_, m q⟩ = μ ⟨x ^ ∑ q ∈ T, Function.minimalPeriod (x • ·) q.out, m'⟩ := fun T => by
      induction T using Finset.induction_on with
      | empty => exact ⟨by simp, by rw [Finset.prod_empty, ← map_one μ]; exact congrArg μ (Subtype.ext (by simp))⟩
      | insert a T n ih =>
        obtain ⟨m', e⟩ := ih
        exact ⟨by rw [Finset.sum_insert n, pow_add]; exact mul_mem (m a) m', by rw [Finset.prod_insert n, e, ← map_mul]; exact congrArg μ (Subtype.ext (by simp [Finset.sum_insert n, pow_add]))⟩
    obtain ⟨m', e⟩ := this Finset.univ
    rw [μ.transfer_eq_prod_quotient_orbitRel_zpowers_quot, Finset.prod_congr rfl fun q _ => hm q, e]
    exact congrArg μ (Subtype.ext (by simp only [index_eq_sum_minimalPeriod O x]))
omit hp [MeasureValuedCocycles.Pf B] in
theorem freeQuotient_bot_iff_subgroupOf {D : Subgroup B} (l : O ≤ D) : IsFreeProPQuotient p (⊥ : Subgroup O) ↔ IsFreeProPQuotient p (⊥ : Subgroup (O.subgroupOf D)) :=
  ⟨freeQuotient_bot_of_mulEquiv (subgroupOfEquivOfLe l).symm ((continuous_subtype_val.subtype_mk _).subtype_mk _) ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _),
    freeQuotient_bot_of_mulEquiv (subgroupOfEquivOfLe l) ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) ((continuous_subtype_val.subtype_mk _).subtype_mk _)⟩
omit hp [TopologicalSpace B] [MeasureValuedCocycles.Pf B] in
theorem v0_top {D : Subgroup B} {x : D} (e : D = O ⊔ zpowers x.1) : O.subgroupOf D ⊔ zpowers x = ⊤ := by
  refine map_injective D.subtype_injective ?_
  rw [Subgroup.map_sup, subgroupOf_map_subtype, MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, range_subtype, inf_eq_left.2 (e.ge.trans' le_sup_left)]
  exact e.symm
variable (pp : ProP p B) (d : Dense (Subgroup.closure (s : Set B) : Set B))
include pp d
theorem v0_sub (fz : FZ) {F : Subgroup B} (oF : IsOpen (F : Set B)) (fq : IsFreeProPQuotient p (⊥ : Subgroup F)) (o : IsOpen (O : Set B)) (l : O ≤ F) : IsFreeProPQuotient p (⊥ : Subgroup O) :=
  (freeQuotient_bot_iff_subgroupOf l).2 ((property_of_open_subgroup fz pp d oF fq).choose_spec.choose_spec.2.2.1 _ (o.preimage continuous_subtype_val))
theorem v0_up (ta : TA) [O.Normal] (o : IsOpen (O : Set B)) {D : Subgroup B} (l : O ≤ D) (g : D) : tk p (O.subgroupOf D) g = tk p O g := by
  have := profinite_of_isClosed₃ (isClosed_of_isOpen D (isOpen_mono l o))
  have n : g.1 ∈ normalizer (O : Set B) := normalizer_eq_top O ▸ trivial
  refine ((ta p B s pp d O O le_rfl o le_normalizer).2.2 g ⟨n, n⟩).2.2.2 D D.subtype g continuous_subtype_val (by rwa [range_subtype]) rfl fun f hf y m => ?_
  rw [show y = 1 from Subtype.ext m]
  simpa using hf.2.2 1 (one_mem _) 1 (one_mem _)
theorem v0_one (ta : TA) (tt : TT) [O.Normal] (o : IsOpen (O : Set B)) (fq : IsFreeProPQuotient p (⊥ : Subgroup O)) (x : B) (τ : B →* Multiplicative ℤ_[p]) (c : Continuous τ)
    (h : ∀ y ∈ O, ‖(τ y).toAdd‖ < ‖(τ x).toAdd‖) : tk p O x = 1 := by
  have x0 : 0 < ‖((τ x).toAdd : ℚ_[p])‖ := (norm_nonneg _).trans_lt (h 1 O.one_mem)
  have b : ∀ y : ↥(O ⊔ zpowers x), ‖((τ y).toAdd : ℚ_[p]) / (τ x).toAdd‖ ≤ 1 := fun ⟨y, m⟩ => by
    obtain ⟨a, u, _, ⟨i, rfl⟩, rfl⟩ := mem_sup_of_normal_left.1 m
    rw [norm_div, div_le_one x0]
    show ‖(τ (a * x ^ i)).toAdd‖ ≤ ‖(τ x).toAdd‖
    rw [map_mul τ, map_zpow τ, toAdd_mul, toAdd_zpow, zsmul_eq_mul]
    exact (PadicInt.nonarchimedean _ _).trans (max_le (h a u).le (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)))
  rw [← v0_up pp d ta o le_sup_left (⟨x, mem_sup_right (mem_zpowers x)⟩ : ↥(O ⊔ zpowers x))]
  refine property_of_open_subgroup tt pp d (isOpen_mono le_sup_left o) _ (o.preimage continuous_subtype_val) inferInstance ((freeQuotient_bot_iff_subgroupOf le_sup_left).1 fq) _
    (MonoidHom.mk' (fun y => ofAdd ⟨_, b y⟩) fun y z => congrArg ofAdd (Subtype.ext ?_)) (v0_top rfl) ?_ (PadicInt.isUnit_iff.2 ?_) fun y m => PadicInt.not_isUnit_iff.2 ?_
  · simp [add_div]; rfl
  · exact Continuous.subtype_mk ((continuous_subtype_val.comp (c.comp continuous_subtype_val)).div_const _) _
  · show ‖((τ x).toAdd : ℚ_[p]) / (τ x).toAdd‖ = 1
    rw [norm_div, div_self x0.ne']
  · show ‖((τ y).toAdd : ℚ_[p]) / (τ x).toAdd‖ < 1
    rw [norm_div, div_lt_one x0]
    exact h y m
theorem v0_core (fz : FZ) (ta : TA) (tt : TT) [n : O.Normal] (o : IsOpen (O : Set B)) (fq : IsFreeProPQuotient p (⊥ : Subgroup O)) (g : B)
    (h : ∀ y : O, ∃ τ : B →* Multiplicative ℤ_[p], Continuous τ ∧ τ (g * y) ≠ 1) : tk p O g = 1 := by
  choose τ c h using h
  have := profinite_of_isClosed₃ (isClosed_of_isOpen O o)
  have t0 : ∀ y, 0 < ‖(τ y (g * y)).toAdd‖ := fun y => norm_pos_iff.2 (h y)
  have cn : ∀ y, Continuous fun z => ‖(τ y z).toAdd‖ := fun y => (continuous_toAdd.comp (c y)).norm
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun y : O => {z : O | ‖(τ y (y.1⁻¹ * z)).toAdd‖ < ‖(τ y (g * y)).toAdd‖})
    (fun y => isOpen_lt ((cn y).comp (by fun_prop)) continuous_const) fun y _ => Set.mem_iUnion.2 ⟨y, by simpa using t0 y⟩
  let N : Subgroup B :=
    { carrier := {z | z ∈ O ∧ ∀ y ∈ T, ‖(τ y z).toAdd‖ < ‖(τ y (g * y)).toAdd‖}
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun y m => by rw [map_mul (τ y), toAdd_mul]; exact (PadicInt.nonarchimedean _ _).trans_lt (max_lt (a.2 y m) (b.2 y m))⟩
      one_mem' := ⟨O.one_mem, fun y _ => by simpa using t0 y⟩
      inv_mem' := fun a => ⟨inv_mem a.1, fun y m => by simpa using a.2 y m⟩ }
  have oN : IsOpen (N : Set B) := o.inter (by
    show IsOpen {z | ∀ y ∈ T, ‖(τ y z).toAdd‖ < ‖(τ y (g * y)).toAdd‖}
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun y _ => isOpen_lt (cn y) continuous_const)
  have : N.Normal := ⟨fun z a k => ⟨n.conj_mem z a.1 k, fun y m => by simpa using a.2 y m⟩⟩
  have l : N ≤ O := fun _ a => a.1
  refine tt_mean oN ((ta p B s pp d O N l oN fun _ _ => normalizer_eq_top N ▸ trivial).2.2 g ⟨normalizer_eq_top O ▸ trivial, normalizer_eq_top N ▸ trivial⟩).1 fun q => ?_
  obtain ⟨y, m, e⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ q.out))
  refine v0_one pp d ta tt oN (v0_sub pp d fz o fq oN l) _ (τ y) (c y) fun z a => (a.2 y m).trans_eq ?_
  have e' : ‖(τ y (y.1⁻¹ * q.out)).toAdd‖ < ‖(τ y (g * y)).toAdd‖ := e
  rw [show g * q.out.1 = g * y * (y.1⁻¹ * q.out) by group, map_mul (τ y) (g * y), toAdd_mul, PadicInt.norm_add_eq_max_of_ne e'.ne', max_eq_left e'.le]
theorem v0_mu (fz : FZ) (o : IsOpen (O : Set B)) (fq : IsFreeProPQuotient p (⊥ : Subgroup O)) {m : B → ℂ_[p]} (hm : IsZeroExtendedHom O m) (z : O) (h : m z ≠ 0) : ∃ μ : O →* Multiplicative ℤ_[p], Continuous μ ∧ μ z ≠ 1 := by
  obtain ⟨r, x, dx, -, -, ht, -⟩ := property_of_open_subgroup fz pp d o fq
  choose t c e using fun j => ht fun i => ofAdd (if i = j then 1 else 0)
  have m1 : m 1 = 0 := by simpa using hm.2.2 1 O.one_mem 1 O.one_mem
  by_contra! a
  refine h ((tt_all dx
    { carrier := {y : O | m y = ∑ j, m (x j) * zC p (t j y).toAdd}
      mul_mem' := fun {a b} u w => by
        show m (a * b) = _
        rw [hm.2.2 _ a.2 _ b.2, u, w, ← Finset.sum_add_distrib]
        simp [mul_add]
      one_mem' := by simp [m1]
      inv_mem' := fun {a} u => by
        have := hm.2.2 _ (inv_mem a.2) _ a.2
        rw [inv_mul_cancel, m1, u] at this
        show m a⁻¹ = _
        simpa using eq_neg_of_add_eq_zero_left this.symm }
    (isClosed_eq (hm.1.comp continuous_subtype_val) (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_padicInt_coe.comp (continuous_toAdd.comp (c j))))) (fun i => ?_) z).trans ?_)
  · show m (x i) = _
    simp [show ∀ j, t j (x i) = _ from fun j => congrFun (e j) i, apply_ite (zC p)]
  · simp [a _ (c _)]
omit pp d
theorem v0_of (fz : FZ) (ta : TA) (tt : TT) : V0 := by
  intro p _ B _ _ _ s pp d F oF nF fq W l
  rw [or_iff_not_imp_right]
  intro h O lO o nO g m
  have fO := v0_sub pp d fz oF fq o lO
  have oU : IsOpen (↑(O ⊔ zpowers g) : Set B) := isOpen_mono le_sup_left o
  have := profinite_of_isClosed₃ (isClosed_of_isOpen _ oU)
  obtain ⟨s', d'⟩ := fg_sub d oU
  have o' : IsOpen (O.subgroupOf (O ⊔ zpowers g) : Set ↥(O ⊔ zpowers g)) := o.preimage continuous_subtype_val
  have := finiteIndex_of_isOpen_subgroup o'
  rw [← v0_up pp d ta o le_sup_left (⟨g, mem_sup_right (mem_zpowers g)⟩ : ↥(O ⊔ zpowers g))]
  refine v0_core (pro_sub pp _) d' fz ta tt o' ((freeQuotient_bot_iff_subgroupOf le_sup_left).1 fO) _ fun y => ?_
  set x : ↥(O ⊔ zpowers g) := ⟨g, mem_sup_right (mem_zpowers g)⟩ * y with hx
  have k : x.1 ^ (O.subgroupOf (O ⊔ zpowers g)).index ∈ O := (O.subgroupOf (O ⊔ zpowers g)).pow_index_mem x
  obtain ⟨f, hf, f0⟩ : ∃ f : B → ℂ_[p], IsZeroExtendedHom O f ∧ f (x.1 ^ (O.subgroupOf (O ⊔ zpowers g)).index) ≠ 0 := by
    by_contra! a
    exact h ⟨x, fun w => m ((W.mul_mem_cancel_right (l (lO y.2))).1 w), O, lO, _, FiniteIndex.index_ne_zero, o, k, a⟩
  obtain ⟨μ, c, e⟩ := v0_mu pp d fz o fO hf ⟨_, k⟩ f0
  have gx : g ∈ O ⊔ zpowers x.1 := ((O ⊔ zpowers x.1).mul_mem_cancel_right (mem_sup_left (show y.1.1 ∈ O from y.2))).1 (mem_sup_right (mem_zpowers x.1))
  obtain ⟨τ, cτ, eτ⟩ := v0_tr o' (x := x) (v0_top (le_antisymm (sup_le le_sup_left (zpowers_le.2 gx)) (sup_le le_sup_left (zpowers_le.2 x.2)))) (μ.comp (subgroupOfEquivOfLe le_sup_left).toMonoidHom)
    (c.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  exact ⟨τ, cτ, by rw [eτ]; exact e⟩
end ProPGrothendieck.SO.V
