import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CanonicalSubgroupNorm

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative Filter PadicInt AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsUniversalNormHom IsFreeProPQuotient)
variable {p : ℕ} {G A : Type} [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] {O : Subgroup G} [AddCommGroup A] [TopologicalSpace A]
theorem tr_sum [O.FiniteIndex] (o : IsOpen (O : Set G)) {m : O →* Multiplicative A} (c : Continuous m) (g : G) : (m.transfer g).toAdd = ∑ᶠ q, (m (ka ⟨Quotient.out, Quotient.out_eq⟩ g q)).toAdd :=
  (gc_of o c _).1.tr (gc_of o c _).2 g
theorem continuous_transfer₂ [ContinuousAdd A] [O.FiniteIndex] (o : IsOpen (O : Set G)) {m : O →* Multiplicative A} (c : Continuous m) : Continuous m.transfer := by
  have := Fintype.ofFinite (G ⧸ O)
  exact (continuous_finsetSum _ fun q _ => (gc_of o c _).1.1 q).congr fun g => ((tr_sum o c g).trans (finsum_eq_sum_of_fintype _)).symm
theorem tr_kill [O.FiniteIndex] (o : IsOpen (O : Set G)) {m : O →* Multiplicative A} (c : Continuous m) {K : Subgroup G} (n : K.Normal) (l : K ≤ O) (k : K.subgroupOf O ≤ m.ker) : K ≤ m.transfer.ker := fun g h =>
  (tr_sum o c g).trans (finsum_eq_zero_of_forall_eq_zero fun q => k (by
    have : g⁻¹ • q = q := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact QuotientGroup.eq.2 (by simpa using l (n.conj_mem' g h x))
    simpa only [mem_subgroupOf, ka, this] using n.conj_mem' g h q.out))
variable [hp : Fact p.Prime]
omit [MeasureValuedCocycles.Pf G] in
theorem exists_padicInt_character_eq_mul_of_dvd {a : ℤ_[p]} (a0 : a ≠ 0) {t : G →* Multiplicative ℤ_[p]} (c : Continuous t) (h : ∀ g, a ∣ (t g).toAdd) : ∃ u : G →* Multiplicative ℤ_[p], Continuous u ∧ ∀ g, (t g).toAdd = a * (u g).toAdd := by
  choose u hu using h
  exact ⟨.mk' (fun g => ofAdd (u g)) fun x y => show u (x * y) = u x + u y from mul_left_cancel₀ a0 (by rw [mul_add, ← hu, ← hu, ← hu, map_mul, toAdd_mul]),
    ((continuous_const_mul a).isClosedEmbedding (mul_right_injective₀ a0)).isInducing.continuous_iff.2 ((continuous_toAdd.comp c).congr hu), hu⟩
omit [MeasureValuedCocycles.Pf G] in
theorem exists_eq_prime_mul_of_toZMod_eq_zero₂ {t : G →* Multiplicative ℤ_[p]} (c : Continuous t) (h : ∀ g, toZMod (t g).toAdd = 0) : ∃ u : G →* Multiplicative ℤ_[p], Continuous u ∧ ∀ g, (t g).toAdd = p * (u g).toAdd :=
  exists_padicInt_character_eq_mul_of_dvd (Nat.cast_ne_zero.2 hp.1.ne_zero) c fun g => Ideal.mem_span_singleton.1 (by rw [← maximalIdeal_eq_span_p, ← ker_toZMod]; exact h g)
theorem continuous_toZMod₃ : Continuous (toZMod (p := p)) := ((IsLocallyConstant.iff_eventually_eq _).2 fun x => mem_of_superset (Metric.ball_mem_nhds x one_pos) fun y m => (RingHom.sub_mem_ker_iff _).1 (by
  rw [ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, ← dist_eq_norm]; exact m)).continuous
end ProPGrothendieck.SO.V
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative Filter PadicInt AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsUniversalNormHom IsFreeProPQuotient)
theorem q2_holds : Q2 := by
  intro p hp G _ _ _ s pr de
  let X : Subgroup G → Submodule ℤ_[p] (s → ℤ_[p]) := fun K => Submodule.map (LinearMap.funLeft _ _ Subtype.val) ⟨⟨⟨{f : G → ℤ_[p] | Continuous f ∧ (∀ a b, f (a * b) = f a + f b) ∧ ∀ y ∈ K, f y = 0},
    fun a b => ⟨a.1.add b.1, fun x y => by simp only [Pi.add_apply, a.2.1, b.2.1]; abel, fun y m => by simp [a.2.2 y m, b.2.2 y m]⟩⟩, continuous_const, by simp, by simp⟩, fun c f a => ⟨a.1.const_smul c, by simp [a.2.1, mul_add], fun y m => by simp [a.2.2 y m]⟩⟩
  obtain ⟨_, ⟨W₀, rfl⟩, mx⟩ := set_has_maximal_iff_noetherian.2 inferInstance (Set.range fun W : OpenSubgroup G => X ((DetectingSubgroupsIntersection p W.toSubgroup).map W.toSubgroup.subtype)) (Set.range_nonempty _)
  have st : ∀ O ≤ W₀.toSubgroup, IsOpen (O : Set G) → ∀ t : G →* Multiplicative ℤ_[p], Continuous t → (DetectingSubgroupsIntersection p O).map O.subtype ≤ t.ker → (DetectingSubgroupsIntersection p W₀.toSubgroup).map W₀.toSubgroup.subtype ≤ t.ker := fun O l o t c k y m => by
    obtain ⟨f, a, e⟩ := (eq_of_le_of_not_lt (by exact Submodule.map_mono fun f a => ⟨a.1, a.2.1, fun y m => a.2.2 y (kq_mo o l m)⟩) (mx _ ⟨⟨O, o⟩, rfl⟩)).ge ⟨fun g => (t g).toAdd, ⟨c, map_mul t, k⟩, rfl⟩
    exact (de.induction (P := fun g => f g = (t g).toAdd) (fun _ q => MonoidHom.eqOn_closure (f := .mk' (fun g => ofAdd (f g)) a.2.1) (g := t) (fun x q => congrFun e ⟨x, q⟩) q) (isClosed_eq a.1 c) y).symm.trans (a.2.2 y m)
  generalize eK : (DetectingSubgroupsIntersection p W₀.toSubgroup).map W₀.toSubgroup.subtype = K at st
  have step : ∀ t : G →* Multiplicative ℤ_[p], IsUniversalNormHom ⊥ t → ∃ u : G →* Multiplicative ℤ_[p], IsUniversalNormHom ⊥ u ∧ ∀ y ∈ K, (t y).toAdd = p * (u y).toAdd := fun t un => by
    have : ∀ O : (OpenSubgroup G)ᵒᵈ, ∃ u : G →* Multiplicative ℤ_[p], Continuous u ∧ IsSumOverFiniteGSet (G ⧸ (OrderDual.ofDual O).toSubgroup) (fun g => (u g).toAdd) ∧ ∀ y ∈ K, (t y).toAdd = p * (u y).toAdd := fun O' => by
      obtain ⟨O, o, _, l⟩ := exists_open_normal_subset₂ (W₀ ⊓ OrderDual.ofDual O').isOpen (one_mem _)
      have := finiteIndex_of_isOpen_subgroup o
      have := Fintype.ofFinite (G ⧸ O)
      have := profinite_of_isClosed₃ (isClosed_of_isOpen O o)
      obtain ⟨r, dr⟩ := fg_sub de o
      obtain ⟨m, c, rfl, k⟩ := exists_transfer_killing_canonicalSubgroup pr de o un toZMod.toAddMonoidHom continuous_toZMod₃
      obtain ⟨x, cx, kx, ex⟩ := (exists_padicInt_lift_of_zmod_character (pro_sub pr O) dr isClosed_canonicalSubgroup (freeQuotient_canonicalSubgroup (pro_sub pr O) dr)).2 ((AddMonoidHom.toMultiplicative toZMod.toAddMonoidHom).comp m) (continuous_toZMod₃.comp c) k
      obtain ⟨u, cu, eu⟩ := exists_eq_prime_mul_of_toZMod_eq_zero₂ (t := m / x) (c.div' cx) fun g => by rw [MonoidHom.div_apply, toAdd_div, map_sub, ex]; exact sub_self _
      refine ⟨u.transfer, continuous_transfer₂ o cu, ((isSumOverFiniteGSet_iff_transfer o).2 ⟨u, cu, rfl⟩).le o fun _ q => (l q).2, fun y q => ?_⟩
      have : (x.transfer y).toAdd = 0 := st O (fun _ q => (l q).1) o _ (continuous_transfer₂ o cx) (tr_kill o cx canonicalSubgroup_map_subtype_normal (map_subtype_le _) fun z q => kx ((mem_map_iff_mem O.subtype_injective).1 q)) q
      rw [← sub_zero (toAdd _), ← this]
      simp only [tr_sum o c, tr_sum o cx, tr_sum o cu, finsum_eq_sum_of_fintype, Finset.mul_sum, ← eu, ← Finset.sum_sub_distrib]; rfl
    choose u c a b using this
    obtain ⟨y, hy, k⟩ := gc_lim (S := G ⧸ (⊤ : Subgroup G)) de atTop (fun O g _ => (u O g).toAdd) fun j => .of_forall fun O => ⟨fun _ => (isLocallyConstant_toZModPow₇ j).continuous.comp (c O), fun g l _ => by simp⟩
    refine ⟨.mk' (fun g => ofAdd (y g 1)) fun g l => (hy.2 g l 1).trans (congrArg (y g 1 + y l ·) (QuotientGroup.subsingleton_quotient_top.elim _ _)), universalNorm_bot_iff.2 fun O o => ?_,
      fun z q => ext_of_toZModPow.1 fun j => (k j).exists.elim fun O e => by rw [b O z q, map_mul, map_mul, ← e z 1]; rfl⟩
    have := O.quotient_finite_of_isOpen o
    exact isSumOverFiniteGSet_of_toZModPow de fun j => ((k j).and_eventually (eventually_ge_atTop (OrderDual.toDual ⟨O, o⟩))).exists.elim fun O' e => ⟨_, (a O').le (OrderDual.ofDual O').isOpen e.2, fun g => e.1 g 1⟩
  refine ⟨W₀, fun W l o _ t un y m => ext_of_toZModPow.1 fun j => ((RingHom.mem_ker (f := toZModPow j) (r := (t y).toAdd)).1 ?_).trans (map_zero _).symm⟩
  rw [ker_toZModPow, Ideal.mem_span_singleton]
  induction j generalizing t with
  | zero => exact pow_zero (p : ℤ_[p]) ▸ one_dvd _
  | succ j ih => exact (step t un).elim fun u e => (pow_succ' _ _).dvd.trans ((mul_dvd_mul_left _ (ih u e.1)).trans (e.2 y (eK ▸ kq_mo o l ⟨y, m, rfl⟩)).symm.dvd)
theorem q3_of (c3 : C3) : Q3 := by
  suffices ∀ n, AV fun p _ G _ _ => ∀ t : G →* Multiplicative ℤ_[p], Continuous t → DetectingSubgroupsIntersection p G ≤ t.ker → ∀ O : Subgroup G, IsOpen (O : Set G) → O.index = n → IsSumOverFiniteGSet (G ⧸ O) fun g => (t g).toAdd from
    fun p _ G _ _ _ s pr de t c k => universalNorm_bot_iff.2 fun O o => this _ p G s pr de t c k O o rfl
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro p hp G _ _ _ s pr de t c k O o e
  by_cases d : Dense (O : Set G)
  · obtain rfl : O = ⊤ := coe_eq_univ.1 ((isClosed_of_isOpen O o).closure_eq ▸ d.closure_eq)
    exact ⟨fun g _ => (t g).toAdd, ⟨fun _ => c, fun g l _ => map_mul t g l⟩, fun g => (finsum_eq_single (fun _ : G ⧸ (⊤ : Subgroup G) => (t g).toAdd) 1 fun x q => absurd (QuotientGroup.subsingleton_quotient_top.elim _ _) q).symm⟩
  obtain ⟨χ, -, u, l⟩ := exists_character_of_not_dense pr d
  have ou := isOpen_mono l o
  have := finiteIndex_of_isOpen_subgroup ou
  have i : χ.ker.index = p := by simp [index_ker, MonoidHom.range_eq_top.2 u]
  obtain ⟨m, cm, km, rfl⟩ := c3 p G s pr de χ.ker t ou i c k
  have on : IsOpen (O.subgroupOf χ.ker : Set χ.ker) := o.preimage continuous_subtype_val
  refine (isSumOverFiniteGSet_transfer ou on (property_of_open_subgroup (ih _ ?_) pr de ou m cm km _ on rfl)).le (ou.isOpenMap_subtype_val _ on) (map_comap_le _ _)
  have := relIndex_mul_index l
  rw [← e, ← this, i]
  exact (Nat.lt_mul_iff_one_lt_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul (this ▸ (finiteIndex_of_isOpen_subgroup o).1)))).2 hp.1.one_lt
end ProPGrothendieck.SO.V
