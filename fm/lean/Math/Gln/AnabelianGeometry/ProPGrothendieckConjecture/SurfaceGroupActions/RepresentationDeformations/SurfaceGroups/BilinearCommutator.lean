import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Subgroup
open scoped commutatorElement
section
variable {G : Type} [Group G]
theorem prod_ofFn_mul_center {g : ℕ} (f : Fin g → G) (c : Fin g → center G) : (List.ofFn fun i => f i * c i).prod = (List.ofFn f).prod * ↑(∏ i, c i) := by
  induction g with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih (fun i => f i.succ) fun i => c i.succ, Fin.prod_univ_succ, Subgroup.coe_mul, mul_assoc, mul_assoc,
      ← mul_assoc (c 0 : G), ← mem_center_iff.1 (c 0).2, mul_assoc]
def centralCommutatorHom (A : Subgroup G) (h : ⁅A, ⊤⁆ ≤ center G) : A →* G →* center G :=
  have k : ∀ (s : A) x, ⁅s.1, x⁆ ∈ center G := fun s x => h (commutator_mem_commutator s.2 trivial)
  MonoidHom.mk' (fun s => MonoidHom.mk' (fun x => ⟨_, k s x⟩) fun x y => Subtype.ext (by
      show _ = ⁅s.1, x⁆ * ⁅s.1, y⁆
      rw [← mul_inv_cancel_right ⁅s.1, y⁆ x, ← mem_center_iff.1 (k s y) x]; group))
    fun s t => MonoidHom.ext fun x => Subtype.ext (by
      show ⁅s.1 * t.1, x⁆ = ⁅s.1, x⁆ * ⁅t.1, x⁆
      rw [mem_center_iff.1 (k t x), ← mul_inv_cancel_right ⁅t.1, x⁆ s.1, ← mem_center_iff.1 (k t x) s.1]; group)
theorem coe_centralCommutator_apply (A : Subgroup G) (h : ⁅A, ⊤⁆ ≤ center G) (s : A) (x : G) : (centralCommutatorHom A h s x : G) = ⁅s.1, x⁆ := rfl
theorem exists_mul_surface_relation_eq_one {g : ℕ} (A : Subgroup G) (h : ⁅A, ⊤⁆ ≤ center G) (c : A ≤ commutator G) (w : Fin g ⊕ Fin g → G) (gen : ∀ D : Subgroup G, (∀ i, w i ∈ D) → ∀ y, y ∈ D)
    (r : rel (w ∘ .inl) (w ∘ .inr) ∈ (⁅A, (⊤ : Subgroup G)⁆ : Subgroup G)) : ∃ s : _ → A, rel ((fun i => s i * w i) ∘ .inl) ((fun i => s i * w i) ∘ .inr) = 1 := by
  classical
  let β := centralCommutatorHom A h
  let Φ : (Fin g ⊕ Fin g → A) →* center G := ∏ i, (β.flip (w (.inr i))).comp (Pi.evalMonoidHom _ (.inl i)) / (β.flip (w (.inl i))).comp (Pi.evalMonoidHom _ (.inr i))
  have e : ∀ s, Φ s = ∏ i, β (s (.inl i)) (w (.inr i)) / β (s (.inr i)) (w (.inl i)) := fun s => by simp [Φ]
  have o : ⁅A, ⊤⁆ ≤ Φ.range.map (center G).subtype := commutator_le.2 fun s m x _ => ⟨β ⟨s, m⟩ x, gen (Φ.range.comap (β ⟨s, m⟩)) (by
    rintro (i | i)
    · refine inv_mem_iff.1 ⟨Pi.mulSingle (.inr i) ⟨s, m⟩, ?_⟩
      rw [e, Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp)]; simp
    · refine ⟨Pi.mulSingle (.inl i) ⟨s, m⟩, ?_⟩
      rw [e, Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp)]; simp) x, rfl⟩
  obtain ⟨_, ⟨s, rfl⟩, q⟩ := o (inv_mem r)
  have z : ∀ (t : A), ∀ x ∈ commutator G, β t x = 1 := fun t x m => Abelianization.commutator_subset_ker _ m
  have l : ∀ (t : A) x y, ⁅t.1 * x, y⁆ = ⁅x, y⁆ * β t y := fun t x y => by
    have := commutatorElement_eq_one_iff_mul_comm.1 (congrArg Subtype.val (z t _ (commutator_mem_commutator (mem_top x) (mem_top y))))
    rw [coe_centralCommutator_apply, ← mul_inv_cancel_right ⁅x, y⁆ t.1, ← this]; group
  refine ⟨s, ?_⟩
  rw [← mul_inv_cancel (rel (w ∘ .inl) (w ∘ .inr)), ← q, e]
  refine Eq.trans (congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))) (prod_ofFn_mul_center _ _)
  show ⁅(s _ : G) * w _, (s _ : G) * w _⁆ = ⁅w (.inl i), w (.inr i)⁆ * _
  rw [l, map_mul, z _ _ (c (s _).2), one_mul, ← commutatorElement_inv, l, mul_inv_rev, commutatorElement_inv, div_eq_inv_mul, Subgroup.coe_mul, ← mul_assoc,
    mem_center_iff.1 (β _ _)⁻¹.2]
  rfl
theorem exists_proper_subgroup_commutator_pow_mem {p : ℕ} [Fact p.Prime] [Finite G] (hp : IsPGroup p G) {D : Subgroup G} (n : D ≠ ⊤) :
    ∃ M, D ≤ M ∧ M ≠ ⊤ ∧ (∀ x y, x * y * x⁻¹ * y⁻¹ ∈ M) ∧ ∀ x, x ^ p ∈ M := by
  obtain ⟨M, m, le⟩ := (eq_top_or_exists_le_coatom D).resolve_left n
  have := hp.isNilpotent
  have := NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent m
  have := QuotientGroup.nontrivial_iff.2 m.1
  obtain ⟨k, k0, e⟩ := (hp.to_quotient M).nontrivial_iff_card.1 this
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ M) p (e ▸ dvd_pow_self p k0.ne')
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M y
  have t := m.2 ((zpowers (QuotientGroup.mk' M y)).comap (QuotientGroup.mk' M)) (SetLike.lt_iff_le_and_exists.2 ⟨fun x o => by
      rw [mem_comap, QuotientGroup.mk'_apply M x, (QuotientGroup.eq_one_iff x).2 o]; exact one_mem _, y, mem_zpowers _, fun o => by
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).2 o, orderOf_one] at hy; exact (Fact.out : p.Prime).one_lt.ne hy⟩)
  have u : ∀ x, ∃ j : ℤ, QuotientGroup.mk' M y ^ j = QuotientGroup.mk' M x := fun x => t.ge (mem_top x)
  refine ⟨M, le, m.1, fun a b => (QuotientGroup.eq_one_iff _).1 ?_, fun a => (QuotientGroup.eq_one_iff _).1 ?_⟩
  · obtain ⟨i, hi⟩ := u a
    obtain ⟨j, hj⟩ := u b
    rw [← QuotientGroup.mk'_apply]
    simp only [map_mul, map_inv, ← hi, ← hj]; group
  · obtain ⟨i, hi⟩ := u a
    rw [← QuotientGroup.mk'_apply, map_pow, ← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hy, pow_orderOf_eq_one, one_zpow]
end
theorem sum_symmetric_smul_alternating_eq_zero {R M I : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype I] (b : I → I → M) (h : ∀ k, b k k = 0) (h' : ∀ k m, b k m + b m k = 0)
    (U : I → I → R) (s : ∀ k m, U m k = U k m) : ∑ k, ∑ m, U k m • b k m = 0 := by
  rw [← Fintype.sum_prod_type']
  exact Finset.sum_ninvolution Prod.swap (fun a => by rw [Prod.fst_swap, Prod.snd_swap, s, ← smul_add, h', smul_zero])
    (fun a n e => n (by rw [show a.2 = a.1 from congrArg Prod.fst e, h, smul_zero])) (fun _ => Finset.mem_univ _) Prod.swap_swap
theorem isLocallyConstant_toZModPow₈ {p : ℕ} [Fact p.Prime] (n : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) n) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos : (0 : ℝ) < p) (-n : ℤ))] with y m
  rwa [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {g : ℕ} {a b : Fin g → V}
  (hP : ProP p V) (h : IsProPSurfaceGroup p a b)
include hP
omit [TotallyDisconnectedSpace V] [Fact p.Prime] in
theorem finite_isPGroup_quotient_of_isOpen (N : Subgroup V) [N.Normal] (o : IsOpen (N : Set V)) : Finite (V ⧸ N) ∧ IsPGroup p (V ⧸ N) ∧ IsLocallyConstant (QuotientGroup.mk' N) :=
  ⟨N.quotient_finite_of_isOpen o, .of_card (hP N o inferInstance).choose_spec, ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ N o⟩
include h
omit [Fact p.Prime] in
theorem injective_of_continuous_surjective_hopfian {β : V →* V} (c : Continuous β) (s : Function.Surjective β) [T2Space V] : Function.Injective β := (injective_iff_map_eq_one β).2 fun y o => by_contra fun n0 => by
  obtain ⟨N, m⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := y)) (Ne.symm n0)
  obtain ⟨_, i, lc⟩ := finite_isPGroup_quotient_of_isOpen hP N.toSubgroup N.isOpen
  have : Finite {t : V →* V ⧸ N.toSubgroup // IsLocallyConstant t} := .of_injective (fun t => (t.1 ∘ a, t.1 ∘ b)) fun t u e => Subtype.ext ((h.2.2 _ i (u.1 ∘ a) (u.1 ∘ b)
    (by rw [← ProSigmaSurfaceGroups.map_surfaceRel, h.2.1, map_one])).unique ⟨t.2, congrArg Prod.fst e, congrArg Prod.snd e⟩ ⟨u.2, rfl, rfl⟩)
  obtain ⟨t, e⟩ := Finite.surjective_of_injective (f := fun t : {t : V →* V ⧸ N.toSubgroup // IsLocallyConstant t} => ⟨t.1.comp β, t.2.comp_continuous c⟩)
    (fun t u e => Subtype.ext ((MonoidHom.cancel_right s).1 (congrArg Subtype.val e))) ⟨QuotientGroup.mk' _, lc⟩
  exact m ((QuotientGroup.eq_one_iff y).1 ((DFunLike.congr_fun (congrArg Subtype.val e) y).symm.trans (by simp [o]))) rfl
theorem exists_continuous_hom_of_relation_eq_one [T2Space V] (w : Fin g ⊕ Fin g → V) (r : rel (w ∘ .inl) (w ∘ .inr) = 1) : ∃ κ : V →* V, Continuous κ ∧ ∀ i, κ (Sum.elim a b i) = w i := by
  let H := (Subgroup.closure (Set.range fun i => (Sum.elim a b i, w i))).topologicalClosure
  have : CompactSpace H := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact
  have m : ∀ i, (Sum.elim a b i, w i) ∈ H := fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
  let f := (MonoidHom.fst V V).comp H.subtype
  have fc : Continuous f := continuous_fst.comp continuous_subtype_val
  obtain ⟨κ, c, e⟩ := CurveSurfaceGroup.as_lift f ((MonoidHom.snd V V).comp H.subtype) fc (M.mk_dense hP h f.range (isCompact_range fc).isClosed fun i => ⟨⟨_, m i⟩, rfl⟩)
    (continuous_snd.comp continuous_subtype_val) (by
    rintro ⟨⟨x, y⟩, hz⟩ (rfl : x = 1)
    show y = 1
    by_contra hy
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ({y} : Set V)ᶜ) isOpen_compl_singleton (Ne.symm hy)
    let k := QuotientGroup.mk' N.toSubgroup
    obtain ⟨_, i, -⟩ := finite_isPGroup_quotient_of_isOpen hP N.toSubgroup N.isOpen
    have := QuotientGroup.discreteTopology (N := N.toSubgroup) N.isOpen
    obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := h.2.2 _ i (k ∘ w ∘ .inl) (k ∘ w ∘ .inr) (by rw [← ProSigmaSurfaceGroups.map_surfaceRel, r, map_one])
    have : H ≤ (t.comp (MonoidHom.fst V V)).eqLocus (k.comp (MonoidHom.snd V V)) := Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).2 (by
        rintro _ ⟨i | i, rfl⟩
        exacts [congrFun t2 i, congrFun t3 i]))
      (isClosed_eq (t1.continuous.comp continuous_fst) (QuotientGroup.continuous_mk.comp continuous_snd))
    have e : t 1 = k y := this hz
    rw [map_one] at e
    exact hN ((QuotientGroup.eq_one_iff y).1 e.symm) rfl)
  exact ⟨κ, c, fun i => e ⟨_, m i⟩⟩
theorem mem_of_isClosed_of_generators_mem₅ (w : Fin g ⊕ Fin g → V) (k : ∀ D : Subgroup V, IsClosed (D : Set V) → (∀ x y : V, x * y * x⁻¹ * y⁻¹ ∈ D) → (∀ x, x ^ p ∈ D) → ∀ i, w i / Sum.elim a b i ∈ D)
    (D : Subgroup V) (c : IsClosed (D : Set V)) (m : ∀ i, w i ∈ D) (y : V) : y ∈ D := by_contra fun n => by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (y * ·) ⁻¹' (D : Set V)ᶜ) (c.isOpen_compl.preimage (by fun_prop)) (by simpa)
  obtain ⟨_, i, lc⟩ := finite_isPGroup_quotient_of_isOpen hP N.toSubgroup N.isOpen
  obtain ⟨L, le, t, c1, c2⟩ := exists_proper_subgroup_commutator_pow_mem i (D := D.map (QuotientGroup.mk' N.toSubgroup)) fun e => by
    obtain ⟨d, o, q⟩ := e.ge (mem_top (QuotientGroup.mk' N.toSubgroup y))
    exact hN (QuotientGroup.eq.1 q.symm) (by simpa using o)
  have cl : IsClosed (L.comap (QuotientGroup.mk' N.toSubgroup) : Set V) := Subgroup.isClosed_of_isOpen _ (lc _)
  refine t (eq_top_iff.2 fun x _ => ?_)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
  refine M.mk_dense hP h _ cl (fun j => ?_) x
  simpa using mul_mem (inv_mem (k _ cl (fun x y => by simp only [mem_comap, map_mul, map_inv]; exact c1 _ _) (fun x => by rw [mem_comap, map_pow]; exact c2 _) j)) (show w j ∈ L.comap _ from le ⟨_, m j, rfl⟩)
variable {l : Fin g ⊕ Fin g → V →* Multiplicative ℤ_[p]} (hl : ∀ i, Continuous (l i) ∧ ∀ k, (l i (Sum.elim a b k)).toAdd = if i = k then 1 else 0)
include hl
theorem additive_locallyConstant_eq_sum_coordinates {n : ℕ} {A : Type} [AddCommGroup A] [Module (ZMod (p ^ n)) A] (f : V → A) (ad : ∀ x y, f (x * y) = f x + f y) (lc : IsLocallyConstant f) (q : V) :
    f q = ∑ k, PadicInt.toZModPow n (l k q).toAdd • f (Sum.elim a b k) := by
  let F : V →* Multiplicative A := .mk' (fun q => .ofAdd (f q - ∑ k, PadicInt.toZModPow n (l k q).toAdd • f (Sum.elim a b k))) fun x y => by
    simp only [ad, map_mul, toAdd_mul, map_add, add_smul, Finset.sum_add_distrib, ← ofAdd_add]; congr 1; abel
  have c : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [lc.eventually_eq x, Filter.eventually_all.2 fun k => ((isLocallyConstant_toZModPow₈ n).comp_continuous (continuous_toAdd.comp (hl k).1)).eventually_eq x] with y e e'
    simp only [Function.comp] at e'
    simp only [F, MonoidHom.mk'_apply, e, e']
  exact sub_eq_zero.1 (M.mk_dense hP h F.ker (c.isClosed_fiber 1) (fun i => (sub_eq_zero (G := A)).2 (by simp [(hl _).2, apply_ite (PadicInt.toZModPow n), -Fintype.sum_sum_type])) q)
theorem map_relation_eq_one_of_commutator_le_center {u v : Fin g → V} {c : ℤ_[p]} (e : ∀ k m, om p u v (l k) (l m) = c * om p a b (l k) (l m)) {G : Type} [Group G] [Finite G] (i : IsPGroup p G) (ρ : V →* G)
    (lc : IsLocallyConstant ρ) (z : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ center G) : ρ (rel u v) = 1 := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (i.to_subgroup (center G))
  let := AddCommGroup.zmodModule (n := p ^ n) (G := Additive (center G)) fun x => by rw [← hn]; exact pow_card_eq_one' (x := x.toMul)
  let B : V → V → Additive (center G) := fun x y => .ofMul (centralCommutatorHom ⊤ z ⟨ρ x, trivial⟩ (ρ y))
  let τ : _ → V → ZMod (p ^ n) := fun k q => PadicInt.toZModPow n (l k q).toAdd
  have R : ∀ u v : Fin g → V, ρ (rel u v) = ((∑ k, ∑ m, (∑ j, τ k (u j) * τ m (v j)) • B (Sum.elim a b k) (Sum.elim a b m)).toMul : center G) := fun u v => by
    have : ∀ x y, B x y = ∑ k, ∑ m, (τ k x * τ m y) • B (Sum.elim a b k) (Sum.elim a b m) := fun x y => by
      rw [additive_locallyConstant_eq_sum_coordinates (n := n) hP h hl (B · y) (fun s t => congrArg Additive.ofMul (DFunLike.congr_fun ((congrArg _ (Subtype.ext (map_mul ρ s t))).trans
        (map_mul (centralCommutatorHom ⊤ z) ⟨ρ s, trivial⟩ ⟨ρ t, trivial⟩)) _)) (lc.comp fun s => Additive.ofMul (centralCommutatorHom ⊤ z ⟨s, trivial⟩ (ρ y))) x]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [additive_locallyConstant_eq_sum_coordinates (n := n) hP h hl (B _) (fun s t => by simp only [B, map_mul, ofMul_mul]) (lc.comp fun s => Additive.ofMul (centralCommutatorHom ⊤ z _ s)) y, Finset.smul_sum]
      simp only [smul_smul, τ]
    simp only [Finset.sum_smul]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    simp only [← this]
    have := prod_ofFn_mul_center (fun _ => 1) fun j => (B (u j) (v j)).toMul
    simp only [one_mul, List.ofFn_const, List.prod_replicate, one_pow] at this
    rw [ProSigmaSurfaceGroups.map_surfaceRel, toMul_sum, ← this]
    rfl
  have r := R a b
  rw [h.2.1, map_one, eq_comm, OneMemClass.coe_eq_one, toMul_eq_one] at r
  have := sum_symmetric_smul_alternating_eq_zero (fun k m => B (Sum.elim a b k) (Sum.elim a b m)) (fun k => Subtype.ext (commutatorElement_self _))
    (fun k m => Subtype.ext (show ⁅_, _⁆ * ⁅_, _⁆ = 1 by rw [← commutatorElement_inv, inv_mul_cancel]))
    (fun k m => ∑ j, τ k (u j) * τ m (v j) - PadicInt.toZModPow n c * ∑ j, τ k (a j) * τ m (b j)) fun k m => by
      have := congrArg (PadicInt.toZModPow n) (e k m)
      simp only [om, map_sum, map_mul, map_sub, Finset.sum_sub_distrib] at this
      simp only [mul_comm (τ m _)]
      linear_combination -this
  simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, r, smul_zero, sub_zero] at this
  rw [R, this]
  rfl
end
theorem similitudesLift_of_padicCharacterCoordinates (hl : PadicCharacterCoordinates) : SimilitudesLift := by
  intro p _ V _ _ _ _ _ _ g a b hP h u v c e d
  obtain ⟨l, l1, -, -, -, l5⟩ := hl p V g a b hP h
  let K : Set (Fin g ⊕ Fin g → V) := {w | ∀ f : V →* Multiplicative ℤ_[p], Continuous f → ∀ i, f (w i) = f (Sum.elim u v i)}
  have gen : ∀ w ∈ K, ∀ D : Subgroup V, IsClosed (D : Set V) → (∀ i, w i ∈ D) → ∀ y, y ∈ D := fun w m => mem_of_isClosed_of_generators_mem₅ hP h w fun D c c1 c2 i => l5 D c c1 _
    (.inr ⟨c2, fun k => by rw [map_div, m _ (l1 k).1, ← map_div]; exact d _ (l1 k).1 i⟩)
  have fin : ∀ N : OpenNormalSubgroup V, ∃ w ∈ K, rel (w ∘ .inl) (w ∘ .inr) ∈ N := fun N => by
    have S : ∀ k, ∀ ρ, ρ = QuotientGroup.mk' (N.toSubgroup ⊔ Subgroup.lowerCentralSeries ⊤ (k + 2)) → ⁅(Subgroup.lowerCentralSeries ⊤ k).map ρ, ⊤⁆ = (Subgroup.lowerCentralSeries ⊤ (k + 1)).map ρ ∧
        (Subgroup.lowerCentralSeries ⊤ (k + 1)).map ρ ≤ center _ := by
      rintro k _ rfl
      refine ⟨by rw [Subgroup.lowerCentralSeries_succ _ k, map_commutator, map_top_of_surjective _ (QuotientGroup.mk'_surjective _)], ?_⟩
      rintro _ ⟨x, m, rfl⟩
      refine mem_center_iff.2 fun y => ?_
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ y
      rw [eq_comm, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).2 (mem_sup_right (commutator_mem_commutator m trivial))
    have T : ∀ k, ∃ w ∈ K, rel (w ∘ .inl) (w ∘ .inr) ∈ N.toSubgroup ⊔ Subgroup.lowerCentralSeries ⊤ (k + 2) := fun k => by
      obtain ⟨_, i, lc⟩ := finite_isPGroup_quotient_of_isOpen hP (N.toSubgroup ⊔ Subgroup.lowerCentralSeries ⊤ (k + 2)) (isOpen_mono le_sup_left N.isOpen)
      obtain ⟨s1, s2⟩ := S k _ rfl
      rw [← s1] at s2
      induction k with
      | zero =>
        rw [Subgroup.lowerCentralSeries_zero, map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at s2
        exact ⟨_, fun _ _ _ => rfl, (QuotientGroup.eq_one_iff _).1 (map_relation_eq_one_of_commutator_le_center hP h l1 (fun k m => e _ _ (l1 k).1 (l1 m).1) i _ lc s2)⟩
      | succ k ih =>
        obtain ⟨f', i', lc'⟩ := finite_isPGroup_quotient_of_isOpen hP (N.toSubgroup ⊔ Subgroup.lowerCentralSeries ⊤ (k + 2)) (isOpen_mono le_sup_left N.isOpen)
        obtain ⟨w, m, r⟩ := ih f' i' lc' (S k _ rfl).1 ((S k _ rfl).1.le.trans (S k _ rfl).2)
        have le : Subgroup.lowerCentralSeries (⊤ : Subgroup V) (k + 1) ≤ commutator V := commutator_mono le_top le_top
        obtain ⟨s, q⟩ := exists_mul_surface_relation_eq_one _ s2 (by rw [Subgroup.lowerCentralSeries_succ _ k, map_commutator]; exact commutator_mono le_top le_top) (QuotientGroup.mk' _ ∘ w)
          (fun D o y => by
            obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ y
            exact gen w m (D.comap _) (Subgroup.isClosed_of_isOpen _ (lc _)) o y)
          (by
            rw [s1, Function.comp_assoc, Function.comp_assoc, ← ProSigmaSurfaceGroups.map_surfaceRel, ← mem_comap, comap_map_eq, QuotientGroup.ker_mk']
            exact SetLike.le_def.1 (sup_le (le_sup_left.trans le_sup_right) le_sup_left) r)
        choose t tm te using fun j => (s j).2
        refine ⟨fun j => t j * w j, fun f o j => by rw [map_mul, m f o, show f (t j) = 1 from Abelianization.commutator_subset_ker f (le (tm j)), one_mul], (QuotientGroup.eq_one_iff _).1 ?_⟩
        rw [← QuotientGroup.mk'_apply, ProSigmaSurfaceGroups.map_surfaceRel, ← q]
        simp only [Function.comp_def, map_mul, te]
    obtain ⟨_, i, -⟩ := finite_isPGroup_quotient_of_isOpen hP N.toSubgroup N.isOpen
    obtain ⟨k, o⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 i.isNilpotent
    rw [← map_top_of_surjective _ (QuotientGroup.mk'_surjective _), ← map_lowerCentralSeries, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at o
    obtain ⟨w, m, r⟩ := T k
    exact ⟨w, m, (sup_le le_rfl ((Subgroup.lowerCentralSeries_antitone _ (Nat.le_add_right k 2)).trans o) :) r⟩
  have cK : IsClosed K := by
    simp only [K, Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun o => isClosed_iInter fun i => isClosed_eq (o.comp (continuous_apply i)) continuous_const
  have cr : Continuous fun w : Fin g ⊕ Fin g → V => rel (w ∘ .inl) (w ∘ .inr) := by
    simp only [rel, List.ofFn_eq_map]
    exact continuous_list_prod _ fun i _ => by simp only [Function.comp]; fun_prop
  obtain ⟨w, m, r⟩ : 1 ∈ (fun w : Fin g ⊕ Fin g → V => rel (w ∘ .inl) (w ∘ .inr)) '' K := by_contra fun n => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (cK.isCompact.image cr).isClosed.isOpen_compl n
    obtain ⟨w, m, r⟩ := fin N
    exact hN r ⟨w, m, rfl⟩
  obtain ⟨κ, kc, ke⟩ := exists_continuous_hom_of_relation_eq_one hP h w r
  have s : Function.Surjective κ := gen w m κ.range (isCompact_range kc).isClosed fun i => ⟨_, ke i⟩
  exact ⟨MulEquiv.ofBijective κ ⟨injective_of_continuous_surjective_hopfian hP h kc s, s⟩, kc, fun f o i => (congrArg f (ke i)).trans (m f o i)⟩
end ProPGrothendieck.SurfaceGroupOuterActions.A
