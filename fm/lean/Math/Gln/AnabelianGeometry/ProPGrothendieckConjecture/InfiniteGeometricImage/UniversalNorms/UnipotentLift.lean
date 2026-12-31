import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.TwistedLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.InverseCharacter

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Module
open ProPGrothendieck.SO.C (IsOpenInvariant)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {V W : Subgroup Y.Q} {u : MulAut Y.Q} {k' : V → V}
theorem t1_tr (hk : ∀ y, (k' y : Y.Q) = u y) (hW : ∀ y ∈ W, u y ∈ W) (m : ℕ) : ∀ (f : Y.Q → ℂ_[p]) (g : V → ℂ_[p]), (∀ y : V, y.1 ∈ W → f y = g y) →
    ∀ y : V, y.1 ∈ W → ((pb u - 1) ^ m) f y = ((LinearMap.funLeft ℂ_[p] ℂ_[p] k' - 1) ^ m) g y := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m i =>
    intro f g h
    rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply]
    refine i _ _ fun y a => ?_
    show f (u y) - f y = g (k' y) - g y
    rw [← hk, h _ (hk y ▸ hW _ a), h y a]
theorem t1_sh (h : IsOpenAbelianQuotient W V) (oV : IsOpen (V : Set Y.Q)) (cu : Continuous u) (eV : IsOpenInvariant u V) (eW : IsOpenInvariant u W) (un : isUnipotentOnForms V u) (hk : ∀ y, (k' y : Y.Q) = u y) {r : ℕ}
    (H : ∀ ζ : V →* ℂ_[p], Continuous ζ → ζ ≠ 1 → W.subgroupOf V ≤ ζ.ker → ∀ z ∈ ContinuousTwistedCocycles ζ, ((LinearMap.funLeft ℂ_[p] ℂ_[p] k' - 1) ^ r) z ∈ TwistedCoboundaries ζ) : isUnipotentOnForms W u := by
  obtain ⟨m0, un⟩ := un
  refine ⟨m0 + r, fun l a => funext fun y => ?_⟩
  have st := t1_in (formsOnSubgroup W) (t1_st cu eW) (m0 + r) l a
  by_cases w : y ∈ W
  swap
  · exact st.2.1 y w
  have := finite_characters_trivial_on_subgroup (p := p) h
  have := Fintype.ofFinite (charactersTrivialOnSubgroup p h.2.1)
  have := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  have i : ((W.subgroupOf V).index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (relIndex_ne_zero_of_isOpen₃ h.1)
  obtain ⟨b, mb, a', e⟩ := IR.sh_holds V ℂ_[p] (W.subgroupOf V) (charactersTrivialOnSubgroup p h.2.1) 1 (·.1) (.mk0 _ i) (h.1.preimage continuous_subtype_val) continuous_const rfl (relIndex_ne_zero_of_isOpen₃ h.1) (fun ζ y m => trivialCharacter_apply_eq_one_of_mem h ζ m) (sum_trivialOn_characters_orthogonality h)
    (fun y => l y) (mem_Zc_iff_continuous_cocycle.2 ⟨a.1.comp (continuous_subtype_val.comp continuous_subtype_val), fun u v => by simpa using a.2.2 _ u.2 _ v.2⟩)
  have ag := t1_tr hk (fun y => (eW.2 y).2) (m0 + r) l (∑ ζ, b ζ) (fun y w => by simpa using e ⟨y, w⟩) ⟨y, h.2.1 w⟩ w
  refine ag.trans ?_
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun ζ _ => ?_
  by_cases z1 : ζ.1 = 1
  · have zb := mem_Zc_iff_continuous_cocycle.1 (mb ζ)
    obtain ⟨lb, hb, kb⟩ := IR.exists_extension_of_continuous_additive₂ oV zb.1 (fun u v => by simpa [z1] using zb.2 u v)
    have z : ((LinearMap.funLeft ℂ_[p] ℂ_[p] k' - 1) ^ m0) (b ζ) = 0 := funext fun y => (t1_tr hk (fun y => (eV.2 y).2) m0 lb (b ζ) (fun y _ => kb y) y y.2).symm.trans (congrFun (un lb hb) y)
    rw [add_comm, pow_add, End.mul_apply, z, map_zero]; rfl
  · obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (H ζ.1 (trivialOn_mem_finiteOrderCharacters h ζ).continuous z1 (fun y m => trivialCharacter_apply_eq_one_of_mem h ζ m) (b ζ) (by simpa using mb ζ))
    rw [pow_add, End.mul_apply, ← hs]
    exact (t1_tr hk (fun y => (eW.2 y).2) m0 0 _ (fun y w => by simp [trivialCharacter_apply_eq_one_of_mem h ζ w]) ⟨y, h.2.1 w⟩ w).symm.trans (by simp)
theorem mul_inv_mem_of_isUnipotentOnForms (h : IsOpenAbelianQuotient W V) (oV : IsOpen (V : Set Y.Q)) (cu : Continuous u) (eV : IsOpenInvariant u V) (eW : IsOpenInvariant u W) (tr : ∀ v ∈ V, u v * v⁻¹ ∈ W) (un : isUnipotentOnForms W u) {y : Y.Q} (yW : IsOpenInvariant (conj y) W) (d : u y * y⁻¹ ∈ V) : u y * y⁻¹ ∈ W := by
  by_contra nd
  obtain ⟨δ, hδ⟩ : ∃ δ : V, δ.1 = u y * y⁻¹ := ⟨⟨_, d⟩, rfl⟩
  obtain ⟨ζ, hζ⟩ := (card_characters_eq_relIndex_and_separate (p := p) h).2 δ (hδ ▸ nd)
  have nW := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  obtain ⟨-, z, zz, zb⟩ := t1_fd oV (trivialOn_mem_finiteOrderCharacters h ζ).continuous fun e => hζ (by rw [e]; rfl)
  obtain ⟨zc, za⟩ := mem_Zc_iff_continuous_cocycle.1 zz
  have k1 : ∀ w : V, w.1 ∈ W → ζ.1 w = 1 := fun w m => trivialCharacter_apply_eq_one_of_mem h ζ m
  obtain ⟨l, hl, kl⟩ := IR.exists_extension_of_continuous_additive₂ h.1 (f := fun w : W => z ⟨w, h.2.1 w.2⟩) (zc.comp (continuous_inclusion h.2.1)) (fun a b => (za ⟨a, h.2.1 a.2⟩ ⟨b, h.2.1 b.2⟩).trans (by rw [k1 _ a.2, one_mul]))
  have d1 : ζ.1 δ - 1 ≠ 0 := sub_ne_zero.2 hζ
  have l0 : l ≠ 0 := fun e => zb (Submodule.mem_span_singleton.2 ⟨z δ / (ζ.1 δ - 1), funext fun v => by
    have zW : ∀ w : V, w.1 ∈ W → z w = 0 := fun w m => (kl ⟨w, m⟩).symm.trans (congrFun e _)
    have c := za (δ * v) ⁅v⁻¹, δ⁻¹⁆
    rw [zW ⁅v⁻¹, δ⁻¹⁆ (commutator_le_of_isOpenAbelianQuotient h (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))), show δ * v * ⁅v⁻¹, δ⁻¹⁆ = v * δ by rw [commutatorElement_def]; group, za, za] at c
    show z δ / (ζ.1 δ - 1) * (ζ.1 v - 1) = z v
    field_simp
    linear_combination c⟩)
  let E : Submodule ℂ_[p] (Y.Q → ℂ_[p]) :=
    { carrier := {l | IsZeroExtendedHom W l ∧ ∀ (v : V) (w : Y.Q), w ∈ W → l (v * w * (v : Y.Q)⁻¹) = ζ.1 v * l w}
      add_mem' := fun a b => ⟨(formsOnSubgroup W).add_mem a.1 b.1, fun v w m => by simp only [Pi.add_apply, a.2 v w m, b.2 v w m, mul_add]⟩
      zero_mem' := ⟨(formsOnSubgroup W).zero_mem, by simp⟩
      smul_mem' := fun r _ a => ⟨(formsOnSubgroup W).smul_mem r a.1, fun v w m => by simp only [Pi.smul_apply, smul_eq_mul, a.2 v w m]; ring⟩ }
  have lE : l ∈ E := ⟨hl, fun v w m => by
    have c := nW.conj_mem ⟨w, h.2.1 m⟩ m v
    have h1 := za v v⁻¹
    rw [mul_inv_cancel, twistedCocycle_one za] at h1
    refine (kl ⟨_, c⟩).trans (.trans ?_ (congrArg _ (kl ⟨w, m⟩).symm))
    show z (v * ⟨w, h.2.1 m⟩ * v⁻¹) = _
    rw [za, za, map_mul, k1 ⟨w, h.2.1 m⟩ m]
    linear_combination (-1 : ℂ_[p]) * h1⟩
  have sE : ∀ l ∈ E, pb u l ∈ E := fun l a => ⟨t1_st cu eW l a.1, fun v w m => by
    show l (u (v * w * (v : Y.Q)⁻¹)) = ζ.1 v * l (u w)
    have q : ζ.1 ⟨u v, (eV.2 v).2 v.2⟩ = ζ.1 v := by rw [← inv_mul_cancel_right (⟨u v, (eV.2 v).2 v.2⟩ : V) v, map_mul, k1 _ (tr v v.2), one_mul]
    rw [map_mul, map_mul, map_inv, ← q]
    exact a.2 ⟨u v, _⟩ _ ((eW.2 w).2 m)⟩
  obtain ⟨m, un'⟩ := id un
  obtain ⟨l1, a1, n1, f1⟩ := exists_fixed_ne_zero_of_unipotent (pb u) E sE m l lE l0 (un' l hl)
  have cy : Continuous (conj y) := show Continuous fun z => y * z * y⁻¹ by fun_prop
  have a2 : IsZeroExtendedHom W (pb (conj y) l1) := C.isForm_comp_of_isOpenInvariant a1.1 cy yW
  have n2 : pb (conj y) l1 ≠ 0 := fun e => n1 (funext fun x => by simpa [mul_assoc] using congrFun e (y⁻¹ * x * y))
  refine hζ (inv_eq_one.1 (t1_ev un a2 n2 (funext fun w => ?_)))
  show l1 (y * u w * y⁻¹) = (ζ.1 δ)⁻¹ * l1 (y * w * y⁻¹)
  by_cases m : w ∈ W
  · have e1 : l1 (u (y * w * y⁻¹)) = l1 (y * w * y⁻¹) := congrFun f1 _
    rw [← e1, show u (y * w * y⁻¹) = δ * (y * u w * y⁻¹) * (δ : Y.Q)⁻¹ by rw [hδ, map_mul, map_mul, map_inv]; group, a1.2 δ (y * u w * y⁻¹) ((yW.2 _).2 ((eW.2 w).2 m)), inv_mul_cancel_left₀ ((Group.isUnit δ).map ζ.1).ne_zero]
  · rw [a1.1.2.1 (y * u w * y⁻¹) (mt (yW.2 _).1 (mt (eW.2 w).1 m)), a1.1.2.1 (y * w * y⁻¹) (mt (yW.2 _).1 m), mul_zero]
variable {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {a b : MulAut Y.Q}
theorem t1_cc (y : Y.Q) : Continuous (conj y) := show Continuous fun z => y * z * y⁻¹ by fun_prop
theorem t1_mk (e : IsOpenInvariant a V) : V.map a.toMonoidHom = V := Subgroup.ext fun y => ⟨fun ⟨z, m, o⟩ => o ▸ (e.2 z).2 m, fun m => ⟨a⁻¹ y, (e.inv.2 y).2 m, a.apply_symm_apply y⟩⟩
theorem preserves_of_map_eq (o : IsOpen (V : Set Y.Q)) (e : V.map a.toMonoidHom = V) : IsOpenInvariant a V := ⟨o, fun y => ⟨fun m => let ⟨z, n, w⟩ := e.ge m; (show z = y from a.injective w) ▸ n, fun m => e.le ⟨y, m, rfl⟩⟩⟩
theorem preservesSubgroupFamily_mul (c : Continuous b) (s : PreservesSubgroupFamily X a) (t : PreservesSubgroupFamily X b) : PreservesSubgroupFamily X (a * b) := fun U o y m => by
  have o' : IsOpen (U.map b.toMonoidHom : Set Y.Q) := by
    convert o.preimage (C.continuous_inv_mulAut_of_t2 c) using 1
    exact Set.ext fun y => ⟨fun ⟨z, m, w⟩ => by rw [← w]; simpa using m, fun m => ⟨b⁻¹ y, m, b.apply_symm_apply y⟩⟩
  have := s _ o' _ (t U o y m)
  rwa [Subgroup.map_map] at this
theorem preservesSubgroupFamily_pow (c : Continuous a) (s : PreservesSubgroupFamily X a) (n : ℕ) : PreservesSubgroupFamily X (a ^ n) := by
  induction n with
  | zero => exact fun U _ y m => (congrArg X U.map_id).ge m
  | succ n i => exact pow_succ a n ▸ preservesSubgroupFamily_mul c i s
theorem preserves_conj_of_mem (o : IsOpen (O : Set Y.Q)) {q : Y.Q} (m : q ∈ O) : IsOpenInvariant (conj q) O := ⟨o, fun y => ⟨fun b => by simpa [mul_assoc] using O.mul_mem (O.mul_mem (inv_mem m) b) m, fun b => mul_mem (mul_mem m b) (inv_mem m)⟩⟩
theorem t1_ab (i : ℕ) : ⁅FrattiniTowerStep X O i, FrattiniTowerStep X O i⁆ ≤ FrattiniTowerStep X O (i + 1) := Subgroup.commutator_le.2 fun x m y n => by
  refine (Function.iterate_succ_apply' _ i O).ge (Subgroup.subset_closure ⟨(⁅(⟨x, m⟩ : FrattiniTowerStep X O i), ⟨y, n⟩⁆ : FrattiniTowerStep X O i).2, fun f h _ => ?_⟩)
  obtain ⟨g, e⟩ := C.exists_monoidHom_eq_form (U := FrattiniTowerStep X O i) h
  exact (e ⁅(⟨x, m⟩ : FrattiniTowerStep X O i), ⟨y, n⟩⁆).trans (congrArg Multiplicative.toAdd ((map_commutatorElement g _ _).trans (commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _))))
theorem t1_of (rt : UnipotentRoots) (vp : VirtuallyUnipotentPower) (t0 : T0) : T1 := by
  intro p _ Y X O k tw o ck vu ks xp
  obtain ⟨T, -⟩ := t0 p Y X O tw o
  obtain ⟨n1, h1, vp⟩ := vp p Y k ck vu
  obtain ⟨n2, h2, -, -, k2, -⟩ := xp O o
  obtain ⟨N, cr, le⟩ := C.exists_Cr_subset_of_isOpen Y o O.one_mem
  obtain ⟨n3, h3, g3⟩ := vu k (Subgroup.mem_zpowers k) N cr
  obtain ⟨n, n0, ⟨j1, e1⟩, eO, uN⟩ : ∃ n ≠ 0, (∃ j : ℕ, k ^ n = (k ^ n1) ^ j) ∧ IsOpenInvariant (k ^ n) O ∧ isUnipotentOnForms N (k ^ n) := ⟨n1 * n2 * n3, mul_ne_zero (mul_ne_zero h1 h2) h3, ⟨n2 * n3, by rw [mul_assoc, pow_mul]⟩,
    by rw [mul_comm n1, mul_assoc, pow_mul]; exact (preserves_of_trivialOnQuotient o k2).pow _, by rw [mul_comm, pow_mul]; exact isUnipotentOnForms_pow (isUnipotentOnForms_iff_exists_log.2 g3) _⟩
  have cn := C.continuous_coe_pow ck n
  have ab : ∀ i, VirtuallySolubleAction.IsOpenAbelianQuotient (FrattiniTowerStep X O (i + 1)) (FrattiniTowerStep X O i) := fun i => ⟨(T _).1, (T i).2.2.1, t1_ab i⟩
  have lo : ∀ i, FrattiniTowerStep X O i ≤ O := fun i => i.rec le_rfl fun i h => (T i).2.2.1.trans h
  have cu : ∀ q : Y.Q, Continuous ⇑(k ^ n * conj q : MulAut Y.Q) := fun q => cn.comp (t1_cc q)
  have kc : ∀ q ∈ O, ∀ i, IsOpenInvariant (conj q) (FrattiniTowerStep X O i) := fun q m i => preserves_of_map_eq (T i).1 ((T i).2.2.2 _ (t1_cc q) (tw.2 _ ⟨q, rfl⟩) (t1_mk (preserves_conj_of_mem o m)))
  have ke : ∀ q ∈ O, ∀ i, IsOpenInvariant (k ^ n * conj q) (FrattiniTowerStep X O i) := fun q m i => (preserves_of_map_eq (T i).1 ((T i).2.2.2 _ cn (preservesSubgroupFamily_pow ck ks n) (t1_mk eO))).mul (kc q m i)
  have st : ∀ q ∈ O, ∀ i, isUnipotentOnForms (FrattiniTowerStep X O i) (k ^ n * conj q) → Kb (FrattiniTowerStep X O i) (k ^ n * conj q) (X (FrattiniTowerStep X O i)) ∧ ∃ s ∈ FrattiniTowerStep X O i, isUnipotentOnForms (FrattiniTowerStep X O (i + 1)) (k ^ n * conj (q * s)) := fun q m i un => by
    have oV := (T i).1
    obtain ⟨n', h', r', t', k', R'⟩ := xp _ oV
    obtain ⟨M, M0, e, c, mc, hM⟩ := t1_P oV ck n q h'
    have kb := trivialOnQuotient_of_unipotent_of_pow M0 (tw.1 _ oV).1 (cu q) (ke q m i) un (trivialOnQuotient_pow k' e) mc hM
    obtain ⟨L, lg⟩ := isUnipotentOnForms_iff_exists_log.1 un
    obtain ⟨r, t, R⟩ := rt p Y _ _ _ L oV (tw.1 _ oV).1 kb lg (vp _ (Subgroup.mul_mem_sup (e1 ▸ Subgroup.npow_mem_zpowers _ j1) ⟨q, rfl⟩))
    obtain ⟨s, hs⟩ := t1_one oV (tw.1 _ oV).1 kb k' M0 mc hM R R'
    have ms := mul_mem m (lo i s⁻¹.2)
    have es : k ^ n * conj (q * s⁻¹.1) = k ^ n * conj q * conj s⁻¹.1 := by rw [map_mul, mul_assoc]
    exact ⟨kb, _, s⁻¹.2, t1_sh (k' := fun y => ⟨_, ((ke _ ms i).2 y).2 y.2⟩) (r := r) (ab i) oV (cu _) (ke _ ms i) (ke _ ms _) (es ▸ isUnipotentOnForms_mul_conj (cu q) (ke q m i) s⁻¹.2 un) (fun _ => rfl)
      fun ζ c z w => twisted_lift_unipotent_on_cocycles oV kb R hs c z (fun y a => w ((T i).2.1 a)) fun y => DFunLike.congr_fun es _⟩
  choose! s s1 s2 using fun i q (h : q ∈ O ∧ isUnipotentOnForms (FrattiniTowerStep X O i) (k ^ n * conj q)) => (st q h.1 i h.2).2
  let q : ℕ → Y.Q := fun i => i.rec 1 fun i x => x * s i x
  have hq : ∀ i, q i ∈ O ∧ isUnipotentOnForms (FrattiniTowerStep X O i) (k ^ n * conj (q i)) := fun i => i.rec ⟨O.one_mem, by
    show isUnipotentOnForms O (k ^ n * conj 1)
    rw [map_one, mul_one]; exact t1_up cn eO (C.Ke_of_Cr cr cn) le uN⟩ fun i h => ⟨mul_mem h.1 (lo i (s1 i _ h)), s2 i _ h⟩
  have cl : ∀ i, IsClosed {x | (q i)⁻¹ * x ∈ FrattiniTowerStep X O i} := fun i => ((FrattiniTowerStep X O i).isClosed_of_isOpen (T i).1).preimage (continuous_const_mul _)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun i => {x | (q i)⁻¹ * x ∈ FrattiniTowerStep X O i}) (fun i x m => by
    have := mul_mem (s1 i _ (hq i)) ((T i).2.2.1 (show (q i * s i (q i))⁻¹ * x ∈ _ from m))
    simpa [mul_assoc] using this) (fun i => ⟨q i, by simp⟩) (cl 0).isCompact cl
  replace hx : ∀ i, (q i)⁻¹ * x ∈ FrattiniTowerStep X O i := Set.mem_iInter.1 hx
  have xO : x ∈ O := by simpa using mul_mem (hq 0).1 (lo 0 (hx 0))
  have ux : ∀ i, isUnipotentOnForms (FrattiniTowerStep X O i) (k ^ n * conj x) := fun i => by
    have := isUnipotentOnForms_mul_conj (cu _) (ke _ (hq i).1 i) (hx i) (hq i).2
    rwa [mul_assoc, ← map_mul, mul_inv_cancel_left] at this
  refine ⟨n, n0, x, xO, ?_⟩
  rintro _ rfl
  refine ⟨⟨cu x, fun y => ⟨(ke x xO 0).2 y, fun m => Subgroup.mem_iInf.2 fun i => ?_⟩⟩, fun i => isUnipotentOnForms_iff_exists_log.1 (ux i)⟩
  induction i with
  | zero => exact mul_mem (((ke x xO 0).2 y).2 m) (inv_mem m)
  | succ i h => exact mul_inv_mem_of_isUnipotentOnForms (ab i) (T i).1 (cu x) (ke x xO i) (ke x xO _) (fun v a => (T i).2.1 (((st x xO i (ux i)).1.2 v).2 a)) (ux _) (kc y m _) h
end ProPGrothendieck.SO.U
