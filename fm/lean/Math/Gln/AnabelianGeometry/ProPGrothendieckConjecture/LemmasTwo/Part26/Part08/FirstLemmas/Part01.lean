import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative Topology
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {F : Type} [Field F] [Algebra (Qb p) F] {u : F}
def truncatedSeriesOperator (c : Qb p) (N : ℕ) (θ : Module.End (Qb p) F) (a : F) : F := ∑ n ∈ Finset.range N, ((c - 1) ^ n / n.factorial) • (descPochhammer ℤ n).aeval θ a
theorem rel_truncatedSeriesOperator (R : F → F → Prop) (c : Qb p) (N : ℕ) (θ : Module.End (Qb p) F) (r1 : ∀ (c : Qb p) a b, R a b → R (c • a) (c • b)) (r2 : ∀ a b a' b', R a b → R a' b' → R (a + a') (b + b'))
    (r3 : ∀ a b, R a b → R (θ a) (θ b)) {a b} (h : R a b) : R (truncatedSeriesOperator c N θ a) (truncatedSeriesOperator c N θ b) := by
  have k (n : ℕ) : R ((θ ^ n) a) ((θ ^ n) b) := by
    induction n with
    | zero => exact h
    | succ n i => rw [pow_succ']; exact r3 _ _ i
  have q (f : Polynomial ℤ) : R (f.aeval θ a) (f.aeval θ b) := by
    induction f using Polynomial.induction_on' with
    | add f g i j => rw [map_add]; exact r2 _ _ _ _ i j
    | monomial n z => simpa [Polynomial.aeval_monomial, Int.cast_smul_eq_zsmul] using r1 z _ _ (k n)
  unfold truncatedSeriesOperator
  induction N with
  | zero => simpa using r1 0 _ _ h
  | succ N i => rw [Finset.sum_range_succ, Finset.sum_range_succ]; exact r2 _ _ _ _ i (r1 _ _ _ (q _))
theorem rg_smul₂ (c : Qb p) {a : F} (h : HasNoPoleOverDisc p u a) : HasNoPoleOverDisc p u (c • a) := fun V d pl n l => by
  rw [Algebra.smul_def]; exact mul_mem (algebraMap_const_mem_place pl c) (h V d pl n l)
theorem discFieldCondition_of_le {L L' : IntermediateField (Qb p) F} (h : DiscFieldCondition u L) (le : L' ≤ L) : DiscFieldCondition u L' := fun w w' a b ε e =>
  let ⟨δ, d, k⟩ := h w w' a b ε e; ⟨δ, d, fun x m => k x ⟨le m.1, m.2⟩⟩
end
variable {X : Fr p} {ζ : ℕ → Qb p} {O : OpenSubgroup X.P} {τ : O.toSubgroup →* Multiplicative ℤ_[p]} {w : AbsoluteValue X.T.KK ℝ}
theorem tower_action_mul_apply (d d' : X.P) (z : X.T.KK) : X.T.af (d * d') z = X.T.af d (X.T.af d' z) := by rw [map_mul]; rfl
theorem tower_fixedField_antitone₂ {V W : Subgroup X.P} (h : V ≤ W) : fx (Qb p) X.T.af W ≤ fx (Qb p) X.T.af V := fun z m => (tower_mem_fixedField_iff X.T _ z).2 fun d o => (tower_mem_fixedField_iff X.T _ z).1 m d (h o)
theorem abs_truncatedSeriesOperator_sub_action_le (sm : InertiaFieldSmooth) (dp : LastStepIsDerivationSeries) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {y ξ} (g : LiesOverDiscBoundary p w y) (l : F.IsLeadApproximation X.T w X.D ζ τ ξ (w ξ)) :
    ∀ᶠ k in atTop, (∃ s : O.toSubgroup, s.1 ∈ X.TowerInertiaSet w ∧ (τ s).toAdd = p ^ k) ∧ ∀ ε > 0, ∀ᶠ N in atTop, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ω ∈ fx (Qb p) X.T.af O, ∀ θ : Module.End (Qb p) X.T.KK,
      F.IsLeadApproximation X.T w X.D ζ τ ω (γ * w ω) → (∀ a, θ a = p ^ (k + 1) * X.D a / ω) → ∀ a, (∀ d : O.toSubgroup, d.1 ∈ X.TowerInertiaSet w → d ∈ CurveTowers.X.E.LevelSubgroupAt τ (k + 1) → X.T.af d a = a) →
        ∀ s : O.toSubgroup, s.1 ∈ X.TowerInertiaSet w → (τ s).toAdd = p ^ k → w (truncatedSeriesOperator (ζ 1) N θ a - X.T.af s a) ≤ ε * w a := by
  obtain ⟨Y, ι, c, i, m, h⟩ := exists_local_inertia_pullbackTower O sm z g
  have gl {ω r} := leafData_pullbackTower (ξ := ω) (r := r) (V := ⊤) (e := τ) (e' := (τ.comp ι).comp (⊤ : Subgroup _).subtype) (fun d => ⟨(ι d).2, rfl⟩) h isOpen_univ
  obtain ⟨j, f, cf, su, e⟩ := exists_surjective_pow_eq_of_form_ne_zero h (gl l)
  obtain ⟨T, hT⟩ := su (ofAdd 1)
  have q (d) : (τ (ι d)).toAdd = p ^ j * (f d).toAdd := by
    rw [show τ (ι d) = f d ^ p ^ j from (DFunLike.congr_fun e d).symm, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
  have p0 : (p : X.T.KK) ≠ 0 := w.pos_iff.1 (val_prime_pos_and_lt_one g.1).1
  nth_rw 2 [← map_add_atTop_eq_nat j]
  rw [eventually_map]
  refine (val_descPochhammer_sum_sub_action_le h dp f T cf hT).mono fun k b => ?_
  have t1 : (τ (ι (T ^ p ^ k))).toAdd = p ^ (k + j) := by rw [q, map_pow, hT, toAdd_pow, nsmul_eq_mul, toAdd_ofAdd]; push_cast; ring
  refine ⟨⟨_, (m _).2 ⟨_, rfl⟩, t1⟩, fun ε ε0 => (b ε ε0).mono fun N ⟨γ, γ0, b⟩ => ((eventually_le_nhds γ0).filter_mono nhdsWithin_le_nhds).mono fun γ' le ω o θ l t a fa s s1 s2 => ?_⟩
  have := b (ω / p ^ j) ((CurveTowers.T.L.section12_lemma19 _ _ _).2 fun d _ => ?_) θ (leafData_mono (leafData_div_prime_pow h (cf.comp continuous_subtype_val) j (ξ := ω) (r := γ' * w ω) ?_) ?_) (fun a => ?_) a ((CurveTowers.T.L.section12_lemma19 _ _ _).2 fun d o => ?_)
  · have k : X.T.af s a = X.T.af (ι (T ^ p ^ k)) a := by
      rw [← mul_inv_cancel_left (ι (T ^ p ^ k)) s, Subgroup.coe_mul, tower_action_mul_apply, fa _ ((m _).2 (mul_mem (inv_mem ⟨_, rfl⟩) ((m _).1 s1)))]
      exact mem_level_of_map_eq_one τ (toAdd.injective (by rw [map_mul, map_inv, toAdd_mul, toAdd_inv, t1, s2]; simp))
    rw [k]
    exact this
  · exact (tower_mem_fixedField_iff X.T _ _).1 (div_mem o (pow_mem (_root_.natCast_mem _ p) j)) _ (ι d).2
  · have := gl l
    rw [← e] at this
    exact this
  · rw [map_div₀, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right le (by positivity)
  · rw [t, div_div_eq_mul_div]; ring
  · refine fa _ ((m _).2 ⟨d, rfl⟩) ((mem_lv_iff_pow_dvd_toAdd τ).2 ?_)
    rw [q, add_right_comm, pow_add, mul_comm]
    exact mul_dvd_mul_left _ ((mem_lv_iff_pow_dvd_toAdd f).1 o)
theorem exists_finite_gs_orbit_representatives (h4 : H4) (sm : InertiaFieldSmooth) {u} (m : u ∈ fx (Qb p) X.T.af O) (t : Transcendental (Qb p) u) :
    ∃ S : Set (AbsoluteValue X.T.KK ℝ), S.Finite ∧ (∀ w ∈ S, LiesOverDiscBoundary p w u) ∧ ∀ w, LiesOverDiscBoundary p w u → ∃ w' ∈ S, ∃ o : O.toSubgroup, ∀ a, w a = w' (X.T.af o a) := by
  obtain ⟨S, s1, s2⟩ := exists_finset_liesOverDiscBoundary_eqOn h4 t (T.B.isAlgebraic_adjoin_branchedGaloisCover X.T t) m (fg_fixedField_openSubgroup X O)
  have : Finite (X.P ⧸ O.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ O.isOpen
  refine ⟨Set.range (fun x : S × (X.P ⧸ O.toSubgroup) => comapRingAut x.1.1 (X.T.af x.2.out)) ∩ {w | LiesOverDiscBoundary p w u}, (Set.finite_range _).inter_of_left _, fun w o => o.2, fun w g => ?_⟩
  obtain ⟨v, v1, v2⟩ := s2 w g
  obtain ⟨-, -, -, -, -, k, -⟩ := sm p X v u (s1 v v1)
  obtain ⟨d, hd⟩ := k w (fun a o => v2 a (tower_fixedField_top_le X.T _ o)) g.1
  obtain ⟨o, e⟩ := QuotientGroup.mk_out_eq_mul O.toSubgroup d
  have q : comapRingAut v (X.T.af (d : X.P ⧸ O.toSubgroup).out) = comapRingAut w (X.T.af o) := by
    ext a; rw [comapRingAut_apply, comapRingAut_apply, e, tower_action_mul_apply, hd]
  refine ⟨_, ⟨⟨(⟨v, v1⟩, d), q⟩, liesOverDiscBoundary_comapRingAut (X.T.lin.1 _) (by rwa [(tower_mem_fixedField_iff X.T _ _).1 m _ o.2])⟩, o⁻¹, fun a => ?_⟩
  rw [comapRingAut_apply, ← tower_action_mul_apply]; simp
theorem denominators_key (sm : InertiaFieldSmooth) {E : O.toSubgroup → ℤ_[p]} {k} (ad : ∀ a ∈ CurveTowers.X.E.LevelSubgroupAt τ k, ∀ b ∈ CurveTowers.X.E.LevelSubgroupAt τ k, E (a * b) = E a + E b)
    (h : ∀ w y (d : O.toSubgroup), LiesOverDiscBoundary p w y → d.1 ∈ X.TowerInertiaSet w → τ d = 1 → (p : ℤ_[p]) ∣ E d) {y} (g : LiesOverDiscBoundary p w y) {s s' d : O.toSubgroup} (s1 : s'.1 ∈ X.TowerInertiaSet w) (s2 : τ s' = τ s)
    (d1 : d.1 ∈ X.TowerInertiaSet w) (d2 : d ∈ CurveTowers.X.E.LevelSubgroupAt τ k) (o) : (p : ℤ_[p]) ∣ E (s⁻¹ * (o⁻¹ * d * o) * s) - E (o⁻¹ * d * o) := by
  obtain ⟨I, e, -⟩ := sm p X w y g
  have m : (s'⁻¹ * d * s' * d⁻¹).1 ∈ X.TowerInertiaSet w := by
    rw [← e] at s1 d1 ⊢
    exact I.mul_mem (I.mul_mem (I.mul_mem (I.inv_mem s1) d1) s1) (I.inv_mem d1)
  have t : τ (o⁻¹ * (s'⁻¹ * d * s' * d⁻¹) * o) = 1 := by rw [character_inv_mul_mul_eq, map_mul, character_inv_mul_mul_eq, map_inv, mul_inv_cancel]
  have := h (comapRingAut w (X.T.af o)) (X.T.af o⁻¹ y) _ (liesOverDiscBoundary_comapRingAut (X.T.lin.1 _) (by rw [← tower_action_mul_apply]; simpa using g)) (fun a l => by
    rw [comapRingAut_apply, map_sub, ← tower_action_mul_apply, ← Subgroup.coe_mul, ← mul_assoc, mul_inv_cancel_left, Subgroup.coe_mul, tower_action_mul_apply]
    exact m _ l) t
  rwa [show s⁻¹ * (o⁻¹ * d * o) * s = (o⁻¹ * s'⁻¹ * o * s)⁻¹ * (o⁻¹ * (s'⁻¹ * d * s' * d⁻¹) * o * (o⁻¹ * d * o)) * (o⁻¹ * s'⁻¹ * o * s) by group,
    additive_on_subgroup_conj_eq₂ ad (mem_level_of_map_eq_one τ (by rw [map_mul, character_inv_mul_mul_eq, map_inv, s2, inv_mul_cancel])) (mul_mem (mem_level_of_map_eq_one τ t) (conj_mem_level₄ τ o d2)), ad _ (mem_level_of_map_eq_one τ t) _ (conj_mem_level₄ τ o d2), add_sub_cancel_right]
theorem unramifiedTowersVanish_of (h4 : H4) (nz : ZeroFreeDiscExists) (sm : InertiaFieldSmooth) (_ : F1) (h5 : H5) (dp : LastStepIsDerivationSeries) : UnramifiedTowersVanish := by
  intro p hp X ζ O τ z ct w₂ y₂ t e ξ g₂ l₂ ht nc hyp
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  obtain ⟨α, β, sf⟩ := X.sq.2 O p hp.out
  obtain ⟨U₁, o₁, f₁⟩ := frattini_exists_isOpen_le_ker_zmod_characters sf
  obtain ⟨u, uO, iw, -, tc, hS⟩ := nz p X ζ O τ z ct w₂ w₂ y₂ y₂ ξ ⟨U₁.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ o₁⟩ (Subgroup.map_subtype_le _) g₂ g₂ l₂
  replace hS := hS _ rfl
  have tr := transcendental_of_discValueCondition iw
  have fu (o : O.toSubgroup) : X.T.af o u = u := (tower_mem_fixedField_iff X.T _ _).1 uO _ o.2
  obtain ⟨S, fS, s1, s2⟩ := exists_finite_gs_orbit_representatives h4 sm uO tr
  have sg : ∀ w ∈ insert w₂ S, (∃ y, LiesOverDiscBoundary p w y) ∧ (w = w₂ ∨ w = w₂ ∨ LiesOverDiscBoundary p w u) := fun w m => m.elim (fun q => ⟨⟨y₂, q ▸ g₂⟩, .inl q⟩) fun q => ⟨⟨u, s1 w q⟩, .inr (.inr (s1 w q))⟩
  obtain ⟨ω₁, -, -, l₁, -⟩ := hS 1 one_pos
  refine prime_dvd_on_ker_of_dvd_second_difference X.odd nc (((eventually_all_finite (fS.insert w₂)).2 fun w m => abs_truncatedSeriesOperator_sub_action_le sm dp z (sg w m).1.choose_spec (by simpa using l₁ w (sg w m).2)).mono fun k hk s hs g hg => ?_)
  have ts : (τ s).toAdd = p ^ k := by rw [hs, map_pow, nc.1, toAdd_pow, nsmul_eq_mul, toAdd_ofAdd, mul_one, Nat.cast_pow]
  have si : s.1 ∈ X.TowerInertiaSet w₂ := by
    obtain ⟨I, q, -⟩ := sm p X w₂ y₂ g₂
    rw [← q] at ht ⊢
    exact hs ▸ I.pow_mem ht _
  obtain ⟨ce, ad, -⟩ := nc.2 (k + 1)
  have af : ∀ a ∈ CurveTowers.X.E.LevelSubgroupAt τ (k + 1), ∀ b ∈ CurveTowers.X.E.LevelSubgroupAt τ (k + 1), e (k + 1) (s⁻¹ * (a * b) * s) - e (k + 1) (a * b) = e (k + 1) (s⁻¹ * a * s) - e (k + 1) a + (e (k + 1) (s⁻¹ * b * s) - e (k + 1) b) := fun a m b n => by
    rw [show s⁻¹ * (a * b) * s = s⁻¹ * a * s * (s⁻¹ * b * s) by group, ad _ (conj_mem_level₄ τ s m) _ (conj_mem_level₄ τ s n), ad a m b n]; ring
  obtain ⟨U, oU, nU, iU, mU⟩ := exists_open_normal_pPower_index_of_conjugates_dvd τ ct (k + 1) (f := fun d => e (k + 1) (s⁻¹ * d * s) - e (k + 1) d) ((ce.comp (by fun_prop) fun d m => conj_mem_level₄ τ s m).sub ce) af
  let O' : OpenSubgroup X.P := ⟨U.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ oU⟩
  have le : O'.toSubgroup ≤ O := Subgroup.map_subtype_le _
  have mO (d : O.toSubgroup) : d.1 ∈ O'.toSubgroup ↔ d ∈ U := Subgroup.mem_map_iff_mem Subtype.val_injective
  have tc' := h5 p X O O' u uO le (by rw [show O'.toSubgroup.subgroupOf O = U from Subgroup.ext mO]; exact ⟨oU, nU, iU⟩) (discFieldCondition_of_le tc (tower_fixedField_antitone₂ (Subgroup.map_subtype_le _)))
    fun l c => discFieldCondition_of_le tc (tower_fixedField_antitone₂ (Subgroup.map_mono (f₁ l c)))
  have fa (a) : a ∈ fx (Qb p) X.T.af O' ↔ ∀ d ∈ U, X.T.af d.1 a = a := (tower_mem_fixedField_iff X.T _ _).trans ⟨fun h d m => h _ ((mO d).2 m), fun h d m => h ⟨d, le m⟩ ((mO _).1 m)⟩
  have bd (o : O.toSubgroup) : ∀ a ∈ Bd u (fx (Qb p) X.T.af O'), X.T.af o a ∈ Bd u (fx (Qb p) X.T.af O') := fun a m =>
    ⟨(fa _).2 fun d n => by rw [← tower_action_mul_apply, ← Subgroup.coe_mul, ← mul_inv_cancel_left o (d * o), ← mul_assoc o⁻¹, Subgroup.coe_mul, tower_action_mul_apply, (fa a).1 m.1 _ (nU.conj_mem' d n o)],
      hasNoPoleOverDisc_map_ringAut (X.T.lin.1 _) (fu o) m.2.1, fun w q => m.2.2 _ (liesOverDiscBoundary_comapRingAut (X.T.lin.1 o) (by rwa [fu]))⟩
  have fi : ∀ w ∈ insert w₂ S, ∀ a ∈ Bd u (fx (Qb p) X.T.af O'), ∀ d : O.toSubgroup, d.1 ∈ X.TowerInertiaSet w → d ∈ CurveTowers.X.E.LevelSubgroupAt τ (k + 1) → X.T.af d a = a := fun w m a n d d1 d2 =>
    let ⟨_, q1, q2⟩ := (hk w m).1
    (fa a).1 n.1 d ((mU d).2 ⟨d2, denominators_key sm ad (fun w y => hyp w y _) (sg w m).1.choose_spec q1 (toAdd.injective (q2.trans ts.symm)) d1 d2⟩)
  have cm : ∀ a ∈ Bd u (fx (Qb p) X.T.af O'), X.T.af s (X.T.af g a) = X.T.af g (X.T.af s a) := fun a m => by
    refine sub_eq_zero.1 (w₂.eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε ε0 => ?_) (w₂.nonneg _)))
    obtain ⟨δ, δ0, li⟩ := tc' (comapRingAut w₂ (X.T.af g)) w₂ (by
      obtain ⟨a, r, b, c, d, f⟩ := iw
      exact ⟨by rwa [comapRingAut_apply, fu], r, normalizedValueCondition_comapRingAut (X.T.lin.1 _) b, by rwa [comapRingAut_apply, fu], d, fun x => by rw [comapRingAut_apply, map_sub, fu, X.T.lin.1]; exact f x⟩) iw ε ε0
    have sm (c r : ℝ) (r0 : 0 < r) : ∀ᶠ η in 𝓝[>] (0 : ℝ), η * c ≤ r :=
      nhdsWithin_le_nhds ((continuous_mul_const c).continuousAt.eventually_le_const (by simpa))
    obtain ⟨η, ⟨⟨η1, η2⟩, η3⟩, η0⟩ := ((((sm 1 1 one_pos).and (sm (w₂ a) δ δ0)).and (sm (w₂ (X.T.af g a)) ε ε0)).and self_mem_nhdsWithin).exists
    obtain ⟨N, hN⟩ := ((eventually_all_finite (fS.insert w₂)).2 fun w m => (hk w m).2 η η0).exists
    obtain ⟨γ, hγ, γ0⟩ := (((eventually_all_finite (fS.insert w₂)).2 hN).and self_mem_nhdsWithin).exists
    obtain ⟨ω, ωO, rg, ld, -⟩ := hS γ γ0
    let θ : Module.End (Qb p) X.T.KK := (((p : X.T.KK) ^ (k + 1) / ω) • X.D).toLinearMap
    have hθ (a) : θ a = p ^ (k + 1) * X.D a / ω := div_mul_eq_mul_div _ _ _
    have es (w m a n) := hγ w m ω ωO θ (ld w (sg w m).2) hθ a (fi w m a n)
    have co (o : O.toSubgroup) (a) : X.T.af o (truncatedSeriesOperator (ζ 1) N θ a) = truncatedSeriesOperator (ζ 1) N θ (X.T.af o a) :=
      rel_truncatedSeriesOperator (fun a b => X.T.af o a = b) _ _ _ (fun c a b q => by rw [CurveTowers.F.fieldAction_smul, q]) (fun a b a' b' q q' => by rw [map_add, q, q'])
        (fun a b q => by rw [hθ, hθ, map_div₀, map_mul, map_pow, map_natCast, ← derivation_action_comm₂, q, (tower_mem_fixedField_iff X.T _ _).1 ωO _ o.2]) rfl
    have r1 : HasNoPoleOverDisc p u (truncatedSeriesOperator (ζ 1) N θ a) := rel_truncatedSeriesOperator (fun a _ => HasNoPoleOverDisc p u a) _ _ _ (fun c a _ q => rg_smul₂ c q) (fun a b a' b' q q' V c x y z => add_mem (q V c x y z) (q' V c x y z))
      (fun a b q V c x y z => by rw [hθ, mul_div_assoc]; exact mul_mem (pow_mem (natCast_mem V p) _) (rg a q V c x y z)) (b := a) m.2.1
    have := li (truncatedSeriesOperator (ζ 1) N θ a - X.T.af s a) ⟨sub_mem ((fa _).2 fun d n => by rw [co, (fa a).1 m.1 d n]) (bd s a m).1, fun V c x y z => sub_mem (r1 V c x y z) ((bd s a m).2.1 V c x y z),
      fun w q => (val_sub_le_max q.1 _ _).trans (max_le ?_ ((bd s a m).2.2 w q))⟩ ((es _ (.inl rfl) a m s si ts).trans η2)
    · rw [comapRingAut_apply, map_sub, co] at this
      rw [zero_add, ← sub_sub_sub_cancel_left _ _ (truncatedSeriesOperator (ζ 1) N θ (X.T.af g a))]
      exact (val_sub_le_max g₂.1 _ _).trans (max_le this ((es _ (.inl rfl) _ (bd g a m) s si ts).trans η3))
    · obtain ⟨v, v1, o, v2⟩ := s2 w q
      obtain ⟨r, q1, q2⟩ := (hk v (.inr v1)).1
      rw [v2, co, ← sub_add_cancel (truncatedSeriesOperator _ _ _ _) (X.T.af r (X.T.af o a))]
      exact ((s1 v v1).1.1 _ _).trans (max_le ((es v (.inr v1) _ (bd o a m) r q1 q2).trans ((mul_le_mul_of_nonneg_left ((bd o a m).2.2 v (s1 v v1)) (le_of_lt η0)).trans η1))
        ((bd r _ (bd o a m)).2.2 v (s1 v v1)))
  have cU : g⁻¹ * (s⁻¹ * g * s) ∈ U := (mO _).1 (CurveTowers.F.mem_of_forall_fixedField_act_eq X.T _ O'.isOpen _ fun x m => by
    obtain ⟨q, q1, q0, q2⟩ := exists_denominator_hasNoPoleOverDisc h4 tr (T.B.isAlgebraic_adjoin_branchedGaloisCover X.T tr) x
    have q3 := adjoin_simple_le_iff.2 uO q1
    have := cm _ ⟨mul_mem (tower_fixedField_antitone₂ le q3) m, q2⟩
    apply mul_left_cancel₀ q0
    rw [← (tower_mem_fixedField_iff X.T _ _).1 q3 _ (g⁻¹ * (s⁻¹ * g * s)).2, ← map_mul, (tower_mem_fixedField_iff X.T _ _).1 q3 _ (g⁻¹ * (s⁻¹ * g * s)).2, mul_assoc s⁻¹]
    simp only [Subgroup.coe_mul, tower_action_mul_apply]
    rw [← this, ← tower_action_mul_apply, ← tower_action_mul_apply, ← tower_action_mul_apply]
    simp)
  have := af g (mem_level_of_map_eq_one τ hg) _ ((mU _).1 cU).1
  rw [mul_inv_cancel_left] at this
  rw [this, add_sub_cancel_left]
  simpa only [inv_one, one_mul, mul_one] using ((mU _).1 cU).2 1
theorem unramifiedTowersVanish_imp : H4 → ZeroFreeDiscExists → InertiaFieldSmooth → F1 → H5 → LastStepIsDerivationSeries → UnramifiedTowersVanish := unramifiedTowersVanish_of
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
