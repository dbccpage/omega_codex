import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.OneLevel

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology PadicInt
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {H H' : Subgroup X.Au} {g s : X.Au} {e : X.Au → ℤ_[p]}
theorem toZModPow_eq_zero_iff_dvd {x : ℤ_[p]} {m : ℕ} : toZModPow m x = 0 ↔ (p : ℤ_[p]) ^ m ∣ x := by
  rw [← Ideal.mem_span_singleton, ← ker_toZModPow]; rfl
theorem exists_pow_dvd_imp_mem_nhds_zero {W : Set ℤ_[p]} (h : W ∈ 𝓝 0) : ∃ m, ∀ x, (p : ℤ_[p]) ^ m ∣ x → x ∈ W := by
  obtain ⟨ε, o, k⟩ := Metric.mem_nhds_iff.1 h
  obtain ⟨m, l⟩ := exists_pow_neg_lt p o
  exact ⟨m, fun x d => k (mem_ball_zero_iff.2 (((norm_le_pow_iff_mem_span_pow x m).2 (Ideal.mem_span_singleton.2 d)).trans_lt l))⟩
theorem tendsto_of_eventually_pow_dvd_sub {I : Type} {F : Filter I} {f : I → ℤ_[p]} {a} (h : ∀ m, ∀ᶠ i in F, (p : ℤ_[p]) ^ m ∣ f i - a) : Tendsto f F (𝓝 a) :=
  tendsto_sub_nhds_zero_iff.1 fun _ w => let ⟨m, k⟩ := exists_pow_dvd_imp_mem_nhds_zero w; (h m).mono fun _ => k _
theorem op_group_self (A : CurveWithCusps X) : A.IsCoveringGroup A.J := ⟨le_rfl, (l1_cs A).2, fun _ _ _ _ j _ => j⟩
theorem op_inf_of_op (h : A.IsCoveringGroup H) (k : A.IsCoveringGroup H') : A.IsCoveringGroup (H ⊓ H') := by
  obtain ⟨S, f, a⟩ := h.2.1
  obtain ⟨S', f', a'⟩ := k.2.1
  exact ⟨inf_le_left.trans h.1, ⟨S ∪ S', f.union f', fun s m => ⟨a s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) m), a' s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_right) m)⟩⟩,
    fun V v c s j e => ⟨h.2.2 V v c s j e, k.2.2 V v c s j e⟩⟩
theorem Hz_iff₂ : A.IsPadicClass p e ↔ (∀ s ∈ A.J, ∀ s' ∈ A.J, e (s * s') = e s + e s') ∧ (∀ s ∉ A.J, e s = 0) ∧ ∀ m, ∃ H, A.IsCoveringGroup H ∧ ∀ s ∈ H, (p : ℤ_[p]) ^ m ∣ e s :=
  ⟨fun h => ⟨h.1, h.2.1, fun m => (l1_op h m).imp fun _ a => ⟨a.1, fun s j => toZModPow_eq_zero_iff_dvd.1 (a.2 s j)⟩⟩,
    fun h => ⟨h.1, h.2.1, fun _ w => let ⟨m, k⟩ := exists_pow_dvd_imp_mem_nhds_zero w; (h.2.2 m).imp fun _ a => ⟨a.1, fun s j => k _ (a.2 s j)⟩⟩⟩
variable (A) in
def baM : Submodule ℤ_[p] (X.Au → ℤ_[p]) where
  carrier := {e | A.IsPadicClass p e}
  zero_mem' := Hz_iff₂.2 ⟨by simp, by simp, fun _ => ⟨_, op_group_self A, by simp⟩⟩
  add_mem' a b := Hz_iff₂.2 ⟨fun s j s' j' => by simp only [Pi.add_apply, a.1 s j s' j', b.1 s j s' j']; ring, fun s j => by simp [a.2.1 s j, b.2.1 s j], fun m =>
    let ⟨_, h, k⟩ := (Hz_iff₂.1 a).2.2 m; let ⟨_, h', k'⟩ := (Hz_iff₂.1 b).2.2 m; ⟨_, op_inf_of_op h h', fun s j => dvd_add (k s j.1) (k' s j.2)⟩⟩
  smul_mem' c _ a := Hz_iff₂.2 ⟨fun s j s' j' => by simp only [Pi.smul_apply, a.1 s j s' j', smul_add], fun s j => by simp [a.2.1 s j], fun m =>
    let ⟨_, h, k⟩ := (Hz_iff₂.1 a).2.2 m; ⟨_, h, fun s j => (k s j).mul_left c⟩⟩
theorem exists_eq_pow_smul_mem_classModule (h : e ∈ baM A) {m : ℕ} (d : ∀ s, (p : ℤ_[p]) ^ m ∣ e s) : ∃ y ∈ baM A, e = (p : ℤ_[p]) ^ m • y := by
  choose y hy using d
  have n : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  refine ⟨y, Hz_iff₂.2 ⟨fun s j s' j' => mul_left_cancel₀ n (by rw [mul_add, ← hy, ← hy, ← hy, h.1 s j s' j']), fun s j => mul_left_cancel₀ n (by rw [← hy, h.2.1 s j, mul_zero]), fun k =>
    ((Hz_iff₂.1 h).2.2 (m + k)).imp fun _ a => ⟨a.1, fun s j => ?_⟩⟩, funext hy⟩
  simpa only [hy, pow_add, mul_dvd_mul_iff_left n] using a.2 s j
theorem finite_classModule_of_eulerRank {r : ℕ} (h : A.HasEulerRank r) : Module.Finite ℤ_[p] (baM A) := by
  have f := Set.finite_of_ncard_ne_zero ((h p Fact.out 1 A ⟨op_group_self A, rfl⟩).trans_ne (NeZero.ne _))
  obtain ⟨T, l, f', q⟩ := (f.subset (t := (fun x => toZModPow 1 ∘ x) '' baM A) (by
    rintro _ ⟨x, a, rfl⟩
    exact ⟨fun s j s' j' => by simp [a.1 s j s' j'], fun s j => by simp [a.2.1 s j], fun W w => let ⟨H, b, b'⟩ := l1_op (A := A) a 1; ⟨H, b, fun s j => Set.mem_of_eq_of_mem (b' s j) w⟩⟩)).exists_subset_finite_image_eq le_rfl
  have st x (a : x ∈ baM A) k : ∃ n ∈ Submodule.span ℤ_[p] T, ∃ y ∈ baM A, x - n = (p : ℤ_[p]) ^ k • y := by
    induction k with
    | zero => exact ⟨0, zero_mem _, x, a, by simp⟩
    | succ k i =>
      obtain ⟨n, b, y, c, d⟩ := i
      obtain ⟨u, m, w⟩ := q.ge ⟨y, c, rfl⟩
      obtain ⟨z, c', d'⟩ := exists_eq_pow_smul_mem_classModule (m := 1) (sub_mem c (l m)) fun s => toZModPow_eq_zero_iff_dvd.1 (by rw [Pi.sub_apply, map_sub, sub_eq_zero]; exact (congrFun w s).symm)
      exact ⟨_, add_mem b (Submodule.smul_mem _ ((p : ℤ_[p]) ^ k) (Submodule.subset_span m)), z, c', by rw [← sub_sub, d, ← smul_sub, d', smul_smul, pow_add]⟩
  refine Module.Finite.iff_fg.2 (Submodule.fg_def.2 ⟨T, f', (Submodule.span_le.2 l).antisymm fun x a => ?_⟩)
  choose n b y _ d using st x a
  refine (Submodule.isCompact_of_fg (Submodule.fg_span f')).isClosed.mem_of_tendsto (b := atTop) (tendsto_pi_nhds.2 fun s => tendsto_of_eventually_pow_dvd_sub fun m => (eventually_ge_atTop m).mono fun k o => ?_) (.of_forall b)
  exact dvd_sub_comm.1 ((pow_dvd_pow _ o).trans ⟨_, congrFun (d k) s⟩)
theorem classModule_conj_mem_J_iff (h : A.NormalisesGroupAndCusps g) : g⁻¹ * s * g ∈ A.J ↔ s ∈ A.J := by rw [← h.1]; simp [mul_assoc]
theorem cj_mem_baM (h : A.NormalisesGroupAndCusps g) (a : e ∈ baM A) : cj ℤ_[p] g e ∈ baM A := by
  refine ⟨fun s j s' j' => Eq.trans (congrArg e (by simp [mul_assoc])) (a.1 _ ((classModule_conj_mem_J_iff h).2 j) _ ((classModule_conj_mem_J_iff h).2 j')), fun s j => a.2.1 _ (mt (classModule_conj_mem_J_iff h).1 j), fun W w => ?_⟩
  obtain ⟨H, ⟨o, ⟨S, f, u⟩, i⟩, k⟩ := a.2.2 W w
  refine ⟨H.comap (MulAut.conj g).symm.toMonoidHom, ⟨fun s j => (classModule_conj_mem_J_iff h).1 (o j), ⟨g '' S, f.image _, fun s m => u (g⁻¹ * s * g) (mem_Fx_iff_forall_apply_eq.2 fun x y => ?_)⟩,
    fun V v c s j q => i (g⁻¹ • V) (Pl_smul_valuationSubring v _) (by rwa [← h.2, smul_inv_smul]) (g⁻¹ * s * g) ((classModule_conj_mem_J_iff h).2 j) (by rw [mul_smul, smul_inv_smul, mul_smul, q])⟩, fun s j => k _ j⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 m (g x) (y.imp (Set.mem_image_of_mem _) fun ⟨a, b⟩ => ⟨_, b ▸ c_res_eq_apply_c g a⟩)]
  exact g.symm_apply_apply x
theorem Nm_of_mem_J (j : s ∈ A.J) : A.NormalisesGroupAndCusps s := ⟨fun _ => (mul_mem_cancel_right (inv_mem j)).trans (mul_mem_cancel_left j), fun V => ⟨fun c => by simpa using (A.st _ c).2 _ (inv_mem j), fun c => (A.st V c).2 s j⟩⟩
theorem conjAction_eq_self_of_mem_classModule (j : s ∈ A.J) (a : e ∈ baM A) : cj ℤ_[p] s e = e := funext fun u => by
  by_cases m : u ∈ A.J
  · have := a.1 s j _ ((classModule_conj_mem_J_iff (Nm_of_mem_J j)).2 m)
    rw [← mul_assoc, mul_inv_cancel_left, a.1 u m s j, add_comm] at this
    exact (add_left_cancel this).symm
  · exact (a.2.1 _ (mt (classModule_conj_mem_J_iff (Nm_of_mem_J j)).1 m)).trans (a.2.1 u m).symm
variable (A) in
def classModuleNormalizer : Subgroup X.Au where
  carrier := {g | A.NormalisesGroupAndCusps g}
  one_mem' := Nm_of_mem_J (one_mem _)
  mul_mem' {a b} h k := ⟨fun s => by rw [← k.1 s, ← h.1 (b * s * b⁻¹)]; simp [mul_assoc], fun V => by rw [mul_smul, h.2, k.2]⟩
  inv_mem' h := ⟨fun s => by rw [inv_inv, classModule_conj_mem_J_iff h], fun V => by rw [← h.2, smul_inv_smul]⟩
variable (A) in
def baR : classModuleNormalizer A →* Module.End ℤ_[p] (baM A) where
  toFun g := (LinearMap.funLeft ℤ_[p] ℤ_[p] fun s => g.1⁻¹ * s * g.1).restrict fun _ => cj_mem_baM g.2
  map_one' := LinearMap.ext fun e => Subtype.ext (funext fun s => congrArg e.1 (by simp))
  map_mul' a b := LinearMap.ext fun e => Subtype.ext (funext fun s => congrArg e.1 (by simp [mul_assoc]))
theorem classModule_action_eq_one_iff (g : classModuleNormalizer A) : baR A g = 1 ↔ ∀ e, A.IsPadicClass p e → cj ℤ_[p] g e = e :=
  ⟨fun h e a => congrArg Subtype.val (LinearMap.congr_fun h ⟨e, a⟩), fun h => LinearMap.ext fun e => Subtype.ext (h e e.2)⟩
theorem exists_class_with_residue_one (eu : EulerRankExistsUnique) (hp : p ≠ 2) {V} (c : V ∈ A.C) (c4 : A.C4) : ∃ l, A.IsPadicClass p l ∧ ∃ s ∈ A.J, s • V = V ∧ l s = 1 := by
  let A₀ : CurveWithCusps X := ⟨A.J, {W ∈ A.C | ¬ ∃ s ∈ A.J, s • V = W}, A.lv, fun W w => ⟨(A.st W w.1).1, fun s j => ⟨(A.st W w.1).2 s j, fun ⟨u, k, q⟩ => w.2 ⟨_, mul_mem (inv_mem j) k, by rw [mul_smul, q, inv_smul_smul]⟩⟩⟩,
    A.fin.imp fun _ a => ⟨a.1, fun W w => a.2 W w.1⟩⟩
  obtain ⟨W, w⟩ := c4
  refine ((eu p X hp A₀ ?_).2 A V rfl (fun a => a.2 ⟨1, one_mem _, one_smul _ _⟩) fun U => ⟨fun a => (em _).symm.imp_left fun b => ⟨a, b⟩, fun a => a.elim (·.1) fun ⟨s, j, q⟩ => q ▸ (A.st V c).2 s j⟩).2 p
  by_contra n
  choose s j q using fun i => not_not.1 fun a => n ⟨W i, (w i).1, a⟩
  exact absurd ((w 0).2 1 _ (mul_mem (j 1) (inv_mem (j 0))) (by rw [mul_smul, ← q 0, inv_smul_smul, q])) (by decide)
theorem Nr_baR_sub_eq_pow_smul (l1 : L1) (hp : p ≠ 2) {t V ρ b} (sh : A.IsDiscSheet₂ t V ρ b) (e : baM A) (m : ℕ) : HyperbolicCurves.HoldsNearIdentity₃ X fun g => ∀ h, ∃ y, baR A ⟨g, h⟩ e - e = (p : ℤ_[p]) ^ m • y := by
  obtain ⟨c, -, -, h⟩ := ((l1 p X hp A t V ρ b sh).2 p X.ζ e X.ep e.2).1
  obtain ⟨y, f, q, o, k, -⟩ := h m
  have y0 : y ≠ 0 := fun z => by
    rw [z, zero_pow (NeZero.ne _), eq_comm, mul_eq_zero_iff_left (pow_ne_zero _ fun z : t = 0 => sh.1 (z ▸ isAlgebraic_zero))] at q
    simp [q, place_ev_zero sh.2.2.2.1.2.1.1.1] at o
  refine ⟨{y, X.c (X.ζ m)}, by simp, fun g a h => ?_⟩
  obtain ⟨z, u, w⟩ := exists_eq_pow_smul_mem_classModule (baR A ⟨g, h⟩ e - e).2 (m := m) fun s => by
    show _ ∣ e.1 (g⁻¹ * s * g) - e.1 s
    by_cases j : s ∈ A.J
    · have := k _ ((classModule_conj_mem_J_iff h).2 j)
      have a' := mem_Fx_iff_forall_apply_eq.1 (inv_mem a)
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 a y (by simp), k s j, map_mul, map_pow, a' y (by simp), a' _ (by simp), mul_left_inj' y0, ← map_pow, ← map_pow] at this
      rw [← toZModPow_eq_zero_iff_dvd, map_sub, sub_eq_zero]
      exact ((compatibleRoot_pow_eq_pow_iff_natCast_eq X.ep m).1 (X.c.injective this)).symm
    · simp [e.2.2.1 s j, e.2.2.1 _ (mt (classModule_conj_mem_J_iff h).1 j)]
  exact ⟨⟨z, u⟩, Subtype.ext w⟩
theorem exists_Sp0_linearIndependent [Module.Finite ℤ_[p] (baM A)] (V) : ∃ (k : ℕ) (e : Fin k → _), SpansClassesAtPlace A V e ∧ LinearIndependent ℤ_[p] e := by
  obtain ⟨M, m⟩ : ∃ M : Submodule ℤ_[p] (X.Au → ℤ_[p]), ∀ x, A.IsPadicClass p x ∧ A.Z0 V x ↔ x ∈ M :=
    ⟨baM A ⊓ ⟨⟨⟨{x | A.Z0 V x}, fun a b s j q => by simp [a s j q, b s j q]⟩, fun _ _ _ => rfl⟩, fun _ _ a s j q => by simp [a s j q]⟩, fun _ => Iff.rfl⟩
  have : Module.Finite ℤ_[p] M := .of_injective (Submodule.inclusion (p' := baM A) fun x a => ((m x).2 a).1) (Submodule.inclusion_injective _)
  let β := Module.finBasis ℤ_[p] M
  refine ⟨_, M.subtype ∘ β, fun x => ?_, β.linearIndependent.map' _ M.ker_subtype⟩
  rw [Set.range_comp, ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top, m]
theorem chi_eq_one_of_conjAction_eq (l1 : L1) (l2 : L2) (hp : p ≠ 2) {t V ρ b} (sh : A.IsDiscSheet₂ t V ρ b) (hl : A.IsPadicClass p e) (n : ¬ A.Z0 V e) (a1 : A.NormalisesGroupAndCusps g) (a2 : g • V = V) (a3 : g t = t) (z : cj ℤ_[p] g e = e) : X.χ g = 1 := by
  obtain ⟨al, lo⟩ := (l1 p X hp A t V ρ b sh).1
  obtain ⟨c, ψ, lo⟩ := lo e hl
  have L := l2 p X hp A _ _ _ _ _ _ _ lo
  have e1 := L.2.2.2.1 g a1
  have e2 := L.2.1 (X.χ g - 1) _ _ _ lo
  rw [z, a2, a3] at e1
  rw [sub_smul, one_smul, add_sub_cancel] at e2
  have := ((l2 p X hp A _ _ _ _ _ _ _ e2).1 _ _ _ _ e1).1
  rw [add_eq_left, mul_eq_zero, sub_eq_zero, Units.val_eq_one] at this
  exact this.resolve_right fun c0 => n ((((l1 p X hp A t V _ b al).2 p X.ζ e X.ep hl).2 c _ lo.2).1.1 c0)
theorem exists_monoidHom_map_factor_of_ker_le {G Q M : Type} [Group G] [Group Q] [Group M] (r : G →* Q) (N : Subgroup G) (φ : N →* M) (h : ∀ g : N, r g = 1 → φ g = 1) : ∃ π : N.map r →* M, ∀ g (m : g ∈ N) σ, r g = σ.1 → π σ = φ ⟨g, m⟩ :=
  ⟨_, fun g m ⟨_, _⟩ a => by
    subst a
    exact (r.subgroupMap N).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (r.subgroupMap_surjective N)) ⟨φ, fun g k => h g (congrArg Subtype.val k)⟩ ⟨g, m⟩⟩
theorem exists_matrix_rep_classModuleNormalizer [Module.Finite ℤ_[p] (baM A)] : ∃ (k : ℕ) (φ : classModuleNormalizer A →* GL (Fin k) ℤ_[p]) (β : Fin k → baM A), ∀ g, (φ g = 1 ↔ ∀ e, A.IsPadicClass p e → cj ℤ_[p] g e = e) ∧
    ∀ i j (a : ℤ_[p]) y, baR A g (β j) - β j = a • y → a ∣ (φ g).1 i j - (1 : Matrix _ _ _) i j := by
  let β := Module.finBasis ℤ_[p] (baM A)
  refine ⟨_, ((LinearMap.toMatrixAlgEquiv β).toMulEquiv.toMonoidHom.comp (baR A)).toHomUnits, β, fun g => ⟨Units.ext_iff.trans ((map_eq_one_iff _ (LinearMap.toMatrixAlgEquiv β).injective).trans (classModule_action_eq_one_iff g)), fun i j a y z => ⟨β.repr y i, ?_⟩⟩⟩
  rw [← map_one (LinearMap.toMatrixAlgEquiv β), ← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, ← z, map_sub, Finsupp.sub_apply, LinearMap.toMatrixAlgEquiv_apply]
  exact congrArg (· - _) (LinearMap.toMatrixAlgEquiv_apply β _ i j)
theorem classBasesAndAction_of (h : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) (l1 : L1) (l2 : L2) : ClassBasesAndAction := by
  intro p _ X hp A t ρ b V c c4 sh
  obtain ⟨l, hl, s, j, q, o⟩ := exists_class_with_residue_one h.2.1 hp c c4
  have KJ : A.K ≤ A.J := sInf_le (op_group_self A)
  obtain ⟨r, eu, -⟩ := (h.2.1 p X hp A ⟨V, c⟩).1 fun a => by
    obtain ⟨H, u, k⟩ := l1_op hl 1
    have := toZModPow_eq_zero_iff_dvd.1 (k s (sInf_le (s := {H | A.IsCoveringGroup H}) u (a.ge j)))
    rw [o, pow_one, ← isUnit_iff_dvd_one] at this
    exact p_nonunit this
  have := finite_classModule_of_eulerRank eu
  have w := sh.2.2.2.1.2.1
  refine ⟨exists_Sp0_linearIndependent V, ?_⟩
  obtain ⟨n, φ, β, f1⟩ := exists_matrix_rep_classModuleNormalizer (A := A)
  obtain ⟨G, mG⟩ : ∃ G : Subgroup X.Au, ∀ g, g ∈ G ↔ A.NormalisesGroupAndCusps g ∧ g • V = V ∧ g t = t := ⟨classModuleNormalizer A ⊓ (MulAction.stabilizer _ V ⊓ X.PointwiseFixingSubgroup {t}), fun g => and_congr_right fun _ => and_congr_right fun _ => mem_Fx_singleton_iff⟩
  have nr {R} (n : HyperbolicCurves.HoldsNearIdentity₃ X R) : ∀ᶠ σ in 𝓝 1, ∃ g ∈ G, X.res g = σ ∧ R g := by
    obtain ⟨S, f, a⟩ := n
    obtain ⟨S', f', a'⟩ := (h.1 p X hp A).2.2.1
    obtain ⟨U, u⟩ := exists_openSubgroup_res_lift_stabilizer w.1.1 ((f.union f').insert t)
    filter_upwards [U.mem_nhds_one] with σ m
    obtain ⟨g, x, y, z⟩ := u σ m
    exact ⟨g, (mG g).2 ⟨a' g (Fx_le_Fx_of_subset (fun _ m => .inr (.inr m)) x), y, mem_Fx_iff_forall_apply_eq.1 x t (.inl rfl)⟩, z, a g (Fx_le_Fx_of_subset (fun _ m => .inr (.inl m)) x)⟩
  have le : G ≤ classModuleNormalizer A := fun g m => ((mG g).1 m).1
  obtain ⟨π, hπ⟩ := exists_monoidHom_map_factor_of_ker_le X.res G (φ.comp (Subgroup.inclusion le)) fun g k => (f1 _).1.2 fun e => conjAction_eq_self_of_mem_classModule
      (sh.2.2.2.1.2.2.2.2 g (mem_Fx_insert_iff.2 ⟨((mG g).1 g.2).2.2, res_eq_one_iff_fixes_Cs.1 k⟩) V w (((mG g).1 g.2).2.1.symm ▸ w))
  replace hπ : ∀ g (m : g ∈ G) σ, X.res g = σ.1 → π σ = φ ⟨g, le m⟩ := hπ
  have ct : Continuous fun σ => (π σ).1 := continuous_of_continuousAt_one ((Units.coeHom _).comp π) (continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => tendsto_of_eventually_pow_dvd_sub fun m => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (nr (Nr_baR_sub_eq_pow_smul l1 hp sh (β k) m))] with σ ⟨g, a, x, y⟩
    obtain ⟨y, z⟩ := y (le a)
    rw [map_one, MonoidHom.comp_apply, hπ g a σ x]
    exact (f1 _).2 i k _ y z)
  refine ⟨_, ⟨G.map X.res, Subgroup.isOpen_of_mem_nhds _ ((nr (R := fun _ => True) ⟨∅, by simp⟩).mono fun _ ⟨g, a, b, _⟩ => ⟨g, a, b⟩)⟩, π,
    Units.continuous_iff.2 ⟨ct, (ct.comp continuous_inv).congr fun σ => congrArg Units.val (map_inv π σ)⟩, fun σ => ?_⟩
  obtain ⟨g, a, x⟩ := σ.2
  obtain ⟨a1, a2, a3⟩ := (mG g).1 a
  refine ⟨⟨g, x, a1, a2, a3⟩, fun z m => X.c.injective ?_, fun g x n ⟨k, y, d⟩ u => ?_⟩
  · rw [← x, c_res_eq_apply_c]
    exact chi_eq_one_iff_fixes_zeta.1 (chi_eq_one_of_conjAction_eq l1 l2 hp sh hl (fun a => one_ne_zero (o.symm.trans (a s j q))) a1 a2 a3 ((f1 _).1.1 ((hπ g a σ x).symm.trans z) l hl)) m
  · have y' := KJ y
    refine (Eq.congr_left (hπ (k * g) ((mG _).2 ⟨(classModuleNormalizer A).mul_mem (Nm_of_mem_J y') n, d, by rw [AlgEquiv.mul_apply, u, mem_Fx_singleton_iff.1 (sh.2.1 y')]⟩) σ (by rw [map_mul, res_eq_one_iff_fixes_Cs.2 ((l1_cs A).1 y'), one_mul, x]))).trans
      ((f1 _).1.trans (Iff.trans (forall₂_congr fun e a => ?_) ⟨fun a => ⟨n, ⟨k, y, d⟩, u, a⟩, fun a => a.2.2.2⟩))
    rw [← conjAction_eq_self_of_mem_classModule y' (cj_mem_baM n a)]
    exact Eq.congr_left (funext fun s => congrArg e (by simp [mul_assoc]))
end ProPGrothendieck.CurvesOverTowers
