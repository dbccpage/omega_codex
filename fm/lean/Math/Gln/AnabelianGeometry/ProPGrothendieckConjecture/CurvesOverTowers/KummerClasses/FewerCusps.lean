import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.OneLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CompactAutomorphismGroup

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Topology PadicInt IntermediateField
open scoped Pointwise
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {X : ClosedCurveField p} {A A₁ : CurveWithCusps X} {M : Type} [AddCommGroup M] {𝓕 : Filter M} {h : X.Au → M} {V : X.ValuationRings} {g s : X.Au}
def phS (A : CurveWithCusps X) (P : X.ValuationRings → Prop) (k : ∀ W, ∀ s ∈ A.J, P W → P (s • W)) : CurveWithCusps X :=
  ⟨A.J, {W ∈ A.C | P W}, A.lv, fun W w => ⟨(A.st W w.1).1, fun s j => ⟨(A.st W w.1).2 s j, k W s j w.2⟩⟩, A.fin.imp fun _ a => ⟨a.1, fun W w => a.2 W w.1⟩⟩
theorem exists_smul_eq_smul_iff_of_le {J J' : Subgroup X.Au} (le : J' ≤ J) (W : X.ValuationRings) (s) (j : s ∈ J') : (∃ u ∈ J, u • V = s • W) ↔ ∃ u ∈ J, u • V = W :=
  ⟨fun ⟨u, a, e⟩ => ⟨s⁻¹ * u, mul_mem (inv_mem (le j)) a, by rw [mul_smul, e, inv_smul_smul]⟩, fun ⟨u, a, e⟩ => ⟨s * u, mul_mem (le j) a, by rw [mul_smul, e]⟩⟩
def phR (A : CurveWithCusps X) (V : X.ValuationRings) : CurveWithCusps X := phS A (fun W => ¬ ∃ u ∈ A.J, u • V = W) fun W s j => mt (exists_smul_eq_smul_iff_of_le le_rfl W s j).1
theorem Eu_phR_iff_and_exists_residue_one (eu : EulerRankExistsUnique) (hp : p ≠ 2) (v : V ∈ A.C) (n : (phR A V).C.Nonempty) : (∀ r, (phR A V).HasEulerRank r ↔ A.HasEulerRank (r + 1)) ∧ ∀ (q : ℕ) [Fact q.Prime], ∃ f, A.IsPadicClass q f ∧ ∃ s ∈ A.J, s • V = V ∧ f s = 1 :=
  (eu p X hp _ n).2 A V rfl (fun o => o.2 ⟨1, one_mem _, one_smul _ _⟩) fun _ => ⟨fun w => (em _).symm.imp_left fun o => ⟨w, o⟩, fun w => w.elim (·.1) fun ⟨s, j, e⟩ => e ▸ (A.st V v).2 s j⟩
theorem Hm_of_phS_Hm {P k} (H : (phS A P k).IsHomExtendedByZero 𝓕 h) : A.IsHomExtendedByZero 𝓕 h := ⟨H.1, H.2.1, fun W w => (H.2.2 W w).imp fun _ a => ⟨⟨a.1.1, a.1.2.1, fun V v n => a.1.2.2 V v fun o => n o.1⟩, a.2⟩⟩
theorem class_apply_eq_zero_of_forall_op_mem {f : X.Au → ℤ_[l]} (H : A.IsPadicClass l f) (k : ∀ B, A.IsCoveringGroup B → s ∈ B) : f s = 0 := ext_of_toZModPow.1 fun m => (l1_op H m).elim fun B a => (a.2 s (k B a.1)).trans (map_zero _).symm
theorem gm_and₂ {P Q : X.Au → Prop} (a : AutomorphismCondition X P) (b : AutomorphismCondition X Q) : AutomorphismCondition X fun s => P s ∧ Q s := let ⟨S, c, d⟩ := a; let ⟨T, e, f⟩ := b
  ⟨S ∪ T, c.union e, fun s m => ⟨d s (Fx_le_Fx_of_subset (by grind) m), f s (Fx_le_Fx_of_subset (by grind) m)⟩⟩
theorem hom_apply_one (H : A.IsHomExtendedByZero 𝓕 h) : h 1 = 0 := by simpa using H.1 1 (one_mem _) 1 (one_mem _)
theorem Hm_map_pow (H : A.IsHomExtendedByZero 𝓕 h) (j : s ∈ A.J) (n : ℕ) : h (s ^ n) = n • h s := by
  induction n with
  | zero => simpa using hom_apply_one H
  | succ n i => rw [pow_succ, H.1 _ (pow_mem j n) _ j, i, succ_nsmul]
theorem conj_mem_group_iff_of_mem (j : g ∈ A.J) : g⁻¹ * s * g ∈ A.J ↔ s ∈ A.J := by rw [mul_mem_cancel_right j, mul_mem_cancel_left (inv_mem j)]
theorem hom_apply_conj_of_mem (H : A.IsHomExtendedByZero 𝓕 h) (j : g ∈ A.J) (s) : h (g⁻¹ * s * g) = h s := by
  by_cases k : s ∈ A.J
  · rw [H.1 _ (mul_mem (inv_mem j) k) _ j, H.1 _ (inv_mem j) _ k, add_right_comm, ← H.1 _ (inv_mem j) _ j, inv_mul_cancel, hom_apply_one H, zero_add]
  · rw [H.2.1 _ k, H.2.1 _ (mt (conj_mem_group_iff_of_mem j).1 k)]
theorem exists_op_mem_iff_hom_eq_zero (H : A.IsHomExtendedByZero (pure 0) h) : ∃ B, A.IsCoveringGroup B ∧ ∀ s, s ∈ B ↔ s ∈ A.J ∧ h s = 0 := by
  obtain ⟨B, o, k⟩ := H.2.2 {0} rfl
  let K : Subgroup X.Au := ⟨⟨⟨{s ∈ A.J | h s = 0}, fun a c => ⟨mul_mem a.1 c.1, by rw [H.1 _ a.1 _ c.1, a.2, c.2, add_zero]⟩⟩, one_mem _, hom_apply_one H⟩,
    fun a => ⟨inv_mem a.1, by simpa [a.2, hom_apply_one H] using (H.1 _ (inv_mem a.1) _ a.1).symm⟩⟩
  exact ⟨K, l1_up o (fun s m => ⟨o.1 m, k s m⟩) fun _ m => m.1, fun _ => Iff.rfl⟩
theorem hom_comp_of_toZModPow_eq_zero {f : X.Au → ℤ_[l]} (H : A.IsPadicClass l f) (ψ : ℤ_[l] →+ M) {m} (k : ∀ x, toZModPow m x = 0 → ψ x = 0) : A.IsHomExtendedByZero (pure 0) (ψ ∘ f) :=
  ⟨fun s a t b => (congrArg ψ (H.1 s a t b)).trans (map_add ..), fun s a => (congrArg ψ (H.2.1 s a)).trans (map_zero _), fun _ w => let ⟨B, a, b⟩ := l1_op H m; ⟨B, a, fun s j => Set.mem_of_eq_of_mem (k _ (b s j)) w⟩⟩
theorem hom_conjAction_of_smul_cusps (H : A.IsHomExtendedByZero 𝓕 h) (c : g ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (j : ∀ s, g⁻¹ * s * g ∈ A.J ↔ s ∈ A.J) (k : ∀ W ∈ A.C, g • W ∈ A.C) : A.IsHomExtendedByZero 𝓕 (cj M g h) := by
  refine ⟨fun s a t b => .trans (congrArg h (by group)) (H.1 _ ((j s).2 a) _ ((j t).2 b)), fun s a => H.2.1 _ (mt (j s).1 a), fun W w => ?_⟩
  obtain ⟨B, ⟨o1, ⟨S, f, o2⟩, o3⟩, b⟩ := H.2.2 W w
  refine ⟨B.comap (MulAut.conj g).symm.toMonoidHom, ⟨fun s m => (j s).1 (o1 m), ⟨g '' S, f.image _, fun s m => o2 (g⁻¹ * s * g) (mem_Fx_iff_forall_apply_eq.2 fun x o => ?_)⟩, fun U u n s m e =>
    o3 (g⁻¹ • U) (Pl_smul_valuationSubring u _) (fun o => n (by simpa using k _ o)) (g⁻¹ * s * g) ((j s).2 m) (by simp [mul_smul, e])⟩, fun s m => b _ m⟩
  exact g.symm_apply_eq.2 (mem_Fx_iff_forall_apply_eq.1 m _ (o.imp (Set.mem_image_of_mem _) fun o => (mem_Fx_iff_forall_apply_eq.1 c x o).symm ▸ o))
theorem class_sub {f f' : X.Au → ℤ_[l]} (H : A.IsPadicClass l f) (H' : A.IsPadicClass l f') : A.IsPadicClass l (f - f') := by
  refine ⟨fun s a t b => by simp only [Pi.sub_apply, H.1 s a t b, H'.1 s a t b]; ring, fun s a => by simp [H.2.1 s a, H'.2.1 s a], fun W w => ?_⟩
  obtain ⟨W', w', k⟩ := exists_nhds_half_neg w
  obtain ⟨B, o, b⟩ := H.2.2 W' w'
  obtain ⟨B', o', b'⟩ := H'.2.2 W' w'
  exact ⟨B ⊓ B', ⟨inf_le_left.trans o.1, gm_and₂ o.2.1 o'.2.1, fun U u n s m e => ⟨o.2.2 U u n s m e, o'.2.2 U u n s m e⟩⟩, fun s m => k _ (b s m.1) _ (b' s m.2)⟩
theorem hom_indicator_level (H : A.IsHomExtendedByZero 𝓕 h) (le : A.IsCoveringWithSameCusps A₁) : A₁.IsHomExtendedByZero 𝓕 (Set.indicator A₁.J h) := by
  refine ⟨fun s a t b => by simp [a, b, mul_mem, H.1 s (le.1.1 a) t (le.1.1 b)], fun s a => by simp [a], fun W w => ?_⟩
  obtain ⟨B, o, b⟩ := H.2.2 W w
  exact ⟨B ⊓ A₁.J, ⟨inf_le_right, gm_and₂ o.2.1 le.1.2.1, fun U u n s m e => ⟨o.2.2 U u (le.2 ▸ n) s (le.1.1 m) e, m⟩⟩, fun s m => Set.mem_of_eq_of_mem (Set.indicator_of_mem m.2 h) (b s m.1)⟩
theorem cj_pow₂ (n : ℕ) : cj M g ^ n = cj M (g ^ n) := by
  induction n with
  | zero => ext; simp [cj]
  | succ n i => rw [pow_succ, i]; exact LinearMap.ext fun h => funext fun s => congrArg h (by group)
theorem exists_surjective_class_eq_mul {f : X.Au → ℤ_[l]} (H : A.IsPadicClass l f) (n : f s ≠ 0) : ∃ c ≠ 0, ∃ f' : X.Au → ℤ_[l], f'.Surjective ∧ A.IsPadicClass l f' ∧ ∀ s, f s = c * f' s := by
  obtain ⟨S, -, e, t, m, ht⟩ := A.lv
  have d : Algebra.trdeg ℚ_[p] X.Ω = 1 := by rw [← trdeg_add_eq ℚ_[p] (Qb p) (A := X.Ω), X.dim, trdeg_eq_zero, zero_add]
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d (adjoin ℚ_[p] (S ∪ X.ConstantField₃)) (subset_adjoin _ _ (.inl m)) fun a => ht (a.tower_top _)).2
  obtain ⟨E, _, _, _, _, _, ι, r, lc, -⟩ := ge_gal (K := ℚ_[p]) (S ∪ X.ConstantField₃)
  replace r : ι.range = A.J := r.trans e.symm
  have j g : ι g ∈ A.J := r.le ⟨g, rfl⟩
  have c : Continuous fun g => f (ι g) := continuous_iff_continuousAt.2 fun g => by
    have : Tendsto (fun u => f ((ι g)⁻¹ * ι u)) (𝓝 g) (𝓝 0) := fun W w => by
      obtain ⟨B, ⟨-, ⟨T, a, o⟩, -⟩, b⟩ := H.2.2 W w
      exact ((eventually_all_finite a).2 fun x _ => lc g x).mono fun u k => b _ (o _ (mem_Fx_iff_forall_apply_eq.2 fun x o => o.elim (fun o => (ι g).symm_apply_eq.2 (k x o)) (mem_Fx_iff_forall_apply_eq.1 ((l1_cs A).1 (mul_mem (inv_mem (j g)) (j u))) x)))
    simpa only [ContinuousAt, ← H.1 _ (j g) _ (mul_mem (inv_mem (j g)) (j _)), mul_inv_cancel_left, add_zero] using this.const_add (f (ι g))
  obtain ⟨g, -, mx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  have le u : ‖f u‖ ≤ ‖f (ι g)‖ := (em (u ∈ A.J)).elim (fun k => (r.ge k).elim fun y e => e ▸ mx trivial) fun k => by simp [H.2.1 u k]
  have c0 := (norm_pos_iff.2 n).trans_le (le s)
  have c1 := norm_pos_iff.1 c0
  choose f' hf using fun u => show f (ι g) ∣ f u from ⟨⟨f u / f (ι g), by rw [norm_div]; exact div_le_one_of_le₀ (le u) (norm_nonneg _)⟩, Subtype.ext (mul_div_cancel₀ _ (coe_ne_zero.2 c1)).symm⟩
  refine ⟨_, c1, f', fun x => ?_, ⟨fun s a t b => mul_left_cancel₀ c1 (by rw [mul_add, ← hf, ← hf, ← hf, H.1 s a t b]), fun s a => mul_left_cancel₀ c1 (by rw [← hf, H.2.1 s a, mul_zero]), fun W w => ?_⟩, hf⟩
  · obtain ⟨u, e⟩ : f (ι g) * x ∈ Set.range fun g => f (ι g) := denseRange_natCast.induction_on x ((isCompact_range c).isClosed.preimage (continuous_const_mul _))
      fun n => ⟨g ^ n, by simp only [map_pow, Hm_map_pow H (j g), nsmul_eq_mul, mul_comm]⟩
    exact ⟨_, mul_left_cancel₀ c1 ((hf _).symm.trans e)⟩
  obtain ⟨ε, e0, w⟩ := Metric.mem_nhds_iff.1 w
  exact (H.2.2 _ (Metric.ball_mem_nhds 0 (mul_pos c0 e0))).imp fun B a => ⟨a.1, fun u m => w (mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left (by rw [← norm_mul, ← hf]; exact mem_ball_zero_iff.1 (a.2 u m)) c0.le))⟩
theorem exists_compatible_roots_all_orders (x : X.Ω) : ∃ τ : ℕ → X.Ω, τ 1 = x ∧ τ 0 = 1 ∧ ∀ m ≠ 0, ∀ n, τ (n * m) ^ m = τ n := by
  choose r hr using fun (k : ℕ) (y : X.Ω) => IsAlgClosed.exists_pow_nat_eq y k.succ_pos
  let u : ℕ → X.Ω := Nat.rec x r
  have a n j : u (n + j) ^ (n + 1).ascFactorial j = u n := by
    induction j with
    | zero => simp
    | succ j i => rw [Nat.ascFactorial_succ, pow_mul, add_right_comm]; exact (congrArg (· ^ _) (hr _ _)).trans i
  refine ⟨fun n => if n = 0 then 1 else u n ^ (n - 1).factorial, hr 0 x, rfl, fun m m0 n => ?_⟩
  by_cases n0 : n = 0
  · simp [n0]
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right n m0.bot_lt)
  simp only [n0, mul_ne_zero n0 m0, if_false]
  rw [← a n j, ← e, ← pow_mul, ← pow_mul]
  refine congrArg _ (mul_left_cancel₀ n0 ?_)
  rw [mul_left_comm n (Nat.ascFactorial _ _), Nat.mul_factorial_pred n0, mul_comm _ n.factorial, Nat.factorial_mul_ascFactorial, ← e, ← Nat.mul_factorial_pred (mul_ne_zero n0 m0)]
  ring
theorem exists_addMonoidHom_Qz_ker_toZModPow (m : ℕ) : ∃ ψ : ℤ_[l] →+ RatModInt₂, ∀ x, ψ x = 0 ↔ toZModPow m x = 0 := by
  have n : ((l ^ m : ℕ) : ℚ) ≠ 0 := NeZero.ne _
  have k (a : ℤ) : zmultiplesHom RatModInt₂ ((((l ^ m : ℕ) : ℚ)⁻¹ : ℚ) : RatModInt₂) a = 0 ↔ (a : ZMod (l ^ m)) = 0 := by
    rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine exists_congr fun b => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, eq_mul_inv_iff_mul_eq₀ n, mul_comm, eq_comm]
    norm_cast
  refine ⟨(ZMod.lift _ ⟨_, (k _).2 ((Int.cast_natCast _).trans (ZMod.natCast_self _))⟩).comp (toZModPow m).toAddMonoidHom, fun x => ?_⟩
  obtain ⟨a, e⟩ := ZMod.intCast_surjective (toZModPow m x)
  rw [AddMonoidHom.comp_apply, show (toZModPow m).toAddMonoidHom x = a from e.symm, ← e, ZMod.lift_coe]
  exact k a
open Polynomial in
theorem inertiaFixedTameClass_of : (LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) → L1 → L2 → ClassBasesAndAction → GoodClassesGenericAtCusp → VertexAtZero → F3 → S5 → M3 → InertiaFixedTameClassExists := by
  rintro ⟨lv, eu, -, -, ka, -⟩ l1 - ba gf vx - - m3 p _ X hp A l _ V v lp c4
  have pp : p.Prime := Fact.out
  obtain ⟨W₁, w1, n2⟩ : ∃ W ∈ (phR A V).C, (phR (phR A V) W).C.Nonempty := by
    obtain ⟨W, w⟩ := c4
    have k i j (n : i ≠ j) (a : ¬ ∃ u ∈ A.J, u • V = W i) (b : ¬ ∃ u ∈ A.J, u • V = W j) : ∃ W ∈ (phR A V).C, (phR (phR A V) W).C.Nonempty :=
      ⟨W i, ⟨(w i).1, a⟩, W j, ⟨(w j).1, b⟩, fun ⟨s, m, e⟩ => n ((w i).2 j s m e)⟩
    have q {i} j (n : i ≠ j) (a : ∃ u ∈ A.J, u • V = W i) : ¬ ∃ u ∈ A.J, u • V = W j := fun ⟨s, m, e⟩ => let ⟨u, b, c⟩ := a
      n ((w i).2 j (s * u⁻¹) (mul_mem m (inv_mem b)) (by rw [← c, mul_smul, inv_smul_smul, e]))
    exact (em _).elim (fun a => k 1 2 (by decide) (q (i := 0) 1 (by decide) a) (q 2 (by decide) a)) fun a => (em _).elim (fun b => k 0 2 (by decide) a (q (i := 1) 2 (by decide) b)) (k 0 1 (by decide) a)
  have nV : V ∉ (phR A V).C := fun o => o.2 ⟨1, one_mem _, one_smul _ _⟩
  have pV := (A.st V v).1
  obtain ⟨e₀, h₀, s₀, j₀, -, o₀⟩ := (Eu_phR_iff_and_exists_residue_one eu hp w1 n2).2 p
  obtain ⟨r, hr, -⟩ := (eu p X hp _ ⟨_, w1⟩).1 fun e => one_ne_zero (o₀.symm.trans (class_apply_eq_zero_of_forall_op_mem h₀ (Subgroup.mem_sInf.1 (e.ge j₀))))
  obtain ⟨t, ρ₀, b₀, sh⟩ := ((lv p X hp A).2.2.2.1 V pV).1
  obtain ⟨k, E, sp, -⟩ := (ba p X hp A t ρ₀ b₀ V v c4 sh).1
  obtain ⟨F, F0, hF⟩ := gf p X hp A t ρ₀ b₀ r k E V v c4 sh (((Eu_phR_iff_and_exists_residue_one eu hp v ⟨_, w1⟩).1 r).1 hr) sp
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp e₀).1 ⟨Hm_of_phS_Hm h₀, fun s j e => class_apply_eq_zero_of_forall_op_mem h₀ fun B o => o.2.2 V pV nV s j e⟩)
  obtain ⟨c, hc⟩ : ∃ c : Fin k → ℤ_[p], MvPolynomial.eval (zC p ∘ fun i => β i - p * c i) F ≠ 0 := by
    by_contra! o
    refine F0 (MvPolynomial.funext_set (fun i => Set.range fun c : ℤ_[p] => zC p (β i - p * c)) (fun i => Set.infinite_range_of_injective
      (((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective : Function.Injective (zC p)).comp (sub_right_injective.comp (mul_right_injective₀ (NeZero.ne _))))) fun x m => ?_)
    choose c e using fun i => m i trivial
    exact (congrArg (MvPolynomial.eval · F) (funext e).symm).trans ((o c).trans (map_zero _).symm)
  have gd := hF _ hc
  obtain ⟨he, z0⟩ := (sp _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => β i - p * c i, rfl⟩)
  obtain ⟨u, hu⟩ : ∃ u, u * (∑ i, (β i - p * c i) • E i) s₀ = 1 := IsUnit.exists_left_inv (by
    simp only [sub_smul, Finset.sum_sub_distrib, hβ, mul_smul, ← Finset.smul_sum, Pi.sub_apply, Pi.smul_apply, o₀]
    exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_left p_nonunit))
  generalize ∑ i, (β i - p * c i) • E i = e at gd he z0 hu
  obtain ⟨-, a, ρ, W, b, gd⟩ := gd
  choose φ z lo zn sz using fun i => (gd i).2.2.2.2
  choose τ t1 t0 tm using fun i => exists_compatible_roots_all_orders (t - X.c (a i))
  obtain ⟨η, hη⟩ := (ka p hp l).1
  choose cl lr using fun i => ((l1 p X hp A _ _ _ _ (gd i).2.1.1).2 l η 0 hη ⟨by simp, by simp, fun W o => ⟨A.J, ⟨le_rfl, (l1_cs A).2, fun _ _ _ _ m _ => m⟩, fun _ _ => mem_of_mem_nhds o⟩⟩).1
  choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq (ser (th (th (φ i))) (z i)) two_pos
  obtain ⟨m, hm⟩ := (eventually_all.2 fun i => (vx p X hp A l η e 0 ⟨τ i, b i, W i, ρ i, 0, cl i, φ i, z i⟩ lp hη ⟨tm i, t0 i, by simpa only [t1] using lo i, by simpa only [t1] using lr i, zn i, sz i⟩ (w i) (hw i)).choose_spec 0).exists
  have eN : l ^ 0 * p ^ m * p = p ^ (m + 1) := by ring
  obtain ⟨π, hπ⟩ : ∃ π : ℤ_[p] →+* ZMod (l ^ 0 * p ^ m * p), ∀ x, π x = 0 ↔ (p : ℤ_[p]) ^ (m + 1) ∣ x := by
    rw [eN]; exact ⟨toZModPow _, fun x => by rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]⟩
  choose y vx yP _ using fun i => hm i (π ∘ e) fun s _ a => by rw [← hπ, map_sub, sub_eq_zero, map_intCast π]; simp
  have hχ : A.IsHomExtendedByZero (pure 0) (π ∘ e) := hom_comp_of_toZModPow_eq_zero he π.toAddMonoidHom (m := m + 1) fun x o => (hπ x).2 (Ideal.mem_span_singleton.1 ((ker_toZModPow _).le o))
  obtain ⟨B, oB, hB⟩ := exists_op_mem_iff_hom_eq_zero hχ
  obtain ⟨U, le, rfl⟩ := (lv p X hp A).1 B oB
  have : NeZero (l ^ 0 * p ^ m * p) := eN ▸ inferInstance
  obtain ⟨o, oj, o1⟩ : ∃ o ∈ A.J, (π ∘ e) o = 1 := ⟨_, pow_mem j₀ (π u).val, by rw [Hm_map_pow hχ j₀, nsmul_eq_mul, ZMod.natCast_zmod_val, Function.comp_apply, ← map_mul, hu, map_one]⟩
  have iU s (j : s ∈ A.J) (q : s • V = V) : s ∈ U.J := (hB s).2 ⟨j, (congrArg π (z0 s j q)).trans (map_zero π)⟩
  have nU {g} (j : g ∈ A.J) s : g⁻¹ * s * g ∈ U.J ↔ s ∈ U.J := by rw [hB, hB, conj_mem_group_iff_of_mem j, hom_apply_conj_of_mem hχ j]
  have nr := m3 p X hp A U l _ _ o r y ⟨V, v⟩ Fact.out (eN ▸ fun d => lp ((Nat.prime_dvd_prime_iff_eq Fact.out pp).1 ((Fact.out : l.Prime).dvd_of_dvd_pow d))) hχ le hB oj o1
    (fun i => ⟨vx i, fun j s m Z a1 a2 => by_contra fun n => by
      have b1 := (yP i a1).1
      have b2 := (yP j a2).1
      dsimp only at b1 b2
      rw [t1, (gd _).2.1.1.2.2.1] at b1 b2
      replace b2 := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (l1_le (gd j).2.1.1.2.1 m)) b2
      rw [inv_smul_smul] at b2
      have := place_ev_sub b1.1 b2.2.1 b1.2.1
      rw [sub_sub_sub_cancel_left, ← map_sub, placeValue_const b1.1] at this
      refine (max_lt ((norm_sub_rev _ _).trans_gt ((gd j).2.2.2.1 i n)) ((gd i).2.2.2.1 j (Ne.symm n))).not_ge (this.trans (sub_eq_add_neg _ _) ▸ (IsUltrametricDist.norm_add_le_max _ _).trans ?_)
      exact max_le_max (mem_closedBall_zero_iff.1 b2.2.2) ((norm_neg _).trans_le (mem_closedBall_zero_iff.1 b1.2.2))⟩) (phR A V) rfl (fun _ o => o.1) ⟨_, w1⟩
    ⟨hχ.1, hχ.2.1, fun _ w => ⟨U.J, ⟨oB.1, oB.2.1, fun Z a n s j q => by_contra fun d => n ⟨by_contra fun i => d (oB.2.2 Z a i s j q), by
      rintro ⟨g, i, rfl⟩
      exact d ((nU i s).1 (iU _ ((conj_mem_group_iff_of_mem i).2 j) (by rw [mul_smul, mul_smul, q, inv_smul_smul])))⟩⟩, fun s j => Set.mem_of_eq_of_mem ((hB s).1 j).2 w⟩⟩ hr
  let U₁ := phS U (fun Z => (¬ ∃ u ∈ A.J, u • V = Z) ∨ ∃ u ∈ U.J, u • V = Z) fun Z s j => Or.imp (mt (exists_smul_eq_smul_iff_of_le oB.1 Z s j).1) (exists_smul_eq_smul_iff_of_le le_rfl Z s j).2
  obtain ⟨f, hf, s, sj, sV, s1⟩ := (Eu_phR_iff_and_exists_residue_one (A := U₁) (V := V) eu hp ⟨le.2.ge v, .inr ⟨1, one_mem _, one_smul _ _⟩⟩ ⟨W₁, ⟨le.2.ge w1.1, .inl w1.2⟩, fun ⟨g, i, q⟩ => w1.2 ⟨g, oB.1 i, q⟩⟩).2 l
  have gj := pow_mem oj (p ^ m)
  have f0 : f ((o ^ p ^ m)⁻¹ * s * o ^ p ^ m) = 0 := class_apply_eq_zero_of_forall_op_mem hf fun B d => d.2.2 ((o ^ p ^ m)⁻¹ • V) (Pl_smul_valuationSubring pV _) (fun q => q.2.elim (· ⟨_, inv_mem gj, rfl⟩) fun ⟨g, i, q⟩ => by
    have := ((hB _).1 ((mul_mem_cancel_right i).1 (iU _ (mul_mem gj (oB.1 i)) (by rw [mul_smul, q, smul_inv_smul])))).2
    rw [Hm_map_pow hχ oj, o1, nsmul_one, ← map_natCast π, hπ, Nat.cast_pow, pow_dvd_pow_iff (NeZero.ne _) p_nonunit] at this
    omega) _ ((nU gj s).2 sj) (by simp [mul_smul, sV])
  replace hf : U.IsPadicClass l f := Hm_of_phS_Hm hf
  have h1 := class_sub (hom_conjAction_of_smul_cusps hf ((l1_cs A).1 gj) (nU gj) fun Z i => le.2.ge ((A.st Z (le.2.le i)).2 _ gj)) hf
  have s2 : (cj ℤ_[l] (o ^ p ^ m) f - f) s ≠ 0 := sub_ne_zero.2 fun q => zero_ne_one (f0.symm.trans (q.trans s1))
  have df n : ∃ ψ : ℤ_[l] →+ RatModInt₂, (∀ x, ψ x = 0 ↔ toZModPow n x = 0) ∧ IsFaithfulTorsionCharacter U l (l ^ 0 * p ^ m * p) o (ψ ∘ (cj ℤ_[l] (o ^ p ^ m) f - f)) := (exists_addMonoidHom_Qz_ker_toZModPow n).imp fun ψ q => ⟨q, ⟨hom_comp_of_toZModPow_eq_zero h1 ψ fun x => (q x).2, n,
    funext fun s => (map_nsmul ψ _ _).symm.trans ((q _).2 (by rw [nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul]))⟩, by
      have : ψ ∘ (cj ℤ_[l] (o ^ p ^ m) f - f) = aeval (cj RatModInt₂ o) (Polynomial.X ^ p ^ m - 1 : ℤ[X]) (ψ ∘ f) := by
        rw [map_sub, map_pow, aeval_X, map_one, cj_pow₂]; exact funext fun s => map_sub ψ _ _
      rw [this, ← Module.End.mul_apply, ← map_mul, eN, cyclotomic_prime_pow_mul_X_pow_sub_one, map_sub, map_pow, aeval_X, map_one, cj_pow₂, ← eN]
      exact funext fun s => sub_eq_zero.2 (congrArg ψ (hom_apply_conj_of_mem hf ((hB _).2 ⟨pow_mem oj _, by rw [Hm_map_pow hχ oj, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩) s))⟩
  generalize cj ℤ_[l] (o ^ p ^ m) f - f = f₁ at h1 s2 df
  refine ⟨U, le, fun A₁ l₁ => ?_⟩
  obtain ⟨n, n0, -, sn⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero ((lv p X hp U).2.1 A₁ l₁).2.2.2.1 sj
  have s3 : Set.indicator A₁.J f₁ (s ^ n) ≠ 0 := (Set.indicator_of_mem sn.1 f₁).trans_ne (by rw [Hm_map_pow h1 sj, nsmul_eq_mul]; exact mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') s2)
  obtain ⟨d, d0, f', su, hz, q⟩ := exists_surjective_class_eq_mul (hom_indicator_level h1 l₁) s3
  refine ⟨f', su, hz, fun o => s3 (by rw [q, o _ sn.1 ((MulAction.stabilizer X.Au V).pow_mem sV n), mul_zero]), nearOne_mono (nearOne_inter nr (lv p X hp A₁).2.2.1) fun g ⟨a1, a2⟩ i => funext fun s => mul_left_cancel₀ d0 ?_⟩
  refine (q _).symm.trans (.trans ?_ (q _))
  have b1 : f₁ (g⁻¹ * s * g) = f₁ s := sub_eq_zero.1 (ext_of_toZModPow.1 fun n => (df n).elim fun ψ a => ((a.1 _).1 ((map_sub ψ _ _).trans (sub_eq_zero.2 (congrFun (a1 i _ a.2) s)))).trans (map_zero _).symm)
  have b2 : g⁻¹ * s * g ∈ A₁.J ↔ s ∈ A₁.J := by simpa [mul_assoc] using (a2.1 (g⁻¹ * s * g)).symm
  exact (em (s ∈ A₁.J)).elim (fun o => (Set.indicator_of_mem (b2.2 o) f₁).trans (b1.trans (Set.indicator_of_mem o f₁).symm)) fun o => (Set.indicator_of_notMem (mt b2.1 o) f₁).trans (Set.indicator_of_notMem o f₁).symm
end ProPGrothendieck.CurvesOverTowers
