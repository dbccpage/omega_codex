import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.Tightness


open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open PP PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
variable {A : Arith} {dg : Degree A} {w : ℕ} {b : Base} {F : Fld}
theorem step_smul {y : A.M.F} {R : ℝ} (h : y.Within R) (c : ℝ≥0) (a : ℝ) : ∃ a', (c • y).step a = y.step a' := by
  rcases eq_or_ne c 0 with rfl | n
  · rw [HCone.zero_smul, Fil.zero_step]; split_ifs
    exacts [⟨_, (h.low _ le_rfl).symm⟩, ⟨_, (h.high _ (lt_add_one R)).symm⟩]
  · exact ⟨_, Fil.smul_step n _ _⟩
abbrev Gd (dg : Degree A) := {y : A.M.F // (∃ I H R, Lo dg I H R y) ∧ y.mean = 0}
theorem HeightReductionLaws.ne {C} (K : HeightReductionLaws dg C) : Nonempty (Gd dg) :=
  let ⟨y, a, c, _⟩ := K.lo_F ∅ 3 (fun _ => ()) le_rfl fun _ _ _ => rfl; ⟨y, ⟨_, _, _, a⟩, c⟩
variable {𝒮 : PrimeJetSystems A w} {𝒬 : ℕ → Finset Nat.Primes} {t a T H : ℕ → ℝ} {n C : ℕ} {β : ℕ → ℕ}
theorem exists_atomData (hZ : AtomSumsOnJointHats) (K : HeightReductionLaws dg C) {y : ℕ → Gd dg} (h : TightnessHypotheses b 𝒮 𝒬 t a T n β fun j => (y j).1) {W : BoundedHeightWordSystem dg b F} (l : W.Laws) (v : W.Win) (B : Bud b H)
    (lo : ∀ᶠ j in (b.U : Filter ℕ), ∃ I H₁ R, Lo dg I H₁ R (y j).1 ∧ H₁ ≤ H j ∧ 2 ≤ R ∧ 1 ≤ H₁ ∧ R ^ C * H₁ ≤ (𝒬 j).card) :
    ∃ x : AtomData (W.globalLocalSystemOfLaws l v) H t β, x.y = yy t β fun j => (y j).1 := by
  refine ⟨⟨_, fun _ => h.tight hZ, fun j V => ?_, fun j V => ?_, fun ι V => par_lo W B (h.tight hZ V) (lo.mono fun j ⟨I, H₁, R, k, e, _⟩ x c => ?_),
    fun ε e => ?_⟩, rfl⟩
  · exact (Fil.mean_smul _ _).trans (mul_eq_zero_of_right _ ((A.mean_mv _ _).trans (y j).2.2))
  · obtain ⟨I, H, R, k⟩ := (y j).2.1
    obtain ⟨J, k⟩ := K.lo_any _ _ _ (gV (t j) (β j) V) _ k
    refine ⟨(Set.finite_of_encard_le_coe k.1).subset (Set.range_subset_iff.2 fun c => (step_smul k.2.1 _ c).imp fun _ => .symm), fun I I' d s => ?_⟩
    obtain ⟨g, J', s', x⟩ := exists_exchange_disjoint (J \ I) (I ∪ I')
    simp only [Finset.disjoint_union_right] at s'
    have s₁ : Disjoint I (J \ I ∪ J') := Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, s'.2.1.symm⟩
    have k := K.low_exchange I _ _ _ _ g _ x s₁ (K.lo_mono _ _ _ _ _ _ _ (by simp) le_rfl le_rfl k)
    refine ⟨g, _, Renaming.varMove_eq_of_disjoint x.renaming.1 s₁.symm d, Finset.disjoint_union_left.2 ⟨s, s'.2.2⟩, fun c => ?_⟩
    obtain ⟨c', e⟩ := step_smul k.2.1 (sc (t j)) c
    exact (congrArg (·.step c) (A.mv_smul g _ _)).trans e ▸ (k.2.2 c').1
  · obtain ⟨J, k⟩ := K.lo_any _ _ _ (gV (t j) (β j) (V j x)) _ k
    obtain ⟨c', s⟩ := step_smul k.2.1 (sc (t j)) c
    rw [s]
    exact ⟨Word.mono (by rintro _ ⟨x, a, b, -, e⟩; exact .gen ⟨x, a, b, e⟩) (k.2.2 c').1, (k.2.2 c').2.trans e⟩
  suffices s : ∀ᶠ j in (b.U : Filter ℕ), ∀ p : Ren × Ren × (NameSampleSpace → ℤ), Loc p.2.2 → pr (fun ω => variableMap₂ p.1 (iv (coord (β j) 0)) ω ≠ p.2.2 ω) ≤ 2 * (t j)⁻¹ ^ 5 →
      pr (fun ω => variableMap₂ p.2.1 (iv (coord (β j) 0)) ω ≠ p.2.2 ω) ≤ 2 * (t j)⁻¹ ^ 5 → dist (sc (t j) • p.1 • (y j).1) (sc (t j) • p.2.1 • (y j).1) ≤ ε by
    filter_upwards [s, h.1.eventually_ge_atTop 0] with j s t0 g V V' a l p a'
    have := s (g * gV (t j) (β j) V, _, V') l ((parts_lemma121 _ (variableMap₂ g V) _).trans ((add_le_add
      ((parts_lemma122 g ((loc_iv _ _).variableMap₅ _) a.1).trans_le (prob_renaming_coord_ne_le a)) p).trans_eq (two_mul _).symm))
      ((prob_renaming_coord_ne_le a').trans (le_mul_of_one_le_left (by positivity) one_le_two))
    rw [mul_smul] at this
    exact (congrArg (dist · _) (A.mv_smul g _ _)).trans_le this
  by_contra s
  obtain ⟨p, s⟩ := ((Ultrafilter.eventually_not.2 s).mono fun _ => not_forall.1).choice
  obtain ⟨f, f0, hf, k⟩ := h.core hZ
  obtain ⟨top, D, hD⟩ := h
  let u : ℕ → Nat.Primes → ℝ := fun j q => |(t j)⁻¹ * (dist ((p j).1 • (y j).1) ((p j).2.1 • (y j).1) ^ 2 -
    dist (A.reduceFiltration q ((p j).1 • (y j).1)) (A.reduceFiltration q ((p j).2.1 • (y j).1)) ^ 2)|
  obtain ⟨q, hq, lim⟩ := pick top (hD.mono fun _ a => a.1) (f := fun j q => f j q + u j q) (fun j q => add_nonneg (f0 _ _) (abs_nonneg _)) (c := 2) (by
    filter_upwards [hf, lo, hD, top.eventually_ge_atTop 3] with j hf ⟨I, H₁, R, k, _, k₁, k₂, k₃⟩ hD t3
    obtain ⟨J, a⟩ := K.lo_any _ _ _ (p j).1 _ k
    obtain ⟨J', a'⟩ := K.lo_any _ _ _ (p j).2.1 _ k
    have m := ((K.lo_box (J ∪ J') _ _ _ _ k₁ k₂ (K.lo_mono _ _ _ _ _ _ _ (by simp) le_rfl le_rfl a)
      (K.lo_mono _ _ _ _ _ _ _ (by simp) le_rfl le_rfl a')).2.2 (𝒬 j)).trans k₃
    have t0 : 0 < t j := by linarith
    have L := Real.log_pos (show 1 < t j by linarith)
    rw [Finset.sum_add_distrib, mul_assoc, two_mul]
    refine add_le_add hf (le_trans ?_ ((mul_le_mul_of_nonneg_left m (inv_pos.2 t0).le).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ L (Real.log_le_self t0.le)) (Nat.cast_nonneg _))))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have z := sub_nonneg.2 (pow_le_pow_left₀ dist_nonneg (lipschitz_dist_reduction_le q ((p j).1 • (y j).1) ((p j).2.1 • (y j).1)) 2)
    refine (abs_of_nonneg (by positivity)).trans_le (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left z ?_) (by positivity))
    have := (le_self_pow₀ (by linarith) (by norm_num)).trans (hD.2.1 q hq).2.1
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9]))
  have l₁ := squeeze_zero (fun j => f0 j _) (fun j => le_add_of_nonneg_right (abs_nonneg _)) lim
  obtain ⟨j, ⟨s, k⟩, m, t0⟩ := ((s.and (k q hq l₁ (ε / 4) (by positivity)).2).and
    ((lim.eventually_le_const (show 0 < ε ^ 2 / 2 by positivity)).and (top.eventually_ge_atTop 0))).exists
  refine s fun a c c' => (abs_le_of_sq_le_sq' ?_ e.le).2
  have d := pow_le_pow_left₀ dist_nonneg ((dist_triangle_right _ _ _).trans (add_le_add (k _ _ a c) (k _ _ a c'))) 2
  have r : ∀ x, A.reduceFiltration (q j) (sc (t j) • x) = sc (t j) • A.reduceFiltration (q j) x := Fil.mapVal_smul _ _ _ _
  rw [r, r] at d
  rw [HCone.dist_smul, mul_pow, sc_sq t0] at d ⊢
  have := (le_abs_self _).trans ((le_add_of_nonneg_left (f0 _ _)).trans m)
  nlinarith [sq_nonneg ε]
theorem diag' {P : ℝ → ℕ → Prop} (h : ∀ ε > 0, ε ≤ 1 → ∀ᶠ Q in atTop, P ε Q) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ Q in atTop, 0 < e Q ∧ e Q ≤ 1 ∧ P (e Q) Q := by
  have l : ∀ n : ℕ, 1 / (n + 1 : ℝ) ≤ 1 := fun n => (div_le_one (by positivity)).2 (by simp)
  choose N hN using fun n : ℕ => eventually_atTop.1 (h (1 / (n + 1 : ℝ)) (by positivity) (l n))
  refine ⟨fun Q => 1 / (Nat.findGreatest (N · ≤ Q) Q + 1 : ℝ), tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop.2 fun n => ?_),
    (eventually_ge_atTop (N 0)).mono fun Q a => ⟨by positivity, l _, hN _ _ (Nat.findGreatest_spec (P := (N · ≤ Q)) Q.zero_le a)⟩⟩
  exact ((eventually_ge_atTop n).and (eventually_ge_atTop (N n))).mono fun Q a => Nat.le_findGreatest a.1 a.2
theorem eventually_log_pow_le_rpow (M : ℕ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ Q : ℕ in atTop, Real.log Q ^ M ≤ (Q : ℝ) ^ ε :=
  (tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_rpow_atTop M e).bound one_pos)).mono fun Q a => by
    rw [one_mul, Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at a; exact a
theorem ReadsInMean.mono {𝒬 a T n V e e'} {y : A.M.F} (h : ReadsInMean 𝒮 𝒬 a T n V e y) (l : e ≤ e') : ReadsInMean 𝒮 𝒬 a T n V e' y :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _)), h.2.2⟩
theorem one_log {t : ℝ} (h : 3 ≤ t) : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
theorem err_le {t : ℝ} (h : 3 ≤ t) (c : ℕ) : t / Real.log t ^ (c + 1) ≤ t / Real.log t :=
  div_le_div_of_nonneg_left (by linarith) (by linarith [one_log h]) (le_self_pow₀ (one_log h) c.succ_ne_zero)
theorem tendsto_atTop_of_eq_log {Q : ℕ → ℕ} (h : Tendsto Q b.U atTop) (e : ∀ᶠ j in (b.U : Filter ℕ), t j = Real.log (Q j)) : Tendsto t b.U atTop :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)).congr' (e.mono fun _ => .symm)
theorem PrimesInRange.use {X Q β c w : ℕ} {𝒬} (h : PrimesInRange X (2 * X) 𝒬) (x : 2 ≤ Q) (l : Q ≤ X) (u : β ≤ Q ^ c ∨ X = Q ∧ c = 2) (k : X ^ (2 * (w + 1)) ≤ β) (t : Real.log Q ^ 5 ≤ Q) :
    ∀ q ∈ 𝒬, Real.log q.1 ≤ c * Real.log Q ∧ Real.log Q ^ 5 ≤ q.1 ∧ q.1 ^ (w + 1) ≤ β := fun q a => by
  have s : q.1 ≤ X ^ 2 := (h q a).2.trans (by nlinarith)
  have m := (Nat.pow_le_pow_left s (w + 1)).trans (pow_mul X 2 _ ▸ k)
  refine ⟨?_, t.trans (Nat.cast_le.2 (l.trans (h q a).1)), m⟩
  rw [← Real.log_pow]
  refine Real.log_le_log (Nat.cast_pos.2 q.2.pos) ?_
  rcases u with u | ⟨rfl, rfl⟩
  exacts [mod_cast ((Nat.le_self_pow w.succ_ne_zero _).trans m).trans u, mod_cast s]

theorem atomStatement_of_atomSums (hZ : AtomSumsOnJointHats) (hK : OneLevelLawsStatement) (h0 : HZeroStatement) : AtomStatement := fun dg w 𝒮 => by
  obtain ⟨D, K⟩ := hK dg
  refine (h0 dg w 𝒮).imp fun C h c => (diag' fun ε e _ => (h (c + 1) ε e).and (eventually_log_pow_le_rpow ((C + 1) * D + 5) e)).imp fun e he => ⟨he.1, ?_⟩
  intro b F W l v Q β 𝒬 t a T H H' n nw ⟨top, B, lf⟩ hs
  have tt := tendsto_atTop_of_eq_log top (hs.mono fun _ a => a.1)
  have := K.ne
  have hy : ∀ᶠ j in (b.U : Filter ℕ), ∃ y : Gd dg, ((𝒬 j).Nonempty ∧ (∀ q ∈ 𝒬 j, Real.log q.1 ≤ (2 : ℕ) * t j ∧ t j ^ 5 ≤ q.1 ∧ q.1 ^ (w + 1) ≤ β j) ∧
      ReadsInMean 𝒮 (𝒬 j) (a j) (T j) n (iv (coord (β j) 0)) (t j / Real.log (t j)) y.1) ∧
      ∃ I H₁ R, Lo dg I H₁ R y.1 ∧ H₁ ≤ H j ∧ 2 ≤ R ∧ 1 ≤ H₁ ∧ R ^ D * H₁ ≤ (𝒬 j).card := by
    filter_upwards [top.eventually he.2, lf, hs, tt.eventually_ge_atTop 3, top.eventually_ge_atTop 2] with j ⟨e0, e1, h, p⟩ ⟨i, c₁, c₂, _⟩ ⟨s₀, s₁, s₂, s₃, s₄⟩ t3 Q2
    have t1 : 1 ≤ t j := by linarith
    have Q1 : (1 : ℝ) ≤ Q j := by exact_mod_cast one_le_two.trans Q2
    obtain ⟨y, I, -, k, m, r⟩ := h _ _ _ _ n _ s₀ s₁ (s₂.trans (pow_le_pow_right₀ t1 c.le_succ)) s₃ nw s₄
      (fun q a => ⟨(i q a).1, (i q a).2.trans (by nlinarith)⟩) c₁ 0 ∅
    rw [← s₀] at p
    have h1 : 1 ≤ T j * Real.log (β j) * Q j ^ e (Q j) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (((one_le_pow₀ t1).trans s₁).trans s₃)
      (t1.trans (s₀.trans_le (Real.log_le_log (by linarith) (mod_cast (Nat.le_self_pow (by omega) _).trans s₄))))) (Real.one_le_rpow Q1 e0.le)
    have cd : (t j ^ (C + 1)) ^ D * (T j * Real.log (β j) * Q j ^ e (Q j)) ≤ (𝒬 j).card := by
      refine le_trans ?_ (c₁.trans (Nat.cast_le.2 (min_le_right _ _)))
      rw [two_mul, Real.rpow_add (by linarith), ← mul_assoc (_ * _), mul_comm, ← pow_mul]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ t1 (Nat.le_add_right _ _)).trans p) (by linarith)
    refine ⟨⟨y, ⟨_, _, _, k⟩, m⟩, ⟨Finset.card_pos.1 (Nat.cast_pos.1 (cd.trans_lt' (by positivity))), s₀ ▸ i.use Q2 le_rfl (.inr ⟨rfl, rfl⟩)
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans s₄) (by rw [← s₀]; exact ((pow_le_pow_right₀ t1 (by omega)).trans p).trans (Real.rpow_le_self_of_one_le Q1 e1)),
      r.mono (err_le t3 c)⟩, _, _, _, K.lo_mono _ _ _ _ _ _ _ subset_rfl le_rfl (pow_le_pow_right₀ t1 C.le_succ) k, c₂,
      le_trans (by linarith) (le_self_pow₀ t1 C.succ_ne_zero), h1, cd⟩
  obtain ⟨y, hy⟩ := hy.choice
  have d : TightnessHypotheses b 𝒮 𝒬 t a T n β fun j => (y j).1 := ⟨tt, _, hy.mono fun _ a => a.1⟩
  obtain ⟨x, e⟩ := exists_atomData hZ K d l v B (hy.mono fun _ a => a.2)
  exact ⟨x, e ▸ d.shows hZ _ ((lf.and hs).mono fun j a => a.2.1 ▸ a.1.2.2.2)⟩

end JetModuleSystems.U
