import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.Probes
import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.SweepTests
import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.Lipschitz
import Gln.GaussianModel.FiniteCovers.Probes.Zeros

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives Probes Set Real MeasureTheory Filter Matrix
open scoped BigOperators

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (S : Scene P)

theorem eventually_along (F : Coef Z) : ∃ A : ℝ, ∀ ⦃Q G : ℝ⦄ ⦃n : ℕ⦄ ⦃i y z⦄, A ≤ Q → Q ^ 35 ≤ 2 ^ n → 0 ≤ Z.pos z → 2 * exp (F.a * Z.pos z / 2) ≤ G →
    dist (Z.phase z) (Z.phase (F.pt i)) ≤ 2 / Q ^ 35 → F.Near n y z → Along i Q G (F.dir y) := by
  obtain ⟨C, C1, -, lip⟩ := Linear.lipschitz_entries F.M F.continuous
  refine ⟨max 2 ((1 + 2 * C) * ∑ k, |F.v k|), fun Q G n i y z big level pos le close near => ?_⟩
  obtain ⟨two, big⟩ := max_le_iff.1 big
  have q0 : 0 < Q := by linarith
  have g1 : 1 ≤ exp (F.a * Z.pos z / 2) := one_le_exp (by positivity)
  have e : F.M z = exp (F.a * Z.pos z / 2) • F.M (Z.phase z) := by conv_lhs => rw [← Z.real_mul_phase z, map_mul, F.M_real, smul_one_mul]
  generalize exp (F.a * Z.pos z / 2) = g at *
  rw [show Z.phase (F.pt i) = F.pt i by simp [Z.phase_apply, F.pos_pt]] at close
  have entry (j k) : |F.M y j k - g * F.M (F.pt i) j k| ≤ g / Q ^ 35 * (1 + 2 * C) := by
    have a := (near j k).1.trans (inv_anti₀ (by positivity) (level.trans (pow_le_pow_right₀ one_le_two (by omega))))
    have b := (lip 0 (Z.phase z) (F.pt i) (by simp) (by simp [F.pos_pt]) j k).trans (mul_le_mul_of_nonneg_left close (by positivity))
    calc _ ≤ g * (Q ^ 35)⁻¹ + g * (C * exp 0 * (2 / Q ^ 35)) := (abs_sub_le _ (F.M z j k) _).trans <|
          add_le_add (a.trans (le_mul_of_one_le_left (by positivity) g1)) (by
            rw [e, Matrix.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos (by positivity)]; gcongr; simpa using b)
      _ = _ := by rw [exp_zero]; ring
  have key (j) : |F.dir y j - g * (Pi.single i 1 : _ → ℝ) j| ≤ g / Q ^ 34 := by
    calc _ = |∑ k, (F.M y j k - g * F.M (F.pt i) j k) * F.v k| := by
          simp only [← F.basis, Coef.dir, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      _ ≤ ∑ k, g / Q ^ 35 * (1 + 2 * C) * |F.v k| := (Finset.abs_sum_le_sum_abs ..).trans (by simp only [abs_mul]; gcongr; exact entry ..)
      _ ≤ g / Q ^ 35 * Q := by rw [← Finset.mul_sum, mul_assoc]; gcongr
      _ = _ := by field_simp
  have own := abs_le.1 ((key i).trans (div_le_div_of_nonneg_left (by positivity) two_pos (two.trans (le_self_pow₀ (by linarith) (by omega)))))
  rw [Pi.single_eq_same] at own
  refine ⟨⟨by linarith, by linarith⟩, fun j ne => ?_⟩
  calc _ ≤ g / Q ^ 34 / (g / 2) := by rw [abs_div]; gcongr; exacts [by simpa [ne] using key j, le_abs.2 (.inl (by linarith))]
    _ ≤ g / Q ^ 34 / (g / Q) := by gcongr
    _ = _ := by field_simp

theorem sum_log_div_le_of_card_le {Q : ℝ} {a : ℕ} (q : 1 ≤ Q) (l : 6 ≤ a) {s : Finset Nat.Primes} (h : ∀ p ∈ s, Q ^ (4 * a) ≤ p) (card : s.card ≤ Q ^ (a + 3)) :
    ∑ p ∈ s, log p / p ≤ 2 / Q ^ 3 := by
  have (p) (m : p ∈ s) : log p / p ≤ 2 / Q ^ (a + 6) := by
    have p0 : (0 : ℝ) < p := by exact_mod_cast p.2.pos
    calc _ ≤ 2 * √(p : ℝ) / p := by gcongr; linarith [log_sqrt p0.le, log_le_self (sqrt_nonneg p)]
      _ = 2 / √(p : ℝ) := by rw [mul_div_assoc, sqrt_div_self, div_eq_mul_inv]
      _ ≤ _ := by gcongr; exact le_sqrt_of_sq_le (le_trans (by rw [← pow_mul]; gcongr _ ^ ?_; omega) (h p m))
  calc _ ≤ Q ^ (a + 3) * (2 / Q ^ (a + 6)) := (Finset.sum_le_card_nsmul _ _ _ this).trans (by rw [nsmul_eq_mul]; gcongr)
    _ = _ := by field_simp; ring

theorem mul_log_le {Q : ℝ} {K n : ℕ} (q : 3 ≤ Q) (h : Q ^ K ≤ 2 ^ n) : 1 ≤ log Q ∧ K * log Q ≤ n := by
  have := log_le_log (by positivity) h
  rw [log_pow, log_pow] at this
  exact ⟨(le_log_iff_exp_le (by positivity)).2 (by linarith [exp_one_lt_d9]), this.trans (mul_le_of_le_one_right n.cast_nonneg (by linarith [log_two_lt_d9]))⟩

def Trial (c : Comb) (m : Mark P) (n : ℕ) (x x' : L.SubspaceFlag) (E : Set Nat.Primes) (δ ε : ℝ) (v : Fin S.D → ℝ) (τ : L.SubspaceFlag) : Prop :=
  ∃ γ ∈ Aut.on (L := L) P.sitesᶜ, (∀ z, γ • m.y z = m.y z) ∧ ∃ τ₀, x + τ₀ = x' ∧ d2 τ₀ (γ • τ) ≤ ε ∧
    ∀ p ∈ P.good, p ∉ E → ∀ θ, IsConj (P.cls p) θ → ∀ z, Crosses n (S.form (S.round n z)) v (S.f θ) → -δ ≤ pair τ₀ (bar c.b (m.y z))

variable {S} in
theorem Trial.expect_le {c m n x x' E δ ε v τ} (h : Trial S c m n x x' E δ ε v τ) (zero : τ.mean = 0) {p θ z}
    (bars : ‖bar c.b (m.y z)‖ ≤ 2) (ne : c.profile z ≠ 0) (g : p ∈ P.good)
    (e : p ∉ E) (conj : IsConj (P.cls p) θ) (cross : Crosses n (S.form (S.round n z)) v (S.f θ)) :
    𝔼 t : c.Thresholds, -τ.meanOn ((c.marking (fun _ => m) t).N z) ≤ (δ + 2 * ε) / (2 * c.b) := by
  obtain ⟨γ, -, fix, τ₀, -, d, pass⟩ := h
  obtain ⟨j, hj⟩ := Comb.exists_of_profile ne
  have move := (le_abs_self _).trans ((abs_pair_sub_le τ₀ _ (bar c.b (m.y z))).trans (mul_le_mul d bars (by simp) ((d2_nonneg ..).trans d)))
  have same := Aut.pair_smul γ τ (bar c.b (m.y z))
  rw [show γ • bar c.b (m.y z) = bar c.b (m.y z) by rw [bar, Aut.smul_comp, fix]] at same
  have one : 𝔼 t : c.Thresholds, τ.meanOn (m.y z (threshold c.b (t j))) = 𝔼 s, τ.meanOn (m.y z (threshold c.b s)) :=
    (Entropy.Lens.apply (A := fun _ => Fin (2 * c.b ^ 9)) j).uniform fun s => τ.meanOn (m.y z (threshold c.b s))
  have := c.two_le
  rw [pair_bar τ, zero] at same
  simp only [Comb.marking_N hj, Finset.expect_neg_distrib]
  rw [one, le_div_iff₀ (by positivity)]
  linarith only [move, same, pass p g e θ conj z cross]

omit [Linear Z] in
theorem pair_on_add_le {M : Marking P} {w : ℕ} {β : Z → ℝ} (free : M.Free w β) {x x' : L.SubspaceFlag} (cx : x.In P.ConstW) (cx' : x'.In P.ConstW) {τ : Z → L.SubspaceFlag}
    (cell : CellIn P.IsSubspaceOfW τ) {γ : Z → Aut L} (step : Stepwise γ) (o : ∀ z, γ z ∈ Aut.on P.sitesᶜ) (fix : ∀ z z', M.ψ z' ≠ 0 → γ z • M.N z' = M.N z') {ε : ℝ}
    (ε0 : 0 ≤ ε) (close : ∀ z, β z ≠ 0 → d2 (x + γ z • τ z) x' ≤ ε) :
    pair (M.on w β) (x.map (jet _)) + pair (M.on w β) (cellFlag (P.K w) β τ) ≤ pair (M.on w β) (x'.map (jet _)) + ε * mass M.ψ := by
  have μ : 0 ≤ mass M.ψ := integral_nonneg M.profile.nonneg
  have f := P.fibred (w := w) free.profile (by linarith [free.width])
  have c₁ : CellIn P.IsSubspaceOfW fun z => γ z • τ z := ⟨step.map₂ cell.stepwise (· • ·), fun z t => Aut.on_smul (o _) (cell.isIn z t)⟩
  have c₂ : CellIn P.IsSubspaceOfW fun z => x + γ z • τ z :=
    ⟨c₁.stepwise.comp (x + ·), fun z => In.add (fun t => (cx t).2) (c₁.isIn z) (isLat_class (On _)) (On.closed _ _)⟩
  have d := f.d2_cellFlag_le c₂ (.const fun t => (cx' t).2) ε0 (.of_forall close)
  rw [f.cellFlag_add (.const fun t => (cx t).2) c₁ c₂.isIn, f.cellFlag_const, f.cellFlag_const] at d
  have u := (le_abs_self _).trans ((abs_pair_sub_le _ _ _).trans (mul_le_mul d (M.norm_on_le w β) (by simp) ε0))
  have v := le_pair_add_right (M.on w β) (x.map (jet _)) (cellFlag (P.K w) β fun z => γ z • τ z)
  rw [free.pair_smul cell step o fix] at v
  rw [Flag.pair_comm _ (M.on w β), Flag.pair_comm _ (M.on w β)] at u
  linarith only [u, v]

set_option maxHeartbeats 500000 in
theorem eventually_falls (C : ℕ) : ∀ᶠ K : ℕ in atTop, ∀ ⦃c : Comb⦄ ⦃m : Mark P⦄ ⦃n : ℕ⦄ ⦃Q δ ε : ℝ⦄ ⦃x x' : L.SubspaceFlag⦄ ⦃τ : Z → L.SubspaceFlag⦄ ⦃E : Set Nat.Primes⦄ ⦃i⦄,
    c.Bounded Q → K ≤ Q → Q ^ K ≤ 2 ^ n → (∀ j ∈ Icc 2 K, m.IsStepwiseBoundedMark C (Q ^ j)) → (∀ z, ‖bar c.b (m.y z)‖ ≤ 2) →
    x.In P.ConstW → x'.In P.ConstW → d2 x x' ^ 2 ≤ Q → (∀ y, (τ y).In P.ConstW ∧ (τ y).mean = 0 ∧ ‖τ y‖ ≤ Q) →
    (∀ j ∈ Icc 2 K, ∀ ξ, |ξ| ≤ K * log Q → IsBoundedTestFunction P C (Q ^ j) ξ fun z => τ (S.round n z)) →
    (∀ x ∈ Icc 1 (Q ^ K), {q ∈ E | (q : ℝ) ≤ x}.ncard ≤ Q * x ^ (1 / 4 : ℝ)) → 0 ≤ δ → 0 ≤ ε →
    (∀ y, Along i Q (Q ^ K) (S.dir y) → Trial S c m n x x' E δ ε (S.dir y) (τ y)) → ∀ᶠ y in P.c.generic,
      𝔼 t : c.Thresholds, (pair ((c.marking (fun _ => m) t).avg y) x - pair ((c.marking (fun _ => m) t).avg y) x') ≤ 2 * δ + 4 * c.b * ε + K / Q := by
  classical
  obtain ⟨C₁, lipschitz⟩ := exists_lipschitz P
  obtain ⟨C₂, zeros⟩ := P.zeros_mean S.rate
  obtain ⟨C₃, crosses⟩ := S.exists_crosses
  obtain ⟨A, along⟩ := eventually_along S.toCoef
  obtain ⟨a, six, probe⟩ := exists_cellFlag_bound_small_ball S C (C₁ + C₂)
  filter_upwards [probe, eventually_ge_atTop (35 + (4 * a + 8) + (S.a * (4 * a + 5) + 1) + C₃ * S.a * (4 * a + 5) + C₃ + (4 * C₁ + 2 * C₂ + 6)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop A] with K probe big KA c m n Q δ ε x x' τ E i B KQ level cheap bars cx cx' dx hτ priced few δ0 ε0 trial
  obtain ⟨w, β, η, Q', R, b, probed, far, b1, η0, width, bη, near, price⟩ := probe (S.pt i) B KQ cheap
  have b2 : (2 : ℝ) ≤ c.b := by exact_mod_cast c.two_le
  have bQ := B.b
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := by linarith
  have pw {i j : ℕ} (l : i ≤ j) : Q ^ i ≤ Q ^ j := pow_le_pow_right₀ q1 l
  have ex (j : ℕ) : exp (j * log Q) = Q ^ j := by rw [exp_nat_mul, exp_log q0]
  obtain ⟨l1, Kn⟩ := mul_log_le (by linarith) level
  have β₀ := (probed 0).1.probe
  have posβ {z} (ne : β z ≠ 0) : Z.pos z ∈ Icc ((4 * a + 4) * log Q) ((4 * a + 5) * log Q) := by
    obtain ⟨u, v⟩ : z ∈ Z.pos ⁻¹' Ioo _ _ := mem_of_indicator_ne_zero (((β₀.profile.nonneg z).lt_of_ne' ne).trans_le (β₀.le z)).ne'
    push_cast at u v; exact ⟨u.le, by linarith [β₀.η_le]⟩
  have pos0 {z} (ne : β z ≠ 0) : 0 ≤ Z.pos z := le_trans (by positivity) (posβ ne).1
  have absβ {z} (ne : β z ≠ 0) := (abs_of_nonneg (pos0 ne)).trans_le (posβ ne).2
  have inside {z} (h : |Z.pos z| ≤ (4 * a + 5) * log Q) (j : ℕ) (l : j * (4 * a + 5) ≤ K) : j * |Z.pos z| ≤ n :=
    (mul_le_mul_of_nonneg_left h j.cast_nonneg).trans (le_trans (by rw [← mul_assoc]; gcongr; exact_mod_cast l) Kn)
  have good {z} (ne : β z ≠ 0) : Along i Q (Q ^ K) (S.dir (S.round n z)) := by
    refine along (KA.trans KQ) ((pw (by omega)).trans level) (pos0 ne) (le_trans ?_ (pw (i := S.a * (4 * a + 5) + 1) (by omega))) (near z ne)
      ((S.isRounding n).near (inside (absβ ne) _ (by omega)))
    have := pos0 ne
    rw [pow_succ', ← ex]; gcongr ?_ * exp ?_
    · linarith
    · push_cast; rw [mul_assoc]; exact (half_le_self (by positivity)).trans (by gcongr; exact (posβ ne).2)
  have gates (y : Z) : ∃ γ ∈ Aut.on (L := L) P.sitesᶜ, (∀ z, γ • m.y z = m.y z) ∧ (Along i Q (Q ^ K) (S.dir y) → d2 (x + γ • τ y) x' ≤ ε) := by
    by_cases h : Along i Q (Q ^ K) (S.dir y)
    · obtain ⟨γ, o, fix, τ₀, rfl, d, -⟩ := trial y h
      exact ⟨γ, o, fix, fun _ => by rw [d2_comm, add_comm x, add_comm x]; exact (d2_add_le ..).trans d⟩
    · exact ⟨1, one_mem _, by simp, fun k => (h k).elim⟩
  choose γ onγ fix close using gates
  have step := (S.isRounding n).stepwise
  have cell : CellIn P.IsSubspaceOfW fun z => τ (S.round n z) := ⟨step.comp τ, fun _ t => ((hτ _).1 t).2⟩
  obtain ⟨e, ⟨e0, e8⟩, price⟩ := price cell (fun _ => (hτ _).2.2) fun j l => priced j l _ (by rw [abs_of_pos (by positivity)]; gcongr; omega)
  have fin : {q ∈ E | (q : ℝ) ≤ Q ^ (4 * a + 8)}.Finite :=
    ((finite_Iic ⌊Q ^ (4 * a + 8)⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset fun _ h => Nat.le_floor h.2
  have weight := sum_log_div_le_of_card_le q1 six (s := {q ∈ fin.toFinset | Q ^ (4 * a) ≤ q.1}) (by simp) <| by
    refine (Nat.cast_le.2 ((Finset.card_filter_le ..).trans_eq (ncard_eq_toFinset_card _ fin).symm)).trans ((few _ ⟨one_le_pow₀ q1, pw (by omega)⟩).trans_eq ?_)
    rw [← rpow_natCast, ← rpow_mul q0.le, pow_succ', ← rpow_natCast]; congr 2; push_cast; ring
  have low := zeros (s := .univ) (M := c.marking fun _ => m) (ψ := c.profile) (δ := fun _ => (δ + 2 * ε) / (2 * c.b)) (A := δ + 2 * ε)
    {q ∈ fin.toFinset | Q ^ (4 * a) ≤ q.1} Finset.univ_nonempty (fun _ _ => rfl) (fun t _ => (probed t).1) (fun t _ => (probed t).2) (far _ (by omega))
    (one_pos.trans_le b1) (fun _ _ => cell) (fun _ _ => price) (.const _) (fun _ => ⟨by positivity, div_le_self (by positivity) (by linarith)⟩) q0.le
    fun p g θ conj => .of_forall fun z ne ⟨_, _, marked⟩ => by
      have hz := B.abs_pos_le marked.1
      simp only [(hτ _).2.1, zero_sub]; split_ifs with mem
      · exact Finset.expect_le Finset.univ_nonempty fun t _ => (neg_le_abs _).trans ((abs_meanOn_le ..).trans
          ((mul_le_of_le_one_right (by simp) (sqrt_le_one.2 (rk_le_one _))).trans (hτ _).2.2))
      have hz' : |Z.pos z| ≤ (4 * a + 5) * log Q := hz.trans (by gcongr; linarith [a.cast_nonneg (α := ℝ)])
      exact (trial _ (good ne)).expect_le (hτ _).2.1 (bars z) marked.1 g (fun k => mem <| by
        have p0 : (0 : ℝ) < p := by exact_mod_cast p.2.pos
        have θp : Z.pos θ = log p := by obtain ⟨u, rfl⟩ := isConj_iff.1 conj; simp [P.pos_cls]
        obtain ⟨u, v⟩ := posβ ne
        rw [Z.pos_mul, θp] at u v; rw [abs_le] at hz
        refine Finset.mem_filter.2 ⟨fin.mem_toFinset.2 ⟨k, ?_⟩, ?_⟩
        · rw [← ex, ← log_le_iff_le_exp p0]; push_cast; linarith
        · rw [← ex, ← le_log_iff_exp_le p0]; push_cast; linarith) conj <|
        crosses n (le_trans (b := K) (by omega) (Nat.cast_le.1 ((le_mul_of_one_le_right K.cast_nonneg l1).trans Kn)))
          (by exact_mod_cast inside hz' (C₃ * S.a) (by omega)) (by exact_mod_cast inside (absβ ne) (C₃ * S.a) (by omega))
          ((S.isRounding n).near (inside hz' _ (by omega))) ((S.isRounding n).near (inside (absβ ne) _ (by omega)))
  rw [integral_mul_const, ← mass, Comb.mass_profile, mul_div_cancel₀ _ (by positivity)] at low
  filter_upwards [eventually_all.2 fun t => lipschitz (probed t).1 (far _ (by omega)) cx cx' (pow_pos q0 3)] with y lip
  have η11 : η ≤ (Q ^ 11)⁻¹ := (le_mul_of_one_le_left η0.le b1).trans bη
  have up (t : c.Thresholds) : pair ((c.marking (fun _ => m) t).avg y) x - pair ((c.marking (fun _ => m) t).avg y) x' ≤
      2 * c.b * ε + (4 * C₁ + 4) / Q - pair ((c.marking (fun _ => m) t).on w β) (cellFlag (P.K w) β fun z => τ (S.round n z)) := by
    have μ : mass (c.marking (fun _ => m) t).ψ = 2 * c.b := c.mass_profile
    have u := pair_on_add_le (probed t).1.free cx cx' cell (step.comp γ) (fun _ => onγ _) (fun z z' ne => by
      obtain ⟨j, hj⟩ := Comb.exists_of_profile ne; rw [Comb.marking_N hj, ← Aut.smul_apply, fix]) ε0 fun z ne => close _ (good ne)
    rw [μ] at u
    have l := (lip t).trans (calc
      _ ≤ 2 * Q ^ 3 * (C₁ * (Q ^ 7 * (Q ^ 11)⁻¹ + Q ^ 2 / Q ^ 6)) + 4 * Q * (Q / Q ^ 3) := by
        obtain ⟨_, _⟩ := width; rw [μ]; gcongr <;> linarith only [bQ]
      _ = (4 * C₁ + 4) / Q := by field_simp; ring)
    linarith only [u, l]
  refine (Finset.expect_le_expect fun t _ => up t).trans ?_
  rw [Finset.expect_sub_distrib, Fintype.expect_const]
  have errors : (4 * C₁ + 4) / Q + (C₂ * w * (b * η + e) + Q * Q * ∑ p ∈ fin.toFinset with Q ^ (4 * a) ≤ p.1, log p / p) ≤ K / Q := by
    calc _ ≤ (4 * C₁ + 4) / Q + (C₂ * Q ^ 7 * ((Q ^ 8)⁻¹ + (Q ^ 8)⁻¹) + Q * Q * (2 / Q ^ 3)) := by
          gcongr _ + (_ * ?_ * (?_ + ?_) + _ * ?_); exacts [width.2, bη.trans (inv_anti₀ (by positivity) (pw (by omega)))]
      _ = (4 * C₁ + 2 * C₂ + 6 : ℕ) / Q := by push_cast; field_simp; ring
      _ ≤ _ := by gcongr; omega
  linarith only [low, errors, mul_le_mul_of_nonneg_right b2 ε0,
    mul_le_of_le_one_right (show 0 ≤ δ + 2 * ε by positivity) (β₀.η_le.trans (by norm_num))]

end FiniteCoverTheory.Isolation.Dither
