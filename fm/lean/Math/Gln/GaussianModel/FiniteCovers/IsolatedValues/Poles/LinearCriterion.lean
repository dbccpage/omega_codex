import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.RegularComb
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Words.Defs

namespace FiniteCoverTheory.Isolation
open GaussianFoundations Set Real Filter Module
variable {Z : Flow} (S : Setting Z) {K : Type} [Field K] [Algebra ℝ K] {k : Subfield K}

theorem Comb.eventually_bounded (c : Comb) : ∀ᶠ Q in atTop, c.Bounded Q := by
  have low {x : ℝ} (h : 0 < x) : ∀ᶠ Q : ℝ in atTop, Q⁻¹ ≤ x := tendsto_inv_atTop_zero.eventually_le_const h
  filter_upwards [eventually_ge_atTop (2 * c.b + 2 : ℝ), eventually_ge_atTop (c.J : ℝ), low c.ℓ_pos,
    eventually_all.2 fun i => (low (c.h_pos i)).and (eventually_ge_atTop (c.h i)), eventually_all.2 fun i => eventually_ge_atTop (exp |c.ξ i|)]
    with Q a b d e f using ⟨a, b, d, e, f⟩

theorem Setting.eventually_values {α : Type*} {l : Filter α} {P : Nat.Primes → ℝ → α → Prop} (X : ℝ)
    (h : ∀ q, ∀ g ∈ S.values q, ∀ᶠ w in l, P q g w) : ∀ᶠ w in l, ∀ q : Nat.Primes, log q ≤ X → ∀ g ∈ S.values q, P q g w :=
  (finite_log_le X).eventually_all.2 fun q _ => (eventually_all_finset _).2 (h q)

theorem Nearly.of_le {g e : ℝ} {V U : Submodule k K} (pos : 0 ≤ e) (h : ∀ y ∈ V, g • y ∈ U) : Nearly g V U e :=
  ⟨⊥, ⟨inferInstance, by simpa⟩, by simpa⟩

theorem DimLE.weaken {e e' : ℝ} {U : Submodule k K} (h : DimLE U e) (l : e ≤ e') : DimLE U e' := ⟨h.1, h.2.trans l⟩

theorem Nearly.weaken {g e e' : ℝ} {V U : Submodule k K} (h : Nearly g V U e) (l : e ≤ e') : Nearly g V U e' := h.imp fun _ => .imp_left (·.weaken l)

namespace Realises
variable {C L R₀ R : ℕ} {V : ℕ → Submodule k K} {l : Filter (Words k)} (h : Realises C V L R₀ R l) {c : Comb} {e Q : ℝ}
include h

theorem pos : 0 < C ∧ 0 < R₀ ∧ 0 < R := by
  have := h.neBot
  obtain ⟨w, ⟨a, b, -, -, d⟩, c, -, n, -⟩ := (h.levels.and (h.long 1 le_rfl)).exists
  have := c.pos
  refine ⟨?_, ?_, ?_⟩ <;> refine Nat.pos_of_ne_zero ?_ <;> rintro rfl <;> simp only [Nat.cast_zero, zero_mul, mul_zero] at b d <;> linarith

theorem level_ge (Q : ℝ) : ∀ᶠ w : Words k in l, Q ≤ w.n := (h.long (max 1 Q) (le_max_left ..)).mono fun _ a => le_of_max_le_right a.2.2.1

theorem silent_of_le {j U} {g δ : ℝ} (le : ∀ y ∈ V j, g • y ∈ U) (pos : 0 < δ) :
    ∀ᶠ w : Words k in l, (w.read j).Silent (δ * (w.read 0).cap) (w.kill U) g := h.silent (e := 0) (.of_le (by simp) le) (by simpa)

theorem strong (large : S.C ≤ c.b) : ∀ᶠ w : Words k in l, (S.C * C * R : ℝ)⁻¹ ≤ S.strength c (w.read 0) w.n := by
  obtain ⟨Q, b⟩ := c.eventually_bounded.exists
  have two := S.rules.two_le
  obtain ⟨_, -, _⟩ := h.pos
  filter_upwards [h.levels, h.long S.C (by norm_cast; omega), h.level_ge (S.C * S.a * log Q)] with w v ⟨ch, lo, n, _⟩ q
  have p := ch.pos
  have := p.trans_le ch.le
  obtain ⟨_, -, -, full⟩ := (lo 0 L.zero_le).resolve_left p.ne'
  refine le_trans ?_ (S.rules.lemma71 large (mod_cast n) b q p full)
  calc _ = (w.read 0).cap / (S.C * (C * R * (w.read 0).cap)) := by field_simp
    _ ≤ _ := by gcongr; exact v.2.2.2.2

theorem strong_of_sweep (large : S.C ≤ c.b) (b : c.Bounded Q) (le : C * R ≤ Q) {U} (dim : DimLE U (R₀ * finrank k (V 0))) (small : C * e < (S.C : ℝ)⁻¹)
    (few : ∀ X ∈ Icc 0 (S.C * log Q),
      {q : Nat.Primes | log q ≤ X ∧ ∃ g ∈ S.values q, ¬Nearly g (V 0) U (e * finrank k (V 0))}.ncard ≤ Q * exp (X / 4)) :
    ∀ᶠ w : Words k in l, (S.C * C * R₀ : ℝ)⁻¹ ≤ S.strength c (w.read 0) w.n := by
  have two := S.rules.two_le
  obtain ⟨_, _, _⟩ := h.pos
  filter_upwards [h.levels, h.long (Q ^ S.C) (one_le_pow₀ (by linarith [b.six_le])), h.sweep dim, S.eventually_values (S.C * log Q)
    fun q g _ => eventually_imp_distrib_left.2 fun n : Nearly g (V 0) U (e * finrank k (V 0)) => h.silent n small]
    with w ⟨a, a', tame, d, d'⟩ ⟨ch, lo, _, t, t'⟩ ⟨s, near, kill⟩ silent
  have p := ch.pos
  have := p.trans_le a
  refine le_trans ?_ (S.rules.proposition81Long s large ⟨p, a⟩ tame (lo 0 L.zero_le) d b (d'.trans (by gcongr)) t t' near fun x ⟨x1, xQ⟩ => ?_)
  · calc _ = (w.read 0).cap / (S.C * (C * R₀ * (w.read 0).cap)) := by field_simp
      _ ≤ _ := by gcongr
  have x0 : 0 < x := by linarith
  have lx : log x ≤ S.C * log Q := by rw [← log_pow]; exact log_le_log x0 xQ
  rw [rpow_def_of_pos x0, mul_one_div]
  refine le_trans (Nat.cast_le.2 (ncard_le_ncard (fun q m => ?_) ((finite_log_le (log x)).subset fun _ => And.left))) (few _ ⟨log_nonneg x1, lx⟩)
  have lq : log q ≤ log x := log_le_log (mod_cast q.2.pos) m.2
  obtain ⟨g, v, no⟩ := S.mem_loud_iff_exists_not_silent.1 m.1
  exact ⟨lq, g, v, fun n => no ((silent q (lq.trans lx) g v n).weaken (inv_mul_eq_div ..).le kill)⟩

theorem isolated (anti : Antitone V) {b : ℕ} (hb : 2 ≤ b) {s : ℝ} (hs : 0 < s) (Cb : S.C ≤ b) (bQ : b ≤ Q) (sQ : s⁻¹ ≤ Q) (eQ : exp (b ^ 8 * s) ≤ Q)
    (strong : ∀ᶠ w : Words k in l, S.C * L / b ≤ S.strength (.regular hb hs) (w.read 0) w.n) (small : C * e < toleranceBound b) (T : Finset Nat.Primes)
    (iso : ∀ p ∈ T, ∃ g ∈ S.values p, ∀ j < L, ∃ U, DimLE U (R * finrank k (V 0)) ∧ (∀ y ∈ V j, g • y ∈ U ↔ y ∈ V (j + 1)) ∧
      ∃ E : Set Nat.Primes, E.Finite ∧ E.ncard ≤ 2 * exp (log p / 2) ∧ ∀ q ∉ E, ∀ g' ∈ S.values q,
        (log q ≤ log p - s / 2 → Nearly g' (V j) U (e * finrank k (V 0))) ∧
        (log q - log p ∈ Icc (s / 2) (b ^ 8 * s) → Nearly g' (V (j + 1)) U (e * finrank k (V 0)))) : ∑ p ∈ T, log p ≤ Q ^ S.C := by
  have := h.neBot
  have b1 : (1 : ℝ) ≤ b := by norm_cast; omega
  have t0 : 0 < toleranceBound b := tolerance_pos₂ (by omega)
  have key : ∀ p ∈ T, ∀ᶠ w : Words k in l, p ∈ S.Λ.good ∧ ∃ z, S.Λ.IsPower p z ∧ S.C * S.a * Z.pos z ≤ w.n ∧ ∀ j < L, ∃ u : Push,
      Isolates S.Λ S.f b s w.n (toleranceBound b * (w.read 0).cap) (w.read j) (w.read (j + 1)) z u ∧ (S.a = 0 ∨ w.n ≤ Q ∨ u.IsLong w.n (Q ^ S.C)) := by
    intro p m
    obtain ⟨g, v, iso⟩ := iso p m
    obtain ⟨good, z, c, rfl⟩ := S.mem_values.1 v
    refine ((h.level_ge (S.C * S.a * Z.pos z)).and ((finite_Iio L).eventually_all.2 fun j lt => ?_)).mono fun w a => ⟨good, z, Local.isPower_of_isConj c, a⟩
    obtain ⟨U, dim, iff, E, fin, few, near⟩ := iso j lt
    have si (i) := S.eventually_values (log p + b ^ 8 * s) fun q g _ =>
      eventually_imp_distrib_left.2 fun n : Nearly g (V i) U (e * finrank k (V 0)) => h.silent n small
    filter_upwards [h.audible dim (fun y m => (iff y m).1) (Q ^ S.C) _ t0, h.silent_of_le (fun y m => (iff y (anti j.le_succ m)).2 m) t0, si j, si (j + 1)]
      with w ⟨u, long, ent, sm, kill, aud⟩ own early late
    refine ⟨u, ⟨ent, sm, aud, own.weaken le_rfl kill, fin.toFinset, ?_⟩, .inr (.inr long)⟩
    simp only [pos_of_isConj c, Finite.mem_toFinset, ← ncard_eq_toFinset_card E fin]
    refine ⟨.inr few, fun q m r => ?_, fun q m r => ?_⟩ <;> obtain ⟨g, v, no⟩ := S.mem_loud_iff_exists_not_silent.1 m <;> by_contra out
    · exact no ((early q (by linarith [r.1, r.2]) g v ((near q out g v).1 (by linarith [r.1]))).weaken le_rfl kill)
    · exact no ((late q (by linarith [r.2]) g v ((near q out g v).2 r)).weaken le_rfl kill)
  refine (eventually_const (f := l)).1 ?_
  filter_upwards [(eventually_all_finset T).2 key, strong, h.long (b ^ 8) (one_le_pow₀ b1), h.long (Q ^ S.C) (one_le_pow₀ (b1.trans bQ)),
    h.level_ge (b ^ S.C), h.level_ge (S.C * S.a * log Q)] with w key strong ch lo n n'
  exact S.rules.proposition74 hb hs ch.1 strong Cb (le_trans (mod_cast n) Nat.lt_two_pow_self.le) bQ sQ eQ n' (.inr (.inr fun j lt => lo.2.1 j lt.le)) T key

end Realises

theorem Realisable.single {C R : ℕ} (h : Realisable k C) {V : Submodule k K} (dim : 0 < finrank k V) (pos : 0 < R) :
    ∃ (W : ℕ → Submodule k K) (l : _), W 0 = V ∧ W 1 = ⊥ ∧ Antitone W ∧ Realises C W 1 R R l := by
  have anti : Antitone fun j : ℕ => if j = 0 then V else ⊥ := antitone_nat_of_succ_le (by simp)
  obtain ⟨l, r⟩ := h _ 1 R R anti rfl dim pos le_rfl
  exact ⟨_, l, rfl, rfl, anti, r⟩

theorem Setting.linear_one (K : Type) [Field K] [Algebra ℝ K] (C₀ : ℕ) {R : ℕ} (pos : 0 < R) : ∃ C : ℝ, ∃ e > (0 : ℝ), ∀ k : Subfield K, Realisable k C₀ →
    ∀ V : Submodule k K, 0 < finrank k V → ∀ s ≥ (1 : ℝ), ∀ T : Finset Nat.Primes,
    (∀ p ∈ T, ∃ g ∈ S.values p, ∃ U, DimLE U (R * finrank k V) ∧ (∀ y ∈ V, g • y ∈ U → y = 0) ∧
      {q : Nat.Primes | log q ≤ log p - s ∧ ∃ g ∈ S.values q, ¬Nearly g V U (e * finrank k V)}.ncard ≤ exp (log p / 2)) → ∑ p ∈ T, log p ≤ exp (C * s) := by
  obtain ⟨b, hb, Cb, large⟩ : ∃ b, 2 ≤ b ∧ S.C ≤ b ∧ S.C * (S.C * C₀ * R) ≤ b := ⟨2 + S.C + S.C * (S.C * C₀ * R), by omega⟩
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt (tolerance_pos₂ (b := b) (by omega)) (C₀ : ℝ)
  refine ⟨S.C * (b ^ 8 * 2), e, e0, fun k real V dim s s1 T iso => ?_⟩
  obtain ⟨W, l, rfl, bot, anti, h⟩ := real.single dim pos
  have b1 : (1 : ℝ) ≤ b := by norm_cast; omega
  have hs : 0 < 2 * s := by linarith
  have bQ : b ≤ exp (b ^ 8 * (2 * s)) := by
    have := le_self_pow₀ b1 (n := 8) (by norm_num)
    nlinarith [add_one_le_exp (b ^ 8 * (2 * s))]
  refine (h.isolated S anti hb hs Cb bQ ((inv_le_one_of_one_le₀ (by linarith)).trans (b1.trans bQ)) le_rfl
    ((h.strong S (c := .regular hb hs) Cb).mono fun w => le_trans ?_) small T fun p m => ?_).trans_eq (by rw [← exp_nat_mul]; ring_nf)
  · have := S.rules.two_le
    have := h.pos.1
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; norm_cast; simpa
  obtain ⟨g, v, U, dim, only, few⟩ := iso p m
  refine ⟨g, v, fun j lt => ?_⟩
  obtain rfl : j = 0 := by omega
  rw [zero_add, bot]
  refine ⟨U, dim, fun y m => ⟨only y m, fun e => by simp [show y = 0 from e]⟩, _, (finite_log_le _).subset fun _ => And.left,
    few.trans (le_mul_of_one_le_left (exp_nonneg _) one_le_two), fun q out g v => ⟨fun r => ?_, fun _ => .of_le (by positivity) (by simp)⟩⟩
  by_contra no; exact out ⟨show log q ≤ log p - s by linarith, g, v, no⟩

theorem Setting.linear_power {C₀ : ℕ} (real : Realisable k C₀) (U : Submodule k K) [FiniteDimensional k U]
    (sparse : Sparse {q | ∃ g ∈ S.values q, algebraMap ℝ K g ∉ U}) {p} (good : p ∈ S.Λ.good) :
    ∀ᶠ r : ℕ in atTop, ∀ z, IsConj (S.Λ.cls p ^ r) z → algebraMap ℝ K (S.f z) ∈ U := by
  have one : finrank k (k ∙ (1 : K)) = 1 := finrank_span_singleton one_ne_zero
  obtain ⟨W, l, top, bot, anti, h⟩ := real.single (V := k ∙ 1) (by omega) (finrank k U).succ_pos
  obtain ⟨b, Cb, large⟩ : ∃ b, S.C ≤ b ∧ S.C * (S.C * C₀ * (finrank k U).succ) ≤ b := ⟨_, le_max_left .., le_max_right ..⟩
  have two := S.rules.two_le
  have b0 : 0 < b := by omega
  obtain ⟨c, Q, rfl, Q0, rule⟩ := S.rules.proposition75.wide p good b Cb
  obtain ⟨A, few⟩ := sparse
  filter_upwards [eventually_ge_atTop Q, (tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (log_prime_pos p)).atTop_div_const four_pos)).eventually_ge_atTop A] with r rQ rA z conj
  rw [Function.comp_apply, ← pos_of_isConj_pow conj] at rA
  by_contra out
  have := h.neBot
  have only : ∀ y ∈ W 0, S.f z • y ∈ U → y ∈ W (0 + 1) := fun y m u => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (top ▸ m)
    by_cases e : a = 0
    · simp [e]
    rw [smul_comm, U.smul_mem_iff e, ← Algebra.algebraMap_eq_smul_one] at u; exact (out u).elim
  have all {g : ℝ} (u : algebraMap ℝ K g ∈ U) : ∀ y ∈ W 0, g • y ∈ U := fun y m => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (top ▸ m)
    rw [smul_comm, ← Algebra.algebraMap_eq_smul_one]; exact U.smul_mem _ u
  refine (eventually_const (f := l)).1 ?_
  filter_upwards [h.audible ⟨‹_›, by rw [top, one]; simp⟩ only Q _ (tolerance_pos₂ b0), h.strong S Cb, h.long Q (mod_cast Q0), h.level_ge (S.C * S.a * Z.pos z),
    S.eventually_values (2 * Z.pos z) fun q g _ => eventually_imp_distrib_left.2 fun u : algebraMap ℝ K g ∈ U => h.silent_of_le (all u) (tolerance_pos₂ b0)]
    with w ⟨u, long, ent, sm, kill, aud⟩ strong ⟨ch, lo, n, _⟩ n' silent
  refine rule r rQ conj (mod_cast n) n' ⟨ch.pos, ch.le⟩ (ch.tame 0 zero_le_one) (.inr ⟨lo 0 zero_le_one, long⟩) (le_trans ?_ strong)
    (by simpa [ch.last] using ent) sm ?_ aud
  · have := h.pos.1
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; norm_cast; simpa using large
  · refine le_trans (Nat.cast_le.2 (ncard_le_ncard (fun q m => ?_) ((finite_log_le _).subset fun _ => And.right))) ((few (2 * Z.pos z)).trans ?_)
    · obtain ⟨g, v, no⟩ := S.mem_loud_iff_exists_not_silent.1 m.1
      exact ⟨⟨g, v, fun u => no ((silent q m.2 g v u).weaken le_rfl kill)⟩, m.2⟩
    · rw [show Z.pos z / 2 = Z.pos z / 4 + 2 * Z.pos z / 8 by ring, exp_add]; gcongr

end FiniteCoverTheory.Isolation
