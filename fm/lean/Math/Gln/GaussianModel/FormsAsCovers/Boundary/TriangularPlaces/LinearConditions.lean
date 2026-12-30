import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.DualLimits
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.PeriodBound
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.FlagDetermination

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology Submodule
variable {n k : ℕ} {P : Type} {O O' D K : Set (Fin n → 𝔸)} {φ ψ : Test (Fin n) ℝ} {t l : Fin n → Fin n → 𝔸}

structure Witness (φ : Test (Fin n) ℝ) (K : Set (Fin n → 𝔸)) (k : ℕ) : Prop where
  zero : φ 0 = 0
  nonpos : ∀ x ∉ K, φ x ≤ 0
  dirty {c : Chain n} {a b m} : k ≤ m → a ≤ b → ¬Disjoint (points c a) (triangularExceptionalSet n m) → ∫ x, φ x ∂c.fwd.green a b ≤ 0

theorem Witness.sub {K'} (h : Witness φ K k) (p : ∀ x, 0 ≤ ψ x) (z : ψ 0 = 0) (le : ∀ x ∈ K, x ∉ K' → φ x ≤ ψ x) : Witness (φ - ψ) K' k :=
  ⟨by simp [h.zero, z], fun x no => sub_nonpos.2 (by by_cases m : x ∈ K; exacts [le x m no, (h.nonpos x m).trans (p x)]), fun {c} _ _ _ l k d =>
    (integral_mono (c.fwd.integrable _ _ _) (c.fwd.integrable _ _ _) fun x => sub_le_self _ (p x)).trans (h.dirty l k d)⟩

theorem eventually_witness (c : IsCompact D) (sub : ∀ m ≥ k, triangularExceptionalSet n m ⊆ D) (p : ∀ x, 0 ≤ ψ x) (one : ∀ x ∈ D, ψ x = 1) (z : ψ 0 = 0) (z' : φ 0 = 0)
    (out : ∀ x ∉ K, φ x ≤ 0) : ∀ᶠ M : ℝ in atTop, Witness (φ - M • ψ) K k := by
  obtain ⟨V, v, add⟩ := compact_open_separated_add_right c (isOpen_lt (f := fun _ => 2⁻¹) continuous_const ψ.continuous) fun x m => by norm_num [one x m]
  obtain ⟨C, C0, near⟩ := exists_le_near v
  obtain ⟨L, L0, lip⟩ := exists_lipschitz φ
  filter_upwards [eventually_ge_atTop (2 * L / C)] with M big
  have M0 : 0 ≤ M := le_trans (by positivity) big
  refine ⟨by simp [z, z'], fun x no => sub_nonpos.2 ((out x no).trans (mul_nonneg M0 (p x))), fun {c a b m} km le d => ?_⟩
  obtain ⟨u, mu, du⟩ := not_disjoint_iff.1 d
  have q (x) : 0 ≤ 2 * ψ x := mul_nonneg two_pos.le (p x)
  have low := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg q)).1 <| (near le mu).trans <|
    ((c.fwd.integrable ψ a b).const_mul 2).measure_le_integral (.of_forall q) fun y my => by
      have := (add (add_mem_add (sub m km du) my)).out
      rw [add_neg_cancel_left] at this; linarith
  have up := (le_abs_self _).trans (lip c a b)
  rw [abs_of_nonneg (sub_nonneg.2 (bumpMass_mono c le)), c.upto_sub le] at up
  rw [integral_const_mul, ← le_div_iff₀' C0] at low
  have := integral_nonneg (f := fun x => ψ x) (μ := c.fwd.green a b) p
  grw [show ∫ x, (φ - M • ψ) x ∂_ = _ from integral_sub (g := fun x => M * ψ x) (c.fwd.integrable φ a b) ((c.fwd.integrable ψ a b).const_mul M), integral_const_mul, up, low, ← big]
  exact le_of_eq (by ring)

namespace Run
variable {R : Run n P} {a b d y s stop cut : P → ℝ} {S : Setup O O'}

variable (R O) in
def Pure (k : ℕ) (d : P → ℝ) : Prop := Disjoint (R.ball d : Set _) (O \ {0}) ∨
  ∀ m ≥ k, Disjoint (R.ball d : Set _) (triangularExceptionalSet n m) ∧ ∀ᶠ p in R.U, Disjoint (points (R.c p) (d p)) (triangularExceptionalSet n m)

theorem Pure.fine (h : R.Pure O k d) : Fine O k (R.ball d) := h.imp_right (· · · |>.1)

theorem Pure.mono {m} (h : R.Pure O k d) (l : k ≤ m) : R.Pure O m d := h.imp_right fun h i k => h i (l.trans k)

theorem NegligiblePeriods.next (h : R.NegligiblePeriods y) (std : ∀ i : Fin n, i < k → Std S.ε S.N i (t i)) (prim : Prim k t) (born : ∀ i : Fin n, i < k → t i ∈ R.ball y)
    (le : y ≤ᶠ[R.U] s) (no : ∀ᶠ p in R.U, Disjoint (points (R.c p) (s p)) (triangularExceptionalSet n k)) : R.NegligiblePeriods s := calm_of_forall_prime_not_big_period fun q pp big => by
  have q0 : (q : ℚ) ≠ 0 := mod_cast pp.ne_zero
  obtain ⟨C, C0, bound⟩ := exists_period_le n pp
  have lip {r : ℚ} (z : r ≠ 0) : ∃ C > 0, ∀ (c : Chain n) {a b}, a ≤ b → period c r b ≤ period c r a + C * (bumpMass c b - bumpMass c a) := by
    obtain ⟨C, C0, h⟩ := exists_scale_le n z
    refine ⟨C + 1, by positivity, fun c a b l => ?_⟩
    have := h c a b
    rw [abs_of_nonneg (sub_nonneg.2 (bumpMass_mono c l))] at this
    have := bumpMass_mono c l; grind [period]
  obtain ⟨A, A0, lq⟩ := lip q0
  obtain ⟨B, B0, l2⟩ := lip two_ne_zero
  obtain ⟨ε, ε0, big⟩ := (big.sub (v := fun p => (C + 1) * period (R.c p) q (y p)) fun k => h q q0 (k.of_le_mul (by positivity) (.of_forall fun _ => le_rfl))).sub
    (v := fun p => C * period (R.c p) 2 (y p)) fun k => h 2 two_ne_zero (k.of_le_mul C0 (.of_forall fun _ => le_rfl))
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt ε0 (A + C * (A + B))
  choose a eq using fun p => surjective_reparam (R.c p) (bumpMass (R.c p) (y p) + e * R.ρ p)
  have near (i : Fin n) (lt : i < k) := h.eventually_mem (b := a) ⟨e, e0, by simp [eq]⟩ (born i lt) (((std i lt).eventually S.ne).and <|
    (isClopen_integralPoints.2.preimage (f := fun x => (q : ℚ)⁻¹ • (x - t i)) (by fun_prop)).mem_nhds (by simp))
  obtain ⟨p, near, big, pos, le, no⟩ := ((eventually_all.2 fun i => eventually_imp_distrib_left.2 (near i)).and (big.and (R.pos.and (le.and no)))).exists
  choose! u hu mu using near
  dsimp only at big
  have small := mul_lt_mul_of_pos_right small pos
  have := period_nonneg (R.c p) q (y p)
  have := period_nonneg (R.c p) 2 (y p)
  obtain k | l := le_total (s p) (a p)
  · grw [lq _ le, k, eq, add_sub_cancel_left] at big
    linarith [show 0 ≤ C * (period (R.c p) q (y p) + period (R.c p) 2 (y p) + (A + B) * e * R.ρ p) by positivity]
  have ya : y p ≤ a p := (strictMono_reparam (R.c p)).le_iff_le.1 (by linarith [eq p, mul_pos e0 pos])
  have key := bound (fun i lt => (hu i lt).1.mono S.le_slack S.two) (R.whole p) (fun m int i => ?_) mu l no
  · grw [key, lq _ ya, l2 _ ya, eq, add_sub_cancel_left] at big
    linarith [show 0 ≤ A * e * R.ρ p by positivity]
  obtain ⟨z, e⟩ := prim (fun i => if h : i < k then (q : ℚ)⁻¹ * m ⟨i, h⟩ else 0) (fun i le => by simp [le.not_gt]) (by
    convert sub_mem int (sum_mem (t := .univ) fun (i : {i : Fin n // i < k}) _ => (integralVectors₃ n).zsmul_mem (hu i i.2).2 (m i)) using 1
    rw [Flag.comb, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun i no => by simp [show ¬i < k by simpa using no]) fun i => by
      rw [dite_eq_left i.2, Flag.of_t]; module).symm) i
  exact ⟨z, by qify; rw [e, dite_eq_left i.2, mul_inv_cancel_left₀ q0]⟩

variable (R stop cut) in
def Offers (K : Set (Fin n → 𝔸)) (k : ℕ) : Prop := ∃ φ : Test (Fin n) ℝ, (R.Big fun p => (R.c p).upto (cut p) φ) ∧
  (k ≠ 0 ∧ Witness φ K k ∨ φ 0 = 0 ∧ (∀ x ∉ K, φ x ≤ 0) ∧ R.Big fun p => (R.c p).upto (stop p) φ)

theorem le_total (R : Run n P) (a b : P → ℝ) : a ≤ᶠ[R.U] b ∨ b ≤ᶠ[R.U] a := R.U.eventually_or.1 (.of_forall fun _ => _root_.le_total ..)

variable (R O cut) in
def Bar (k : ℕ) (y : P → ℝ) : Prop := ∃ d, R.Far y d ∧ R.Far d cut ∧ (∀ s, s ≤ᶠ[R.U] d → R.NegligiblePeriods s) ∧ R.Pure O k d

theorem Bar.negligiblePeriods_of_le (h : R.Bar O cut k y) (l : s ≤ᶠ[R.U] y) : R.NegligiblePeriods s := have ⟨_, f, _, c, _⟩ := h; c s (l.trans f.le)

theorem Offers.exists_bar (h : R.Offers stop cut K k) (clean : R.Clean stop O) (c : IsCompact K)
    (calm : k ≠ 0 → ∀ s : P → ℝ, (∀ᶠ p in R.U, Disjoint (points (R.c p) (s p)) (triangularExceptionalSet n k)) → R.NegligiblePeriods s) : ∃ y, R.Bar O cut k y ∧ ∃ x ∈ R.ball y, x ∈ K := by
  obtain ⟨φ, big, ⟨ne, w⟩ | ⟨z, out, big'⟩⟩ := h
  · have ex (p) (l : 0 < (R.c p).upto (cut p) φ) : ∃ b ≤ cut p, (R.c p).upto b φ = (R.c p).upto (cut p) φ / 2 :=
      isPreconnected_Iic.intermediate_value_Ioc self_mem_Iic (le_principal_iff.2 (Iic_mem_atBot _)) ((R.c p).continuous_upto φ).continuousOn
        ((R.c p).tendsto_upto_atBot w.zero) ⟨half_pos l, half_le_self l.le⟩
    choose! b le half using ex
    have no (m) (km : m ≥ k) {s} (l : s ≤ᶠ[R.U] b) : ∀ᶠ p in R.U, Disjoint (points (R.c p) (s p)) (triangularExceptionalSet n m) := by
      filter_upwards [l, big.pos] with p l pos
      exact .mono_left (points_mono _ l) (not_not.1 fun d => by linarith [w.dirty km (le p pos) d, (R.c p).upto_sub (le p pos) φ, half p pos])
    obtain ⟨d, db, big'⟩ := Big.exists_far (b := b) (φ := φ) (big.of_le_mul two_pos (big.pos.mono fun p l => by linarith [half p l]))
    obtain ⟨y, yd, big'⟩ := big'.exists_far
    have calm (s) (l : s ≤ᶠ[R.U] d) := calm ne s (no k le_rfl (l.trans db.le))
    refine ⟨y, ⟨d, yd, db.trans_le (big.pos.mono le), calm, .inr fun m km => ⟨disjoint_left.2 fun x mx dx => ?_, no m km db.le⟩⟩,
      (calm y yd.le).meets_of_upto c w.zero w.nonpos big'⟩
    obtain ⟨p, ⟨u, a, b⟩, d⟩ := (((calm d .rfl).eventually_mem db mx (isOpen_triangularExceptionalSet.mem_nhds dx)).and (no m km .rfl)).exists
    exact d.notMem_of_mem_left b a
  obtain ⟨b, bs, bc, big⟩ : ∃ b, b ≤ᶠ[R.U] stop ∧ b ≤ᶠ[R.U] cut ∧ R.Big fun p => (R.c p).upto (b p) φ :=
    (R.le_total stop cut).elim (⟨_, .rfl, ·, big'⟩) (⟨_, ·, .rfl, big⟩)
  obtain ⟨d, db, big⟩ := big.exists_far
  obtain ⟨y, yd, big⟩ := big.exists_far
  have calm (s) (l : s ≤ᶠ[R.U] d) := clean.negligiblePeriods_of_clean (l.trans (db.le.trans bs))
  exact ⟨y, ⟨d, yd, db.trans_le bc, calm, .inl (disjoint_left.2 fun _ m o => o.2 (clean.eq_zero (db.trans_le bs) m o.1))⟩, (calm y yd.le).meets_of_upto c z out big⟩

variable (R S) in
structure Born (k : ℕ) (t : Fin n → Fin n → 𝔸) (y : Fin n → P → ℝ) : Prop where
  std (i : Fin n) : i < k → Std S.ε S.N i (t i)
  mem {i j : Fin n} : j < k → i ≤ j → t i ∈ R.ball (y j)
  mono {i j : Fin n} : j < k → i ≤ j → y i ≤ᶠ[R.U] y j
  bar (i : Fin n) : i < k → R.NegligiblePeriods (y i) ∧ ∃ d, R.Far (y i) d ∧ R.Pure O i d

theorem Born.prim {y} (h : R.Born S k t y) : Prim k t := prim_of_fine S.early S.ne S.two (fun i lt => (h.std i lt).mono S.le_slack dvd_rfl) fun j lt =>
  have ⟨_, _, f, p⟩ := h.bar j lt
  ⟨_, p.fine, fun _ le => ball_mono f.le (h.mem lt le)⟩

theorem exists_born {K} (clean : R.Clean stop O) (f : S.Forces k K) (h : ∀ i : Fin n, i < k → IsCompact (K i) ∧ R.Offers stop cut (K i) i) :
    ∃ t y, R.Born S k t y ∧ ∀ i : Fin n, i < k → R.Bar O cut i (y i) := by
  let Q (e : ℕ) (v : Fin n → Fin n → 𝔸) (y : Fin n → P → ℝ) := ∀ i : Fin n, i < e → v i ∈ K i ∧ v i ∈ R.ball (y i) ∧ R.Bar O cut i (y i) ∧ ∀ j ≤ i, y j ≤ᶠ[R.U] y i
  have born {e v y} (le : e ≤ k) (q : Q e v y) : ∃ t, R.Born S e t y := by
    have sub {i j : Fin n} (lt : j < e) (le : i ≤ j) : span ℚ (v '' Iic i) ≤ R.ball (y j) :=
      span_le.2 (image_subset_iff.2 fun m l => ball_mono ((q j lt).2.2.2 m (l.trans le)) (q m (by grind)).2.1)
    obtain ⟨t, -, m⟩ := S.exists_flag (k := e) (v := v) (fun i lt => f i v (fun j _ => (q j (by omega)).1) (by omega)) fun j lt =>
      have ⟨_, f, _, _, p⟩ := (q j lt).2.2.1
      p.fine.mono le_rfl ((sub lt le_rfl).trans (ball_mono f.le))
    exact ⟨t, (m · · |>.2), fun lt le => sub lt le (m _ (by omega)).1, fun lt => (q _ lt).2.2.2 _, fun i lt =>
      ⟨(q i lt).2.2.1.negligiblePeriods_of_le .rfl, (q i lt).2.2.1.imp fun _ h => ⟨h.1, h.2.2.2⟩⟩⟩
  suffices ∀ e ≤ k, ∃ v y, Q e v y from have ⟨_, y, q⟩ := this k le_rfl; (born le_rfl q).imp fun _ b => ⟨y, b, (q · · |>.2.2.1)⟩
  intro e
  induction e with
  | zero => exact fun _ => ⟨0, 0, by simp [Q]⟩
  | succ e ih =>
  intro le
  obtain ⟨v, y, q⟩ := ih (by omega)
  by_cases! lt : n ≤ e
  · exact ⟨v, y, fun i _ => q i (by omega)⟩
  obtain ⟨t, b⟩ := born (by omega) q
  have last (z : e ≠ 0) := q ⟨e - 1, by omega⟩ (Nat.sub_one_lt z)
  obtain ⟨s, bar, x, mx, kx⟩ := (h ⟨e, lt⟩ le).2.exists_bar clean (h ⟨e, lt⟩ le).1 fun z s no => (R.le_total s (y ⟨e - 1, by omega⟩)).elim (last z).2.2.1.negligiblePeriods_of_le fun l =>
    ((last z).2.2.1.negligiblePeriods_of_le .rfl).next b.std b.prim (fun i lt => b.mem (Nat.sub_one_lt z) (Nat.le_sub_one_of_lt lt)) l no
  obtain ⟨s, bar, mx, top⟩ : ∃ s, R.Bar O cut e s ∧ x ∈ R.ball s ∧ ∀ i : Fin n, i < e → y i ≤ᶠ[R.U] s := by
    by_cases! top : ∀ i : Fin n, i < e → y i ≤ᶠ[R.U] s
    · exact ⟨s, bar, mx, top⟩
    obtain ⟨i, li, no⟩ := top
    obtain ⟨-, -, ⟨d, a, b, c, p⟩, top⟩ := last (by omega)
    exact ⟨_, ⟨d, a, b, c, p.mono (e.sub_le 1)⟩, ball_mono (((R.le_total _ _).resolve_left no).trans (top i (Nat.le_sub_one_of_lt li))) mx,
      fun i lt => top i (Nat.le_sub_one_of_lt lt)⟩
  refine ⟨fun i => if i < e then v i else x, fun i => if i < e then y i else s, fun i li => ?_⟩
  by_cases old : i < e
  · simp only [old, ↓reduceIte]
    exact ⟨(q i old).1, (q i old).2.1, (q i old).2.2.1, fun j le => by rw [ite_eq_left (by omega)]; exact (q i old).2.2.2 j le⟩
  obtain rfl : i = ⟨e, lt⟩ := Fin.ext (by simp only; omega)
  simp only [lt_irrefl, ↓reduceIte]
  exact ⟨kx, mx, bar, fun j _ => by split_ifs with l; exacts [top j l, .rfl]⟩

theorem Born.long {y} (h : R.Born S n t y) : ∃ e > 0, ∀ᶠ p in R.U, Long (R.c p) S.ε S.N (e * R.ρ p) := by
  choose calm d far pure using fun i => h.bar i i.2
  choose ε pos big using far
  obtain ⟨e, e0, small⟩ := Pi.exists_forall_pos_add_lt (x := 0) fun i => half_pos (pos i)
  choose a eq using fun (m : ℝ) i p => surjective_reparam (R.c p) (bumpMass (R.c p) (y i p) + m * (e * R.ρ p))
  have mono (m) {i j} (le : i ≤ j) : a m i ≤ᶠ[R.U] a m j := (h.mono j.2 le).mono fun p l => (strictMono_reparam (R.c p)).le_iff_le.1 (by rw [eq, eq]; gcongr)
  have before {i j} (le : i ≤ j) : a 2 i ≤ᶠ[R.U] d j := (mono 2 le).trans <| by
    filter_upwards [big j, R.pos] with p l pos
    exact (strictMono_reparam (R.c p)).le_iff_le.1 (by have := small j; rw [Pi.zero_apply] at this; nlinarith [eq 2 j p])
  have mem {i j} (le : i ≤ j) : t i ∈ R.ball (d j) := ball_mono (Far.le ⟨_, pos j, big j⟩) (h.mem j.2 le)
  have clean (i : Fin n) : ∀ᶠ p in R.U, Disjoint (points (R.c p) (a 2 i p)) (triangularExceptionalSet n i) := by
    obtain no | no := pure i
    · refine (eventually_disjoint isCompact_dirty (disjoint_left.2 fun x m => ?_)).mono fun _ => .mono_right triangularExceptionalSet_subset
      exact S.notMem_dirty (fun i => h.std i i.2) no (fun _ l => mem l.le) (ball_mono (before le_rfl) m) fun j le =>
        ⟨_, (pure j).fine, ball_mono (before le) m, fun _ => mem⟩
    · exact (no i le_rfl).2.mp ((before le_rfl).mono fun _ l => .mono_left (points_mono _ l))
  refine ⟨e, e0, ?_⟩
  filter_upwards [R.pos, eventually_all.2 clean, eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 (@mono 1 i j),
    eventually_all.2 fun i => (calm i).eventually_mem (b := a 1 i) ⟨e, e0, by simp [eq]⟩ (h.mem i.2 le_rfl) ((h.std i i.2).eventually S.ne)] with p pos clean mono near
  choose u std born using near
  have lt (i) : a 1 i p < a 2 i p := (strictMono_reparam (R.c p)).lt_iff_lt.1 (by rw [eq, eq]; linarith [mul_pos e0 pos])
  refine ⟨u, _, _, ⟨std, fun i j => mono i j, lt, born, clean⟩, fun i => le_trans ?_
    (integral_le_real ((R.c p).fwd.integrates _ _) (isCompact_box 1 1) isPositiveDefiniteBump_box_one.le_one fun _ => isPositiveDefiniteBump_box_one.mem)⟩
  rw [← bumpMass_sub _ (lt i).le, eq, eq]; linarith

variable (R cut) in
def DualFlagPersists (k : ℕ) (l : Fin n → Fin n → 𝔸) : Prop := ∃ e, R.Far cut e ∧ Carries k l (R.mirror.ball (-e))

theorem Clean.calm_of_mirror_clean_of_cut_le (h : R.mirror.Clean (-cut) O') (l : cut ≤ᶠ[R.U] s) : R.NegligiblePeriods s := by
  simpa only [neg_neg] using! (h.negligiblePeriods_of_clean (a := -s) (l.mono fun _ => neg_le_neg)).mirror

theorem DualFlagPersists.top {x} (h : R.DualFlagPersists cut k l) (late : R.mirror.Clean (-cut) O') (m : x ∈ R.ball cut) : Top k l x :=
  have ⟨_, f, c⟩ := h; c.top fun _ => (late.calm_of_mirror_clean_of_cut_le .rfl).psi_eq f m

theorem DualFlagPersists.coPrim (h : R.DualFlagPersists cut k l) (late : R.mirror.Clean (-cut) O') (close : S.Close k l) : CoPrim k l :=
  have ⟨_, f, c⟩ := h; close.coPrim c (disjoint_left.2 fun _ m o => o.2 (late.eq_zero f.mirror m o.1))

theorem DualFlagPersists.exists_born {y} (h : R.DualFlagPersists cut k l) (late : R.mirror.Clean (-cut) O') (close : S.Close k l) (born : R.Born S k t y)
    (early : ∀ i : Fin n, i < k → y i ≤ᶠ[R.U] cut) (le : k ≤ n) : ∃ t y, R.Born S n t y := by
  have prim := h.coPrim late close
  obtain ⟨e, f, c⟩ := h
  obtain ⟨d, cd, de⟩ := f.exists_between
  obtain ⟨s, cs, sd⟩ := cd.exists_between
  obtain ⟨a, ca, as⟩ := cs.exists_between
  have orth (x) (m : x ∈ R.ball d) (u) := (late.calm_of_mirror_clean_of_cut_le cd.le).psi_eq (l := u) de m
  have pure : R.Pure O k d := .inr fun m km =>
    have no : Disjoint (R.ball d : Set _) (dirty n m) := disjoint_left.2 fun x mx => close.notMem_dirty (c.top (orth x mx)) km
    ⟨no.mono_right triangularExceptionalSet_subset, (eventually_disjoint isCompact_dirty no).mono fun _ => .mono_right triangularExceptionalSet_subset⟩
  have full (u) (z : ∀ x ∈ R.ball s, u ⬝ᵥ x = 0) : real u = 0 := by
    obtain ⟨r, m, ne⟩ := ((((by fun_prop : Continuous fun r : ℝ => ((r, 0) : 𝔸) • u).tendsto' 0 0 (zero_smul 𝔸 u)).eventually_mem
      (late.isOpen.mem_nhds late.zero)).filter_mono nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := {0}ᶜ))).exists
    have := congrArg real (late.eq_zero ca.mirror ((late.calm_of_mirror_clean_of_cut_le ca.le).mem_mirror (late.calm_of_mirror_clean_of_cut_le cs.le) as fun x m => by simp [dotProduct_comm x u, z x m]) m)
    rwa [real_smul, map_zero, smul_eq_zero_iff_right ne] at this
  suffices ∀ m, k ≤ m → m ≤ n → ∃ t y, R.Born S m t y ∧ ∀ i : Fin n, i < m → y i ≤ᶠ[R.U] s from have ⟨t, y, h, _⟩ := this n le le_rfl; ⟨t, y, h⟩
  refine Nat.le_induction (fun _ => ⟨t, y, born, fun i lt => (early i lt).trans cs.le⟩) fun m km ih lt => ?_
  obtain ⟨t, y, b, top⟩ := ih (by omega)
  have mt (i : Fin n) (lt : i < m) := ball_mono (top i lt) (b.mem lt le_rfl)
  obtain ⟨x, mx, e⟩ := close.exists_vector (j := ⟨m, lt⟩) c (fun x m => orth x (ball_mono sd.le m)) full km
  obtain ⟨x, mx, std⟩ := (close.mono km).exists_std (j := ⟨m, lt⟩) (prim.mono km) b.std b.prim mt
    (fun i lt => close.dot_std (c.top (orth _ (ball_mono sd.le (mt i lt)))) (b.std i lt) km lt) mx e
  refine ⟨fun i => if i < m then t i else x, fun i => if i < m then y i else s, ⟨fun i _ => ?_, fun {i j} _ le => ?_, fun {i j} _ le => ?_, fun i _ => ?_⟩, fun i _ => ?_⟩
  · split_ifs with l; exacts [b.std i l, (Fin.ext (by simp only; omega) : ⟨m, lt⟩ = i) ▸ std]
  · by_cases l : j < m
    · simpa only [l, show i < m by omega, ↓reduceIte] using b.mem l le
    · simp only [l, ↓reduceIte]; split_ifs with l; exacts [mt i l, mx]
  · by_cases l : j < m
    · simpa only [l, show i < m by omega, ↓reduceIte] using b.mono l le
    · simp only [l, ↓reduceIte]; split_ifs with l; exacts [top i l, .rfl]
  · split_ifs with l; exacts [b.bar i l, ⟨late.calm_of_mirror_clean_of_cut_le cs.le, d, sd, pure.mono (by omega)⟩]
  · dsimp only; split_ifs with l; exacts [top i l, .rfl]

end Run
end FormsAsCovers.Boundary.Bars
