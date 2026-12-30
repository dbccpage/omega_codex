import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.DigitChain
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.HighDigits

namespace FiniteCoverTheory.Isolation
open GaussianFoundations Set Real Filter
variable {Z : Flow} {S : Setting Z} {E : Subfield ℝ} [NumberField E] {O : Set Nat.Primes}

namespace Integers

theorem low_ordinary (h : S.Over E) (o : Ordinary S.values (height E) O) {c : ℝ} (pos : 0 < c) :
    ∀ᶠ X in atTop, ∃ V, Low E (exp (2 * X) / c) V ∧ ∀ q ∈ O, log q ≤ X + 1 → ∀ g ∈ S.values q, g ∈ V := by
  obtain ⟨A, ht⟩ := height_le_pow o 2
  filter_upwards [ht, pow_le_exp (c * exp 1 * S.V) A, eventually_ge_atTop 1] with X ht le one
  have fin : {q ∈ O | log q ≤ X + 1}.Finite := (finite_log_le _).subset fun _ m => m.2
  refine ⟨fin.toFinset.biUnion S.values, low_finset E (H := X ^ A) (fun g m => ?_) ?_,
    fun q m l g v => Finset.mem_biUnion.2 ⟨q, fin.mem_toFinset.2 ⟨m, l⟩, v⟩⟩
  · obtain ⟨q, m, v⟩ := Finset.mem_biUnion.1 m
    obtain ⟨m, l⟩ := fin.mem_toFinset.1 m
    exact ⟨h.mem v, ht q m (by linarith) g v⟩
  have few : fin.toFinset.card ≤ exp (X + 1) := by
    rw [← ncard_eq_toFinset_card _ fin]
    exact le_trans (Nat.cast_le.2 (ncard_le_ncard (fun _ m => m.2) (finite_log_le _))) (ncard_log_le _)
  have card := Nat.cast_le (α := ℝ).2 (Finset.card_biUnion_le_card_mul fin.toFinset _ _ fun q _ => S.card_values q)
  calc _ ≤ exp (X + 1) * S.V * X ^ A := by gcongr ?_ * _; refine card.trans ?_; push_cast; gcongr
    _ = exp X * (c * exp 1 * S.V * X ^ A) / c := by rw [exp_add]; field_simp
    _ ≤ _ := by rw [two_mul, exp_add]; gcongr

def HasJumpProperties (S : Setting Z) (O : Set Nat.Primes) (D P : ℕ) (X s : ℝ) (p : Nat.Primes) : Prop :=
  p ∈ O ∧ log p ∈ Icc (X / 8) X ∧ (∃ g ∈ S.values p, PartDvd P (den g) (D * P) ∧ PartDvd P (D * P) (den g)) ∧
    {q ∈ O | log q ≤ log p + s ∧ ∃ g ∈ S.values q, ¬PartDvd P (den g) (if log q < log p then D else D * P)}.ncard ≤ exp (log p / 2)

theorem exists_isolates (sparse : Sparse Oᶜ) : ∃ C : ℕ, ∀ᶠ X in atTop, ∀ G ≥ 1, ∀ V, Low E G V → (∀ q ∈ O, log q ≤ X + 1 → ∀ g ∈ S.values q, g ∈ V) →
    ∀ {D P L n b : ℕ} [NeZero P] {s η : ℝ} {p}, 0 < D → 2 ≤ P → 0 < s → b ^ 8 * s ≤ 1 → HasJumpProperties S O D P X (b ^ 8 * s) p → 0 ≤ η →
    P ^ (L + 1) * exp (-G) ≤ min (1 / 4) (η ^ 2) → P * exp (C * G) ≤ 2 ^ (n / 2 : ℝ) →
    p ∈ S.Λ.good ∧ ∃ z, S.Λ.IsPower p z ∧ ∀ j < L, ∃ u, Isolates S.Λ S.f b s n η (digits P L j) (digits P L (j + 1)) z u := by
  obtain ⟨C, part⟩ := exists_part E
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_id.atTop_div_const (r := (8 : ℝ)) (by norm_num)).eventually
    (eventually_forall_ge_atTop.2 ((sparse_le sparse).and (eventually_ge_atTop 1)))]
  intro X rare G G1 V low mem D P L n b _ s η p d two hs s1 ⟨op, ⟨p1, p2⟩, ⟨g, v, d1, d2⟩, few⟩ pos fine small
  obtain ⟨rare, one⟩ := rare _ p1
  have m := mem p op (by linarith) g v
  obtain ⟨good, z, conj, rfl⟩ := S.mem_values.1 v
  refine ⟨good, z, Local.isPower_of_isConj conj, fun j lt => ?_⟩
  obtain ⟨u, size, near, parts⟩ := part G G1 V low D P j d two _ m d1 d2
  refine ⟨.times P u, ?_, fun (x : Unit → Fin P) => le_trans ?_ small, audible_digits lt near pos fine,
    silent_digits lt (parts 1 _ m (by rwa [pow_one])) pos fine, ?_⟩
  · rw [cap_digits lt.le, cap_digits lt, Push.entropy_times]; push_cast; ring
  · change |(x () : ℕ) * u| ≤ _
    rw [abs_mul, Nat.abs_cast]; gcongr; exact (x ()).2.le
  rw [pos_of_isConj conj]
  set A := {q ∈ O | log q ≤ log p + b ^ 8 * s ∧ ∃ g ∈ S.values q, ¬PartDvd P (den g) (if log q < log p then D else D * P)}
  have fA : A.Finite := (finite_log_le _).subset fun _ m => m.2.1
  have fin : (A ∪ {q ∈ Oᶜ | log q ≤ 2 * log p}).Finite := fA.union ((finite_log_le _).subset fun _ m => m.2)
  have out {q g} (n : q ∉ fin.toFinset) (v : g ∈ S.values q) (l : log q ≤ log p + b ^ 8 * s) :
      g ∈ V ∧ PartDvd P (den g) (if log q < log p then D else D * P) := by
    rw [fin.mem_toFinset] at n
    have oq : q ∈ O := by_contra fun c => n (.inr ⟨c, by linarith⟩)
    exact ⟨mem q oq (by linarith) g v, by_contra fun c => n (.inl ⟨oq, l, g, v, c⟩)⟩
  refine ⟨fin.toFinset, .inr ?_, fun q m ⟨r1, r2⟩ => by_contra fun n => ?_, fun q m ⟨r1, r2⟩ => by_contra fun n => ?_⟩
  · rw [← ncard_eq_toFinset_card _ fin]
    refine (Nat.cast_le.2 (ncard_union_le ..)).trans ?_
    rw [Nat.cast_add]; linarith
  all_goals
    obtain ⟨g, v, loud⟩ := S.mem_loud_iff_exists_not_silent.1 m
    obtain ⟨m, dvd⟩ := out n v (by linarith)
  · exact loud (silent_digits lt.le (parts 0 g m (by simpa [show log q < log p by linarith] using dvd)) pos fine)
  · exact loud (silent_digits lt (parts 1 g m (by simpa [show ¬log q < log p by linarith] using dvd)) pos fine)

theorem hasJumpProperties_le (h : S.Over E) (a : S.a = 0) (o : Ordinary S.values (height E) O) (N : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ {D P L b : ℕ} [NeZero P] {s Q : ℝ} (hb : 2 ≤ b) (hs : 0 < s), 0 < D → 2 ≤ P → b ^ 8 * s ≤ 1 → L * log P ∈ Icc 1 (X ^ N) → b ^ 8 ≤ X ^ N →
    S.C * L / b ≤ S.strength (.regular hb hs) (.lead (P ^ L)) ⌊exp (2 * X)⌋₊ → S.C ≤ b → b ≤ Q → s⁻¹ ≤ Q → exp (b ^ 8 * s) ≤ Q →
    ∀ T : Finset Nat.Primes, (∀ p ∈ T, HasJumpProperties S O D P X (b ^ 8 * s) p) → ∑ p ∈ T, log p ≤ Q ^ S.C := by
  obtain ⟨C, iso⟩ := exists_isolates (S := S) (E := E) o.sparse
  filter_upwards [iso, low_ordinary h o (c := 4 * C + 5) (by positivity), pow_le_exp ((4 * C + 5) * (S.C + 4)) N, eventually_ge_atTop 0]
  intro X iso ⟨V, low, mem⟩ big X0 D P L b _ s Q hb hs d two s1 ⟨u1, u2⟩ bY strong Cb q1 q2 q3 T all
  have b2 : (2 : ℝ) ≤ b := mod_cast hb
  have b8 : (b : ℝ) ≤ b ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have YG : (S.C + 4) * X ^ N ≤ exp (2 * X) / (4 * C + 5) := by
    rw [le_div_iff₀ (by positivity)]; linarith [exp_le_exp.2 (show X ≤ 2 * X by linarith)]
  have Gn : (4 * C + 5) * (exp (2 * X) / (4 * C + 5)) < ⌊exp (2 * X)⌋₊ + 1 := by
    rw [mul_div_cancel₀ _ (by positivity)]; exact Nat.lt_floor_add_one _
  clear big
  generalize exp (2 * X) / (4 * C + 5) = G, ⌊exp (2 * X)⌋₊ = n, X ^ N = Y at *
  have Y2 : 2 ≤ Y := by linarith
  have CY : 0 ≤ S.C * Y := by positivity
  have G1 : 1 ≤ G := by linarith
  have CG : 0 ≤ C * G := by positivity
  have eY : Y ≤ exp Y := by linarith [add_one_le_exp Y]
  have top : exp (G + C * G) ≤ 2 ^ (n / 2 : ℝ) := by
    rw [rpow_def_of_pos two_pos, exp_le_exp]; linarith [mul_le_mul_of_nonneg_left half_le_log_two n.cast_nonneg]
  have lP : log P ≤ Y := le_trans (le_mul_of_one_le_left (log_natCast_nonneg P) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (by rintro rfl; norm_num at u1)))) u2
  have eta : Y⁻¹ ≤ toleranceBound b * (digits P L 0).cap :=
    (inv_anti₀ (by positivity) bY).trans (le_mul_of_one_le_right (tolerance_pos₂ (by omega)).le (by simpa using u1))
  have chain : IsChain (digits P L) L n (toleranceBound b) := by
    refine isChain_digits (by linarith) (by linarith) (le_trans ?_ eta)
    rw [rpow_neg two_pos.le]; field_simp; linarith [add_one_le_exp (G + C * G)]
  have fine : P ^ (L + 1) * exp (-G) ≤ Y⁻¹ ^ 2 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (exp_ne_zero _), log_pow, log_pow, log_inv, log_exp]
    push_cast; linarith [log_le_self (x := Y) (by linarith)]
  refine S.rules.proposition74 hb hs chain strong Cb ?_ q1 q2 q3 (by simp [a]) (.inl a) T fun p m => ?_
  · rify
    calc _ ≤ exp Y ^ S.C := by gcongr; linarith
      _ ≤ _ := le_trans (by rw [← exp_nat_mul, exp_le_exp]; linarith) top
      _ ≤ _ := by rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  obtain ⟨good, z, power, iso⟩ := iso G G1 V low mem (L := L) (n := n) d two hs s1 (all p m) (le_trans (by positivity) eta)
    (fine.trans (le_min (le_trans (b := 2⁻¹ ^ 2) (by gcongr) (by norm_num)) (by gcongr)))
    (le_trans (by rw [exp_add]; gcongr; exact (log_le_iff_le_exp (by positivity)).1 (by linarith)) top)
  exact ⟨good, z, power, by simp [a], fun j l => (iso j l).imp fun _ i => ⟨i, .inl a⟩⟩

end Integers
open Integers

theorem Setting.Over.secondJumpProperty_log (h : S.Over E) (a : S.a = 0) {O} (o : Ordinary S.values (height E) O) : SecondJumpProperty S.values O den fun d => log d := by
  obtain ⟨K, K1, ς, pos, strong⟩ := two_ranges h a o
  obtain ⟨b, Cb, big⟩ := ((eventually_ge_atTop S.C).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (S.C / ς))).exists
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (b * K) one_lt_two
  obtain ⟨w, hw⟩ : ∃ w, w = (e + 1) * 8 + 1 := ⟨_, rfl⟩
  refine ⟨w * S.C, fun M => ?_⟩
  obtain ⟨N, n1, n2⟩ := exists_ge_ge (M + 1) ((M + M + 1) * w * 9)
  filter_upwards [strong M N, hasJumpProperties_le h a o N, eventually_ge_atTop 4, eventually_ge_atTop (2 * K)]
  intro X strong main X4 XK D P H s d p0 p1 root PH HX ⟨s0, s1⟩ degs T all
  have : NeZero P := ⟨p0⟩
  have two : 2 ≤ P := by rw [Nat.isUnit_iff] at p1; omega
  have half : 1 / 2 ≤ log P := half_le_log_two.trans (log_le_log two_pos (mod_cast two))
  have X1 : 1 ≤ X := by linarith
  have H1 : 1 ≤ H := by by_contra! l; linarith [pow_le_one₀ (n := M) (by linarith) l.le]
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  obtain ⟨L, u1, u2⟩ : ∃ L : ℕ, K * H ≤ L * log P ∧ L * log P ≤ 2 * K * H := by
    refine ⟨⌈K * H / log P⌉₊, (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _), ?_⟩
    have := (lt_div_iff₀ (by positivity)).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (a := K * H / log P) (by positivity)))
    nlinarith only [this, PH, K1, H1]
  have U1 := (one_le_mul_of_one_le_of_one_le K1 H1).trans u1
  have L0 : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; norm_num at U1)
  have UX : L * log P ≤ X ^ N := u2.trans (le_trans (by rw [pow_succ']; gcongr) (pow_le_pow_right₀ X1 n1))
  have CbL := Cb.trans (Nat.le_mul_of_pos_right b L0)
  have hb := S.rules.two_le.trans CbL
  have b0 : 0 < b := by have := S.rules.two_le; omega
  have sR : 2 * s⁻¹ ≤ 2 * H / (s * log P) := by field_simp; exact PH
  have LR : L ≤ K * (2 * H / (s * log P)) := by field_simp; nlinarith only [u2, s1, U1]
  have RX : 2 * H / (s * log P) ≤ X ^ (M + M + 1) := calc
    _ ≤ 2 * X ^ M / ((X ^ M)⁻¹ * (1 / 2)) := by gcongr
    _ = X ^ (M + M) * 4 := by field_simp; ring
    _ ≤ _ := by rw [pow_succ]; gcongr
  generalize 2 * H / (s * log P) = R at *
  have si := one_le_inv₀ sp |>.2 s1
  have R2 : 2 ≤ R := by linarith
  have bR : ((b * L : ℕ) : ℝ) ≤ R ^ (e + 1) := calc
    _ ≤ b * K * R := by rw [Nat.cast_mul, mul_assoc]; gcongr
    _ ≤ _ := by rw [pow_succ]; gcongr ?_ * _; exact he.le.trans (by gcongr)
  have hs : 0 < s / (b * L : ℕ) ^ 8 := by positivity
  have eq : (b * L : ℕ) ^ 8 * (s / (b * L : ℕ) ^ 8) = s := mul_div_cancel₀ _ (by positivity)
  have q1 : (b * L : ℕ) ≤ R ^ w := bR.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have q2 : (s / (b * L : ℕ) ^ 8)⁻¹ ≤ R ^ w := by rw [inv_div, div_eq_mul_inv, hw, pow_succ R, pow_mul]; gcongr; linarith
  have q3 : exp ((b * L : ℕ) ^ 8 * (s / (b * L : ℕ) ^ 8)) ≤ R ^ w := by
    refine le_trans ?_ (pow_le_pow_right₀ (m := 2) (by linarith) (by omega))
    rw [eq, ← le_log_iff_exp_le (by positivity), log_pow]; push_cast; linarith [half_le_log_two, log_le_log two_pos R2]
  have bounded := (Comb.regular_bounded_pow hb hs q1 q2 q3).weaken (le_trans (by rw [pow_mul, pow_mul]; gcongr) (pow_le_pow_right₀ X1 n2))
  rw [pow_mul]
  refine main (L := L) hb hs (Nat.pos_of_ne_zero d) two (eq.trans_le s1) ⟨U1, UX⟩ (by rw [← Nat.cast_pow]; exact bounded.J)
    (le_trans ?_ (strong H _ _ H1 root (by rw [Nat.cast_pow, log_pow]; exact ⟨u1, UX⟩) bounded CbL fun q m l => degs q m ⟨l.1, l.2.trans ?_⟩))
    CbL q1 q2 q3 T (by rw [eq]; exact all)
  · rw [Nat.cast_mul, mul_div_mul_right _ _ (by positivity)]; rwa [div_le_comm₀ (by positivity) pos]
  · rw [Nat.cast_mul]; gcongr; exact_mod_cast (by omega : 2 ≤ w)

end FiniteCoverTheory.Isolation
