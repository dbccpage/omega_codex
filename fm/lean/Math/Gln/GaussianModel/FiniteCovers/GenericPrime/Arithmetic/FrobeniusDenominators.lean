import Gln.GaussianModel.FiniteCovers.GenericPrime.Arithmetic.LargePoles
import Gln.GaussianModel.FiniteCovers.GenericPrime.Arithmetic.ExceptionalPrimes

noncomputable section
namespace FiniteCoverTheory.Generic.PrimeWeightArithmetic
open GaussianFoundations Isolation Integers Jumps Set Real Filter
variable {Z : Flow} (S : Setting Z) (E : Subfield ℝ) [NumberField E] (O : Set Nat.Primes)

structure Cleared : Prop where
  field : S.Over E
  descends : Descends S E
  ordinary : Ordinary S.values (height E) O
  den : ∃ D > 0, ∀ q ∈ O, ∀ g ∈ S.values q, den g ∣ D

def Pushes (b t N : ℕ) (g : ℝ) (W : Set Nat.Primes) : Prop := ∃ s, |s| ≤ 4 ^ N ^ 2 ∧ (∀ x, |(Push.times (2 ^ t) s).u x| ≤ 2 ^ ((N ^ 2 : ℕ) / 2 : ℝ)) ∧
  (ReadingData.lead (2 ^ t)).Audible (toleranceBound b * (ReadingData.lead (2 ^ t)).cap) (.times (2 ^ t) s) g ∧
  ∀ q ∈ W, ∀ g ∈ S.values q, (ReadingData.lead (2 ^ t)).Silent (toleranceBound b * (ReadingData.lead (2 ^ t)).cap) (range (Push.times (2 ^ t) s).u) g

structure Level (c : Comb) (t N : ℕ) : Prop where
  strong : S.C / c.b ≤ S.strength c (.lead (2 ^ t)) (N ^ 2)
  cap : (ReadingData.lead (2 ^ t)).cap ∈ Ioc 0 ((N ^ 2 : ℕ) : ℝ)
  tame : (ReadingData.lead (2 ^ t)).Tame (N ^ 2)
  high {x : ℝ} : x ≤ N → S.C * S.a * x ≤ (N ^ 2 : ℕ)
  long {Q : ℝ} : 1 ≤ Q → 2 * Q * log N ≤ t →
    (ReadingData.lead (2 ^ t)).IsLong (N ^ 2) Q ∧ ∀ s, |s| ≤ 4 ^ N ^ 2 → (Push.times (2 ^ t) s).IsLong (N ^ 2) Q

structure Fits (z : Z) (N : ℕ) : Prop where
  mem : S.f z ∈ E
  pos : Z.pos z ≤ N
  own : height E (S.f z) ≤ N
  others : ∀ q ∈ O, log q ≤ 2 * Z.pos z → ∀ g ∈ S.values q, height E g ≤ N

def far (p : Nat.Primes) : Filter Z := comap Z.pos atTop ⊓ 𝓟 {z | S.Λ.IsPower p z}

variable {S E O} {p : Nat.Primes}

theorem of_far {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) : ∀ᶠ z in far S p, P (Z.pos z) := (h.comap _).filter_mono inf_le_left

theorem far_isPower : ∀ᶠ z in far S p, S.Λ.IsPower p z := mem_inf_of_right (mem_principal_self _)

theorem far_out {P : Z → Prop} (h : ∀ᶠ z in far S p, P z) : ∀ᶠ r : ℕ in atTop, ∀ z, IsConj (S.Λ.cls p ^ r) z → P z := by
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (log_prime_pos p)).eventually (eventually_comap.1 (eventually_inf_principal.1 h)),
    eventually_gt_atTop 0] with r h pos z c using h z (pos_of_isConj_pow c) ⟨r, pos, c⟩

theorem discard (o : Ordinary S.values (height E) O) {U} (h : Sparse U) : Ordinary S.values (height E) (O \ U) := by
  obtain ⟨⟨A, a⟩, le⟩ := o
  obtain ⟨B, b⟩ := h
  refine ⟨⟨A + B, fun X => ?_⟩, le.imp fun _ h p m => h p m.1⟩
  refine (ncard_le_add (Jumps.finite _ fun _ m => m.2) (Jumps.finite _ fun _ m => m.2) ?_).trans ((add_le_add (a X) (b X)).trans (add_mul ..).ge)
  exact fun p m => (not_and_or.1 m.1).imp (⟨·, m.2⟩) (⟨not_not.1 ·, m.2⟩)

theorem exists_cleared (h : S.Over E) (o : Ordinary S.values (height E) O) (d : Descends S E) (t : Twisted S) : ∃ O, Cleared S E O := by
  obtain ⟨D, pos, few⟩ := lemma61 h o fun _ => exists_short_den h o d t
  exact ⟨_, h, d, discard o ⟨1, fun X => (few X).trans (one_mul _).ge⟩, D, pos, fun q m g v => by_contra fun no => m.2 ⟨m.1, g, v, no⟩⟩

namespace Cleared
variable (h : Cleared S E O)
include h

theorem level : ∃ b ≥ S.C, ∀ c : Comb, c.b = b → ∀ᶠ t in atTop, ∀ N ≥ t, Level S c t N := by
  obtain ⟨D, D0, dvd⟩ := h.den
  obtain ⟨C, ς, pos, strong⟩ := lemma63 h.field h.ordinary h.descends D0 dvd
  obtain ⟨b, l₁, l₂, l₃⟩ := ((eventually_ge_atTop S.C).and ((eventually_ge_atTop C).and (of_nat (eventually_ge_atTop (S.C / ς))))).exists
  refine ⟨b, l₁, ?_⟩
  rintro c rfl
  filter_upwards [strong c l₂, eventually_ge_atTop C, eventually_ge_atTop 8, eventually_ge_atTop (S.C * S.a)] with t strong lC big la N l
  have le : 8 * t ≤ N ^ 2 := by nlinarith
  have le' : 8 * t ≤ ((N ^ 2 : ℕ) : ℝ) := mod_cast le
  have t0 : (0 : ℝ) < t := mod_cast by omega
  obtain ⟨c₁, c₂⟩ := log_two_pow t
  refine ⟨((div_le_comm₀ pos (mod_cast two_pos.trans_le c.two_le)).1 l₃).trans (strong _ (by nlinarith)),
    by rw [ReadingData.cap_word]; constructor <;> linarith, tame_lead (by linarith), fun {x} k => ?_, fun {Q} one k => ?_⟩
  · exact le_trans (b := (S.C * S.a * N : ℝ)) (by gcongr) (mod_cast by nlinarith)
  have k : Q * log (N ^ 2 : ℕ) ≤ t := by rw [Nat.cast_pow, log_pow]; push_cast; linarith
  exact ⟨ReadingData.isLong_lead one k (by omega), fun s => Push.isLong_times k (by omega)⟩

theorem pushes {b : ℕ} (b0 : 0 < b) : ∀ᶠ t : ℕ in atTop, ∀ N ≥ t, ∀ z, Fits S E O z N → ∀ χ : ℝ →ₗ[ℚ] ℝ, NearInt ((2 ^ t)⁻¹ ^ 4) (χ (S.f z) - (2 ^ t)⁻¹) →
    Pushes S b t N (S.f z) {q ∈ O | log q ≤ 2 * Z.pos z ∧ ∀ g ∈ S.values q, NearInt ((2 ^ t)⁻¹ ^ 4) (χ g)} := by
  obtain ⟨D, D0, dvd⟩ := h.den
  obtain ⟨C, push⟩ := exists_push E
  filter_upwards [of_nat (eventually_ge_atTop (log D)), of_nat (eventually_ge_atTop (2 * C : ℝ)), of_nat (eventually_ge_atTop (2 / toleranceBound b)),
    of_nat (eventually_ge_atTop 1), eventually_ne_atTop 0] with t lD lC lb one nz N l z fit χ own
  have l : (t : ℝ) ≤ N := mod_cast l
  obtain ⟨c₁, c₂⟩ := log_two_pow t
  obtain ⟨s, a, small, k⟩ := push _ (by linarith) _ (low_insert fit.mem fit.own D0 (lD.trans l)) (2 ^ t) (N ^ 2) (Nat.le_self_pow nz 2)
    (by linarith) (by push_cast; nlinarith) χ
  have big : 1 ≤ toleranceBound b * (ReadingData.lead (2 ^ t)).cap := by rw [ReadingData.cap_word]; nlinarith [(div_le_iff₀ (tolerance_pos₂ b0)).1 lb, tolerance_pos₂ b0]
  exact ⟨s, a, small, (k _ (mem_insert ..) _ _ (.inl ⟨le_rfl, big⟩)).1 (by push_cast; exact own), fun q ⟨m, l, near⟩ g v =>
    (k g (.inr ⟨h.field.mem v, fit.others q m l g v, dvd q m g v⟩) _ _ (.inl ⟨le_rfl, big⟩)).2 (by push_cast; exact near g v)⟩

variable (good : p ∈ S.Λ.good)
include good

theorem not_pushes : ∃ b ≥ 2, ∃ X, ∀ M ≠ 0, ∀ᶠ t : ℕ in atTop, ∀ z, S.Λ.IsPower p z → X ≤ Z.pos z → Z.pos z ≤ (t ^ M : ℕ) →
    ∀ W, Pushes S b t (t ^ M) (S.f z) W → ∃ q ∈ O, log q ≤ Z.pos z + X ∧ q ∉ W := by
  obtain ⟨b, Cb, level⟩ := h.level
  obtain ⟨c, Q, rfl, Q0, rule⟩ := S.rules.proposition75 p good b Cb
  obtain ⟨X, big⟩ := eventually_atTop.1 ((eventually_ge_atTop (Q * log p)).and (sparse_le h.ordinary.sparse))
  have QX := (big X le_rfl).1
  refine ⟨c.b, c.two_le, X, fun M M0 => ?_⟩
  filter_upwards [level c rfl, eventually_ge_atTop Q, of_nat (log_pow_le (2 * Q * M) 1)]
    with t level lQ long z ⟨r, r0, conj⟩ ge le W ⟨s, a, small, own, others⟩
  obtain ⟨big, few⟩ := big _ ge
  have L := level _ (Nat.le_self_pow M0 t)
  have long := L.long (Q := Q) (mod_cast Q0) (by rw [Nat.cast_pow, log_pow]; linarith)
  by_contra! all
  refine rule r (Nat.cast_le.1 (le_of_mul_le_mul_right (pos_of_isConj_pow conj ▸ big) (log_prime_pos p))) conj
    (lQ.trans ((Nat.le_self_pow M0 t).trans (Nat.le_self_pow two_ne_zero _))) (L.high le) L.cap L.tame (.inr ⟨long.1, long.2 s a⟩) L.strong
    (by simp) small ((count_mono _ (fun _ m => m.2) ?_).trans few) own
  rintro q ⟨m, l⟩
  obtain ⟨g, v, no⟩ := S.mem_loud_iff_exists_not_silent.1 m
  exact ⟨fun m => no (others q (all q m (by linarith)) g v), by linarith⟩

theorem height_powers : ∃ A : ℕ, ∀ᶠ z in far S p, height E (S.f z) ≤ Z.pos z ^ A := by
  obtain ⟨b, hb, X, no⟩ := h.not_pushes good
  obtain ⟨A, ht⟩ := height_le_pow h.ordinary 2
  obtain ⟨C, jump⟩ := exists_jump E
  obtain ⟨t₀, no⟩ := eventually_atTop.1 ((eventually_ge_atTop C).and (no 1 one_ne_zero))
  have δ0 := tolerance_pos₂ (two_pos.trans_le hb)
  refine ⟨A + 2, ?_⟩
  filter_upwards [far_isPower, of_far ht, of_far (eventually_ge_atTop X), of_far (eventually_ge_atTop (t₀ : ℝ)), of_far (eventually_ge_atTop 30),
    of_far (eventually_ge_atTop (6 / toleranceBound b))] with z w ht lX l₀ big lb
  by_contra! high
  have one : 1 ≤ Z.pos z ^ A := one_le_pow₀ (by linarith)
  rw [pow_add] at high
  generalize Z.pos z ^ A = Y at ht high one
  have l₁ : Z.pos z ≤ Z.pos z * Y := by nlinarith
  have l₂ : 30 * (Z.pos z * Y) ≤ height E (S.f z) := by nlinarith
  obtain ⟨t, mem⟩ : ∃ t : ℕ, height E (S.f z) ∈ Icc (10 * t : ℝ) (30 * t) := ⟨⌊height E (S.f z) / 10⌋₊,
    by linarith [Nat.floor_le (a := height E (S.f z) / 10) (by linarith)], by linarith [Nat.lt_floor_add_one (height E (S.f z) / 10)]⟩
  have l₃ : Z.pos z * Y ≤ t := by linarith [mem.2]
  obtain ⟨lC, no⟩ := no t (mod_cast l₀.trans (l₁.trans l₃))
  obtain ⟨s, a, small, own, others⟩ := jump t lC _ (h.field p good z w) mem ((t ^ 1) ^ 2) (by rw [pow_one, sq]; exact Nat.mul_le_mul_right t lC)
  obtain ⟨c₁, c₂⟩ := log_two_pow t
  rw [← ReadingData.cap_word (2 ^ t) (2 ^ t : ℕ)] at c₁ c₂
  have tol₁ : 3 * Y ≤ toleranceBound b * (ReadingData.lead (2 ^ t)).cap := by nlinarith [(div_le_iff₀ δ0).1 lb]
  have tol₂ : toleranceBound b * (ReadingData.lead (2 ^ t)).cap ≤ t := (mul_le_of_le_one_left (ReadingData.zero_le_cap _) (by linarith [tolerance_le_half hb])).trans c₂
  obtain ⟨q, m, l, k⟩ := no z w lX (by rw [pow_one]; linarith) {q ∈ O | log q ≤ 2 * Z.pos z}
    ⟨s, a, small, own _ (by linarith), fun q m g v => others g (h.field.mem v) _ ⟨by linarith [ht q m.1 m.2 g v], tol₂⟩⟩
  exact k ⟨m, by linarith⟩

theorem exists_word : ∃ M ≠ 0, ∀ ε > 0, ∀ ⦃P : ℕ → Prop⦄, (∀ᶠ t in atTop, P t) →
    ∀ᶠ z in far S p, ∃ t, P t ∧ (2 ^ t) ^ 4 ≤ exp (ε * Z.pos z) ∧ Fits S E O z (t ^ M) := by
  obtain ⟨A, own⟩ := h.height_powers good
  obtain ⟨B, ht⟩ := height_le_pow h.ordinary 2
  refine ⟨2 * (A + B + 1), by omega, fun ε pos P large => ?_⟩
  filter_upwards [far_isPower, own, of_far ht, of_far ((tendsto_nat_ceil_atTop.comp tendsto_sqrt_atTop).eventually large),
    of_far (tendsto_sqrt_atTop.eventually_ge_atTop (8 / ε)), of_far (eventually_ge_atTop 1)] with z w own ht large big one
  have key (j) (l : j ≤ A + B + 1) : Z.pos z ^ j ≤ (⌈√(Z.pos z)⌉₊ ^ (2 * (A + B + 1)) : ℕ) := (pow_le_pow_right₀ one l).trans <| by
    push_cast; rw [pow_mul]; gcongr; exact (sqrt_le_iff.1 (Nat.le_ceil _)).2
  refine ⟨⌈√(Z.pos z)⌉₊, large, ?_, h.field p good z w, (pow_one _).ge.trans (key 1 (by omega)), own.trans (key _ (by omega)),
    fun q m l g v => (ht q m l g v).trans (key _ (by omega))⟩
  have a := (log_two_pow _).2.trans (Nat.ceil_le_two_mul (a := √(Z.pos z)) (by linarith [one_le_sqrt.2 one]))
  rw [← log_le_iff_le_exp (by positivity), log_pow]
  push_cast at a ⊢
  nlinarith [(div_le_iff₀ pos).1 big, mul_self_sqrt (zero_le_one.trans one), sqrt_nonneg (Z.pos z)]

theorem eventually_character_not_isolating_power {ε : ℝ} (pos : 0 < ε) : ∀ᶠ z in far S p, ∃ B ≥ 1, B ^ 4 ≤ exp (ε * Z.pos z) ∧ ∀ χ : ℝ →ₗ[ℚ] ℝ, NearInt (B⁻¹ ^ 4) (χ (S.f z) - B⁻¹) →
    ∃ q ∈ O, log q ≤ (1 + ε) * Z.pos z ∧ ∃ g ∈ S.values q, ¬NearInt (B⁻¹ ^ 4) (χ g) := by
  obtain ⟨b, hb, X, no⟩ := h.not_pushes good
  obtain ⟨M, M0, word⟩ := h.exists_word good
  filter_upwards [word ε pos ((no M M0).and (h.pushes (two_pos.trans_le hb))), far_isPower, of_far (eventually_ge_atTop X),
    of_far (eventually_ge_atTop (X / ε))] with z ⟨t, ⟨no, push⟩, le, fit⟩ w l big
  refine ⟨_, one_le_pow₀ one_le_two, le, fun χ own => ?_⟩
  obtain ⟨q, m, l, k⟩ := no z w l fit.pos _ (push _ (Nat.le_self_pow M0 t) z fit χ own)
  exact ⟨q, m, by linarith [(div_le_iff₀ pos).1 big], by by_contra! a; exact k ⟨m, by linarith, a⟩⟩

theorem den_powers {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ z, IsConj (S.Λ.cls p ^ r) z → ∃ d : ℕ, 0 < d ∧ log d ≤ ε * r ∧ IsIntegral ℤ (d * S.f z) := by
  obtain ⟨D, D0, dvd⟩ := h.den
  have P0 := log_prime_pos p
  filter_upwards [far_out (far_isPower.and (h.eventually_character_not_isolating_power good (ε := ε / 2 / log p) (by positivity))), of_nat (eventually_ge_atTop (2 * log D / ε))]
    with r k big z c
  obtain ⟨w, B, one, le, eventually_character_not_isolating_power⟩ := k z c
  have mem := h.field p good z w
  have d0 := den_mul_pos D mem
  obtain ⟨χ, own, kill⟩ := exists_fraction mem D ⌊Isolation.den (D * S.f z) / B⌋₊
  refine ⟨_, mul_pos d0 D0, ?_, den_dvd_iff.1 (den_mul_dvd.1 dvd_rfl)⟩
  generalize Isolation.den (D * S.f z) = d at d0 own
  have small : d ≤ B ^ 4 := le_of_not_ge fun l => by
    obtain ⟨q, m, -, g, v, no⟩ := eventually_character_not_isolating_power χ <| near_add (y := 0) own ⟨0, le_rfl⟩ <| calc
      _ = |d / B - ⌊d / B⌋₊| / |(d : ℝ)| := by rw [← abs_div]; simp only [Int.cast_zero, sub_self, abs_zero, zero_add]; rw [abs_sub_comm]; congr 1; field_simp; ring
      _ ≤ 1 / B ^ 4 := by gcongr; exacts [Nat.abs_sub_floor_le (by positivity), l.trans (le_abs_self _)]
      _ = _ := by ring
    exact no (near_mono (kill g (dvd q m g v)) (by positivity))
  replace small := (log_le_iff_le_exp (by positivity)).2 (small.trans le)
  rw [pos_of_isConj_pow c, show ε / 2 / log p * (r * log p) = ε * r / 2 by field_simp] at small
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]; linarith [(div_le_iff₀ pos).1 big]

end Cleared
end FiniteCoverTheory.Generic.PrimeWeightArithmetic
