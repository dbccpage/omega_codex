import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.FirstJump
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.SecondJump
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Jumps.Main

namespace FiniteCoverTheory.Isolation.Setting
open GaussianFoundations Set Real Filter Integers
variable {Z : Flow} (S : Setting Z) {E : Subfield ℝ} [NumberField E]

def Matched (C : ℝ) (χ : ℝ →ₗ[ℚ] ℝ) (z : Z) : Prop := ∃ T : Finset Nat.Primes, C⁻¹ ≤ ∑ q ∈ T, log q / q ∧
  ∀ q ∈ T, Z.pos z - log q ∈ Icc (1 / 2) C ∧ ∃ g ∈ S.values q, |χ (S.f z)| ≤ C * |χ g|

theorem _root_.FiniteCoverTheory.Isolation.Integers.eventually_bounded (c : Comb) : ∀ᶠ Q in atTop, c.Bounded Q := by
  filter_upwards [eventually_ge_atTop (2 * c.b + 2 : ℝ), eventually_ge_atTop (c.J : ℝ), tendsto_inv_atTop_zero.eventually_le_const c.ℓ_pos,
    eventually_all.2 fun i => (tendsto_inv_atTop_zero.eventually_le_const (c.h_pos i)).and (eventually_ge_atTop (c.h i)),
    eventually_all.2 fun i => eventually_ge_atTop (exp |c.ξ i|)] with Q using .mk

variable {S} (h : S.Over E)
include h

theorem Over.ordinary_den (a : S.a = 0) : ∃ O, Ordinary S.values (height E) O ∧ ∃ D > 0, ∀ q ∈ O, ∀ g ∈ S.values q, den g ∣ D := by
  obtain ⟨O, o⟩ := h.firstJumpProperty_height.exists_ordinary
  obtain ⟨D, d, dvd⟩ := (h.secondJumpProperty_log a o).exists_den (fun _ _ x y => by rw [Nat.cast_mul, log_mul (mod_cast x) (mod_cast y)]) (by simp)
    (fun p m => log_prime_ge ⟨p, m.nat_prime⟩)
    (o.le.imp fun _ l q m g v => ⟨(den_pos (h.mem v)).ne', (log_den_le (h.mem v)).trans (l q m g v)⟩)
  exact ⟨O, o, D, Nat.pos_of_ne_zero d, dvd⟩

theorem Over.lemma113 (a : S.a = 0) : ∃ ς > 0, ∀ c : Comb, S.C ≤ c.b → ∀ᶠ t : ℕ in atTop, ∃ᶠ n in atTop, ς ≤ S.strength c (.lead (2 ^ t)) n := by
  obtain ⟨O, o, D, d, dvd⟩ := h.ordinary_den a
  obtain ⟨ς, pos, strong⟩ := many_ranges h a o d dvd
  exact ⟨ς, pos, fun c l => (eventually_bounded c).exists.elim (strong c l)⟩

theorem Over.push_by (a : S.a = 0) : ∃ b ≥ S.C, ∀ c : Comb, c.b = b → ∃ B > (0 : ℕ), ∀ g ∈ E, ∀ (χ : ℝ →ₗ[ℚ] ℝ) (X : ℝ) (N : ℕ),
    NearInt ((B : ℝ)⁻¹ ^ 4) (χ g - (B : ℝ)⁻¹) → ∃ n ≥ N, ∃ (k : ReadingData) (u : Push), k.cap ∈ Ioc 0 (n : ℝ) ∧ k.Tame n ∧ S.C / b ≤ S.strength c k n ∧
      u.entropy = k.cap ∧ (∀ x, |u.u x| ≤ 2 ^ (n / 2 : ℝ)) ∧ k.Audible (toleranceBound b * k.cap) u g ∧
      ∀ q : Nat.Primes, log q ≤ X → ∀ g ∈ S.values q, NearInt ((B : ℝ)⁻¹ ^ 4) (χ g) → k.Silent (toleranceBound b * k.cap) (range u.u) g := by
  obtain ⟨ς, pos, strong⟩ := h.lemma113 a
  obtain ⟨b, Cb, big⟩ := ((eventually_ge_atTop S.C).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (S.C / ς))).exists
  have b0 : 0 < b := by have := S.rules.two_le; omega
  refine ⟨b, Cb, fun c e => ?_⟩
  obtain ⟨t, strong, long⟩ := ((strong c (e ▸ Cb)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * b ^ 8 : ℝ))).exists
  have t0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) long
  obtain ⟨u1, u2⟩ := log_two_pow t
  refine ⟨2 ^ t, t.two_pow_pos, fun g m χ X N near => ?_⟩
  let V := insert g ((finite_log_le X).toFinset.biUnion S.values)
  obtain ⟨H, le⟩ := (V.image (height E)).exists_le
  have low : Low E (max (t : ℝ) (V.card * H)) V := low_finset E (fun g' v => ⟨by
    obtain rfl | v := Finset.mem_insert.1 v
    exacts [m, (Finset.mem_biUnion.1 v).elim fun _ v => h.mem v.2], le _ (Finset.mem_image_of_mem _ v)⟩) (le_max_right ..)
  obtain ⟨C, push⟩ := exists_push E
  obtain ⟨n, strong, n1, n2, n3⟩ := (strong.and_eventually ((eventually_ge_atTop N).and (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (8 * t : ℝ)).and (eventually_ge_atTop (C * max (t : ℝ) (V.card * H))))))).exists
  obtain ⟨s, -, small, push⟩ := push _ (le_max_of_le_left (Nat.one_le_cast.2 (Nat.cast_pos.1 t0))) V low (2 ^ t) n (Nat.le_self_pow (mod_cast t0.ne') 2)
    (le_max_of_le_left u2) n3 χ
  have eta : 1 ≤ toleranceBound b * (ReadingData.lead (2 ^ t)).cap := by rw [ReadingData.cap_word, toleranceBound, le_inv_mul_iff₀ (by positivity)]; linarith
  refine ⟨n, n1, .lead (2 ^ t), .times (2 ^ t) s, by rw [ReadingData.cap_word]; constructor <;> linarith, tame_lead (by linarith),
    le_trans (by rwa [div_le_comm₀ (by positivity) pos]) strong, by simp, small, (push g (Finset.mem_insert_self ..) _ _ (.inl ⟨le_rfl, eta⟩)).1 near,
    fun q l g v => (push g ?_ _ _ (.inl ⟨le_rfl, eta⟩)).2⟩
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨q, (Finite.mem_toFinset _).2 l, v⟩)

theorem Over.proposition114 (a : S.a = 0) : ∃ C ≥ 1, ∀ᶠ p in cofinite, ∀ z, S.Λ.IsPower p z → ∀ χ : ℝ →ₗ[ℚ] ℝ, χ (S.f z) ≠ 0 → S.Matched C χ z := by
  obtain ⟨b, Cb, push⟩ := h.push_by a
  have hb := S.rules.two_le.trans Cb
  have b2 : (2 : ℝ) ≤ b := mod_cast hb
  have b8 : (b : ℝ) ≤ b ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨B, pos, push⟩ := push (.regular hb one_pos) rfl
  obtain ⟨C, c1, c2⟩ := exists_ge_ge (b ^ 8 : ℝ) (B ^ 3)
  refine ⟨C, by linarith, ?_⟩
  filter_upwards [S.Λ.eventually_good, tendsto_log_prime.eventually_gt_atTop (exp (b ^ 8 * 1) ^ S.C)] with p good big z power χ ne
  obtain ⟨n, level, k, u, cap, tame, strong, ent, small, audible, silent⟩ :=
    push _ (h p good z power) ((B * χ (S.f z))⁻¹ • χ) (Z.pos z) (b ^ S.C) ⟨0, by simp [mul_right_comm _ _ (χ (S.f z)), ne]⟩
  have fin : {q : Nat.Primes | Z.pos z - log q ∈ Icc (1 / 2) C ∧ ∃ g ∈ S.values q, |χ (S.f z)| ≤ C * |χ g|}.Finite :=
    (finite_log_le (Z.pos z)).subset fun q m => show log q ≤ _ by linarith [m.1.1]
  refine ⟨fin.toFinset, ?_, fun _ => fin.mem_toFinset.1⟩
  by_contra! light
  have := add_one_le_exp (b ^ 8 * 1)
  refine big.not_ge ((Finset.sum_singleton (fun p : Nat.Primes => log p) p).ge.trans (S.isolated_one hb one_pos cap tame strong Cb
    (level.trans n.lt_two_pow_self.le) (by linarith) (by linarith) le_rfl (by simp [a]) (.inl a) {p} fun _ m => ?_))
  obtain rfl := Finset.mem_singleton.1 m
  refine ⟨good, z, power, by simp [a], u, ent, small, .inl a, audible, fin.toFinset,
    .inl (light.le.trans (by rw [min_self, mul_one, toleranceBound]; gcongr)), fun q out r g v => silent q (by linarith [r.1]) g v ⟨0, ?_⟩⟩
  have l : C * |χ g| < |χ (S.f z)| := not_le.1 fun l => out (fin.mem_toFinset.2 ⟨⟨r.1, by linarith [r.2]⟩, g, v, l⟩)
  simp only [LinearMap.smul_apply, smul_eq_mul, Int.cast_zero, sub_zero, abs_mul, abs_inv, Nat.abs_cast]
  field_simp; nlinarith only [l, c2, abs_nonneg (χ g)]

theorem Over.den_powers (a : S.a = 0) {p} (good : p ∈ S.Λ.good) : ∃ D > 0, ∀ᶠ r : ℕ in atTop, ∀ z, IsConj (S.Λ.cls p ^ r) z → den (S.f z) ∣ D := by
  obtain ⟨O, o, D, D0, dvd⟩ := h.ordinary_den a
  obtain ⟨b, Cb, push⟩ := h.push_by a
  obtain ⟨c, Q, e, -, isLocallyPushInvariant_of_bound⟩ := S.rules.proposition75.wide p good b Cb
  obtain ⟨B, pos, push⟩ := push c e
  refine ⟨(B ^ 4).factorial * D, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop Q, (tendsto_natCast_atTop_atTop.atTop_mul_const (log_prime_pos p)).eventually (sparse_le o.sparse)]
    with r big rare z conj
  have m := h p good z ⟨r, by omega, conj⟩
  have d0 := den_pos (mul_mem (natCast_mem E D) m)
  rw [den_dvd_iff, Nat.cast_mul, mul_assoc, ← den_dvd_iff]
  refine Nat.dvd_factorial d0 (le_of_not_gt fun large => ?_)
  obtain ⟨χ, kills, j, near⟩ := exists_character d0
  generalize den (D * S.f z) = d at *
  obtain ⟨i, i1, i2⟩ : ∃ i : ℤ, i ≤ (d / B : ℝ) ∧ (d / B : ℝ) < i + 1 := ⟨_, Int.floor_le _, Int.lt_floor_add_one _⟩
  obtain ⟨ψ, eq⟩ : ∃ ψ : ℝ →ₗ[ℚ] ℝ, ∀ x, ψ x = i * χ (D * x) := ⟨(i : ℝ) • χ ∘ₗ .mulLeft ℚ (D : ℝ), fun _ => rfl⟩
  obtain ⟨n, level, k, u, cap, tame, strong, ent, small, audible, silent⟩ := push _ m ψ (2 * Z.pos z) Q ⟨i * j, calc
    _ = |(i - d / B) * (d : ℝ)⁻¹| := by
      have : χ (D * S.f z) = (d : ℝ)⁻¹ + j := by linarith [abs_nonpos_iff.1 near]
      rw [eq, this]; push_cast; congr 1; field_simp; ring
    _ ≤ 1 * ((B ^ 4 : ℕ) : ℝ)⁻¹ := by rw [abs_mul, abs_inv, Nat.abs_cast]; gcongr; exact abs_le.2 ⟨by linarith, by linarith⟩
    _ = _ := by simp⟩
  refine isLocallyPushInvariant_of_bound r big.le conj level (by simp [a]) cap tame (.inl a) strong ent small ?_ audible
  rw [← pos_of_isConj_pow conj] at rare
  refine le_trans (Nat.cast_le.2 (ncard_le_ncard ?_ ((finite_log_le _).subset fun _ m => m.2))) rare
  rintro q ⟨loud, l⟩
  obtain ⟨g, v, loud⟩ := S.mem_loud_iff_exists_not_silent.1 loud
  refine ⟨fun m => loud (silent q l g v ?_), l⟩
  obtain ⟨j, near⟩ := kills _ (den_dvd_iff.1 (dvd q m g v))
  exact ⟨i * j, by simp [eq, sub_eq_zero.1 (abs_nonpos_iff.1 near)]⟩

end FiniteCoverTheory.Isolation.Setting
