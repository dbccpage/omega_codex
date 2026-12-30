import Gln.GaussianModel.FiniteCovers.GenericPrime.Arithmetic.FrobeniusDenominators
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Growth

noncomputable section
namespace FiniteCoverTheory.Generic.PrimeWeightArithmetic
open GaussianFoundations Isolation Integers Jumps Set Real Filter
variable {Z : Flow} {S : Setting Z} {E : Subfield ℝ} [NumberField E] {O : Set Nat.Primes} {C C' K K' : ℝ} {z : Z}

variable (S) in
def Near (C K : ℝ) (z : Z) : Prop := S.f z ≠ 0 → ∀ σ : ℂ →+* ℂ, ∃ T, C⁻¹ ≤ weight T ∧
  ∀ q ∈ T, Z.pos z - log q ∈ Icc (1 / 2) C ∧ ∃ g ∈ S.values q, ‖σ (S.f z)‖ ≤ K * ‖σ g‖

theorem Near.mono (h : Near S C K z) (pos : 0 < C) (l : C ≤ C') (k : K ≤ K') : Near S C' K' z := fun nz σ =>
  (h nz σ).imp fun _ ⟨a, b⟩ => ⟨(inv_anti₀ pos l).trans a, fun q m =>
    (b q m).imp (.imp_right (·.trans l)) (.imp fun _ => .imp_right (·.trans (by gcongr)))⟩

theorem exists_scale {B x : ℝ} (one : 1 ≤ B) (nz : x ≠ 0) (σ : ℂ →+* ℂ) :
    ∃ χ : ℝ →ₗ[ℚ] ℝ, NearInt (B⁻¹ ^ 4) (χ x - B⁻¹) ∧ ∀ g, ¬NearInt (B⁻¹ ^ 4) (χ g) → ‖σ x‖ ≤ B ^ 4 * ‖σ g‖ := by
  have nz : σ x ≠ 0 := by simpa
  refine ⟨.mulLeft ℚ B⁻¹ ∘ₗ Poles.conjForm σ (σ x)⁻¹, ⟨0, ?_⟩, fun g no => le_of_not_ge fun l => no ⟨0, ?_⟩⟩ <;>
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Poles.conjForm_apply, Int.cast_zero, sub_zero]
  · rw [inv_mul_cancel₀ nz, Complex.one_re, mul_one, sub_self, abs_zero]; positivity
  calc _ ≤ 1 * ‖(σ x)⁻¹ * σ g‖ := by
        rw [abs_mul, abs_of_pos (a := B⁻¹) (by positivity)]; gcongr; exacts [inv_le_one_of_one_le₀ one, Complex.abs_re_le_norm _]
    _ ≤ _ := by rwa [one_mul, norm_mul, norm_inv, inv_mul_le_iff₀' (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)]

theorem sparse_of_eventually {A : Set Nat.Primes} (h : ∀ᶠ X in atTop, {p ∈ A | log p ≤ X}.ncard ≤ exp (X / 8)) : Sparse A := by
  obtain ⟨X₀, h⟩ := eventually_atTop.1 h
  refine ⟨exp |X₀|, fun X => ?_⟩
  rw [← exp_add]
  obtain l | l := le_total X₀ X
  · exact (h X l).trans (by simp)
  · exact (count_mono X (fun _ m => m) fun _ m => m.2).trans ((ncard_log_le X).trans (by gcongr; linarith [le_abs_self X₀, abs_nonneg X₀]))

namespace Cleared
variable (h : Cleared S E O)
include h

theorem sum_log_primes_not_near_le : ∃ C ≥ 1, ∀ᶠ t : ℕ in atTop, ∀ N ≥ t, ∀ Q ≥ C, log Q ≤ N → ((N ^ 2 : ℕ) ≤ Q ∨ 2 * Q ^ S.C * log N ≤ t) → ∀ T : Finset Nat.Primes,
    (∀ p ∈ T, p ∈ S.Λ.good ∧ ∃ z, S.Λ.IsPower p z ∧ C ≤ Z.pos z ∧ Fits S E O z N ∧ ¬Near S C ((2 ^ t) ^ 4) z) → ∑ p ∈ T, log p ≤ Q ^ S.C := by
  classical
  obtain ⟨b, Cb, level⟩ := h.level
  have hb := S.rules.two_le.trans Cb
  have δ0 := tolerance_pos₂ (two_pos.trans_le hb)
  obtain ⟨C, one, l₁, l₂, l₃, l₄, odd⟩ := ((eventually_ge_atTop (1 : ℝ)).and <| (eventually_ge_atTop (b : ℝ)).and <| (eventually_ge_atTop (b ^ 8 * 1 : ℝ)).and <|
    (eventually_ge_atTop (exp (b ^ 8 * 1))).and <| (eventually_ge_atTop (toleranceBound b / 2)⁻¹).and <|
      eventually_forall_ge_atTop.2 (weight_sparse h.ordinary.sparse (b ^ 8 * 1))).exists
  refine ⟨C, one, ?_⟩
  filter_upwards [level (.regular hb one_pos) rfl, h.pushes (two_pos.trans_le hb), eventually_ge_atTop (b ^ S.C)] with t level push big N l Q lQ QN long T k
  have L := level N l
  replace long := long.imp_right (L.long (one_le_pow₀ (one.trans lQ)))
  refine S.isolated_one hb one_pos L.cap L.tame L.strong Cb (big.trans (l.trans ((Nat.le_self_pow two_ne_zero N).trans Nat.lt_two_pow_self.le)))
    (l₁.trans lQ) (by linarith) (l₃.trans lQ) (L.high QN) (.inr (long.imp_right (·.1))) T fun p m => ?_
  obtain ⟨good, z, w, far, fit, no⟩ := k p m
  obtain ⟨nz, σ, no⟩ := (Classical.not_imp.1 no).imp_right not_forall.1
  obtain ⟨χ, own, small⟩ := exists_scale (one_le_pow₀ one_le_two (n := t)) nz σ
  obtain ⟨s, a, le, own, others⟩ := push N l z fit χ own
  obtain ⟨U, u, odd⟩ := odd _ far
  let V : Finset Nat.Primes := {q ∈ below (Z.pos z) | Z.pos z - log q ∈ Icc (1 / 2) C ∧ ∃ g ∈ S.values q, ‖σ (S.f z)‖ ≤ (2 ^ t) ^ 4 * ‖σ g‖}
  have v : weight V ≤ C⁻¹ := le_of_not_ge fun l => no ⟨V, l, fun q m => (Finset.mem_filter.1 m).2⟩
  refine ⟨good, z, w, L.high fit.pos, _, by simp, le, .inr (long.imp_right (·.2 s a)), own, U ∪ V, .inl ((weight_union U V).trans ?_), fun q no r => ?_⟩
  · rw [min_self]; linarith [inv_anti₀ (by positivity) far, inv_le_of_inv_le₀ (by positivity) l₄]
  rw [Finset.notMem_union] at no
  exact others q ⟨by_contra fun m => no.1 (odd q m (by rw [abs_sub_comm, abs_of_pos (by linarith [r.1])]; exact r.2)), by linarith [r.1],
    fun g v => by_contra fun k => no.2 (Finset.mem_filter.2 ⟨mem_below.2 (by linarith [r.1]), ⟨r.1, r.2.trans l₂⟩, g, v, small g k⟩)⟩

theorem first : ∃ O, Cleared S E O ∧ ∃ C ≥ 1, ∀ p ∈ O, p ∈ S.Λ.good → C ≤ log p → ∀ z, IsConj (S.Λ.cls p) z → Near S C C z := by
  obtain ⟨C, one, few⟩ := h.sum_log_primes_not_near_le
  obtain ⟨t, few⟩ := few.exists
  obtain ⟨A, ht⟩ := height_le_pow h.ordinary 2
  obtain ⟨D, D0, dvd⟩ := h.den
  refine ⟨_, ⟨h.field, h.descends, discard h.ordinary (sparse_of_eventually (A :=
    {p ∈ O | p ∈ S.Λ.good ∧ C ≤ log p ∧ ∃ z, IsConj (S.Λ.cls p) z ∧ ¬Near S C ((2 ^ t) ^ 4) z}) ?_), D, D0, fun q m => dvd q m.1⟩,
    max C ((2 ^ t) ^ 4), le_max_of_le_left one, fun p m good l z c =>
      .mono (by_contra fun no => m.2 ⟨m.1, good, le_of_max_le_left l, z, c, no⟩) (one_pos.trans_le one) (le_max_left ..) (le_max_right ..)⟩
  filter_upwards [ht, eventually_ge_atTop C, eventually_ge_atTop (t : ℝ), eventually_forall_ge_atTop.2 (log_pow_le 2 1),
    pow_lt_exp (2 * 4 ^ S.C) ((A + 1) * 2 * S.C) (c := 8) (by norm_num)] with X ht lC lt small big
  have X1 := one.le.trans lC
  have a : X ^ A ≤ ⌈X ^ (A + 1)⌉₊ := (pow_le_pow_right₀ X1 A.le_succ).trans (Nat.le_ceil _)
  have b : X ≤ ⌈X ^ (A + 1)⌉₊ := (le_self_pow₀ X1 A.succ_ne_zero).trans (Nat.le_ceil _)
  have c := Nat.ceil_le_two_mul (a := X ^ (A + 1)) (by linarith [one_le_pow₀ X1 (n := A + 1)])
  generalize ⌈X ^ (A + 1)⌉₊ = N at a b c
  refine (ncard_le_of_sum (Jumps.finite X fun _ m => m.2) fun T sub => few N (mod_cast lt.trans b) (N ^ 2) (by nlinarith)
    (by simpa using small N b) (.inl (by simp)) T fun p m => ?_).trans (le_trans ?_ big.le)
  · obtain ⟨⟨m, good, far, z, c, no⟩, l⟩ := sub p m
    have e := pos_of_isConj c
    have v := S.mem_values.2 ⟨good, z, c, rfl⟩
    exact ⟨good, z, Local.isPower_of_isConj c, e ▸ far, ⟨h.field.mem v, by linarith, (ht p m (by linarith) _ v).trans a,
      fun q m l g v => (ht q m (by linarith) g v).trans a⟩, no⟩
  · rw [pow_mul, pow_mul, mul_assoc, ← mul_pow]; gcongr; nlinarith

theorem second : ∃ C ≥ 1, ∀ᶠ p in cofinite, ∀ ε > 0, ∀ᶠ z in far S p, Near S C (exp (ε * Z.pos z)) z := by
  obtain ⟨C, one, few⟩ := h.sum_log_primes_not_near_le
  refine ⟨C, one, ?_⟩
  filter_upwards [S.Λ.eventually_good, of_prime (eventually_gt_atTop (C ^ S.C))] with p good big ε pos
  obtain ⟨M, M0, word⟩ := h.exists_word good
  filter_upwards [word ε pos (few.and (of_nat ((eventually_ge_atTop (log C)).and (log_pow_le (2 * C ^ S.C * M) 1)))), far_isPower,
    of_far (eventually_ge_atTop C)] with z ⟨t, ⟨few, lC, long⟩, le, fit⟩ w l
  refine .mono (by_contra fun no => big.not_ge ?_) (one_pos.trans_le one) le_rfl le
  simpa using few _ (Nat.le_self_pow M0 t) C le_rfl (lC.trans (mod_cast Nat.le_self_pow M0 t)) (.inr (by rw [Nat.cast_pow, log_pow]; linarith)) {p}
    fun q m => Finset.mem_singleton.1 m ▸ ⟨good, z, w, l, fit, no⟩

theorem growth : ∃ O, Cleared S E O ∧ ∃ C ≥ 0, ∀ σ : ℂ →+* ℂ, ∃ K ≥ 0, ∀ q ∈ O, ∀ g ∈ S.values q, ‖σ g‖ ≤ K * exp (C * log q) := by
  obtain ⟨O, h, C, one, near⟩ := h.first
  obtain ⟨X, odd⟩ := eventually_atTop.1 ((eventually_gt_atTop C).and (weight_sparse h.ordinary.sparse C))
  have l := log_nonneg one
  refine ⟨O, h, 2 * log C, by positivity, fun σ => ?_⟩
  obtain ⟨K, K0, small⟩ := ((eventually_ge_atTop 0).and (exists_bound S.values (‖σ ·‖) X)).exists
  suffices ∀ n : ℕ, ∀ q ∈ O, log q ≤ n / 2 → ∀ g ∈ S.values q, ‖σ g‖ ≤ K * exp (2 * log C * log q) from
    ⟨K, K0, fun q m => this ⌈2 * log q⌉₊ q m (by linarith [Nat.le_ceil (2 * log q)])⟩
  intro n
  induction n with
  | zero => intro q _ b; exact absurd (log_prime_pos q) (by simpa using b)
  | succ n ih =>
  intro p m le g v
  obtain a | a := le_total (log p) X
  · exact (small p a g v).trans (le_mul_of_one_le_right K0 (one_le_exp (by positivity)))
  obtain ⟨big, U, u, odd⟩ := odd _ a
  obtain ⟨good, z, c, rfl⟩ := S.mem_values.1 v
  by_cases nz : S.f z = 0
  · simp only [nz, Complex.ofReal_zero, map_zero, norm_zero]; positivity
  obtain ⟨T, w, k⟩ := near p m good big.le z c nz σ
  obtain ⟨q, mem, no⟩ := Finset.not_subset.1 fun s => (w.trans ((weight_mono s).trans u)).not_gt (inv_strictAnti₀ (by positivity) big)
  obtain ⟨⟨r₁, r₂⟩, g, v, b⟩ := pos_of_isConj c ▸ k q mem
  have m : q ∈ O := by_contra fun m => no (odd q m (abs_le.2 ⟨by linarith, by linarith⟩))
  calc _ ≤ C * (K * exp (2 * log C * log q)) := b.trans (by gcongr; exact ih q m (by push_cast at le; linarith) g v)
    _ = K * exp (2 * log C * (log q + 1 / 2)) := by
      rw [show 2 * log C * (log q + 1 / 2) = 2 * log C * log q + log C by ring, exp_add, exp_log (by positivity)]; ring
    _ ≤ _ := by gcongr; linarith

theorem growth_powers {σ : ℂ →+* ℂ} (C0 : 0 ≤ C) (le : ∀ q ∈ O, ∀ g ∈ S.values q, ‖σ g‖ ≤ K * exp (C * log q)) {p} (good : p ∈ S.Λ.good) {ε} (pos : 0 < ε) :
    ∀ᶠ z in far S p, ‖σ (S.f z)‖ ≤ exp ((C * (1 + ε) + 2 * ε) * Z.pos z) := by
  filter_upwards [h.eventually_character_not_isolating_power good pos, of_far ((tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop pos)).eventually_ge_atTop K)]
    with z ⟨B, one, small, eventually_character_not_isolating_power⟩ (big : K ≤ exp (ε * Z.pos z))
  by_cases nz : S.f z = 0
  · simp [nz, exp_nonneg]
  obtain ⟨χ, own, k⟩ := exists_scale one nz σ
  obtain ⟨q, m, l, g, v, no⟩ := eventually_character_not_isolating_power χ own
  calc _ ≤ exp (ε * Z.pos z) * (exp (ε * Z.pos z) * exp (C * ((1 + ε) * Z.pos z))) := (k g no).trans (by gcongr; exact (le q m g v).trans (by gcongr))
    _ = _ := by rw [← exp_add, ← exp_add]; ring_nf

theorem notIsolated (cls : ∀ x y, IsConj x y → S.f x = S.f y) (σ : ℂ →+* ℂ) : ∃ C, NotIsolated C fun p r => ‖σ (S.f (S.Λ.cls p ^ r))‖ := by
  obtain ⟨C₂, two, second⟩ := h.second
  obtain ⟨O, h, C₁, one, first⟩ := h.first
  obtain ⟨C₀, pos, zero⟩ := exists_typical_zero
  obtain ⟨C, l₀, l₁, l₂⟩ := ((eventually_ge_atTop C₀).and ((eventually_ge_atTop C₁).and (eventually_ge_atTop C₂))).exists
  have key {K z} (K0 : 0 < K) (near : Near S C K z) : Typical C (fun q => ‖σ (S.f (S.Λ.cls q ^ 1))‖) (Z.pos z) (‖σ (S.f z)‖ / K) ∨ Z.pos z < 0 := by
    refine (le_or_gt 0 (Z.pos z)).imp_left fun z0 => ?_
    by_cases nz : S.f z = 0
    · exact (zero _ (fun _ => norm_nonneg _) _ z0).mono pos l₀ (by simp [nz])
    obtain ⟨T, w, k⟩ := near nz σ
    refine ⟨T, fun q m => ?_, w⟩
    obtain ⟨r, g, v, b⟩ := k q m
    obtain ⟨-, y, c, rfl⟩ := S.mem_values.1 v
    exact ⟨abs_le.2 ⟨by linarith [r.2], by linarith [r.1]⟩, by simpa only [pow_one, cls _ _ c, div_le_iff₀' K0]⟩
  refine ⟨C, pos.trans_le l₀, fun ε ε0 => ?_, second.mono fun p k ε ε0 => ?_⟩
  · obtain ⟨X, bad⟩ := ((eventually_cofinite.1 S.Λ.eventually_good).image fun p : Nat.Primes => log p).bddAbove
    filter_upwards [weight_sparse h.ordinary.sparse 1, eventually_ge_atTop ε⁻¹, eventually_gt_atTop (X + 1), eventually_ge_atTop (C₁ + 1)]
      with ξ ⟨U, u, odd⟩ a b c s k
    refine (weight_mono fun p m => odd p (fun o => (k p m).2 ?_) (k p m).1).trans (u.trans (inv_le_of_inv_le₀ ε0 a))
    have l := (abs_le.1 (k p m).1).1
    have near := first p o (by_contra fun no => by linarith [bad ⟨p, no, rfl⟩]) (by linarith) _ (.refl _)
    simpa [S.Λ.pos_cls, (log_prime_pos p).not_gt] using key (pos.trans_le l₀) (near.mono (by linarith) l₁ l₁)
  have P0 := log_prime_pos p
  filter_upwards [far_out (k (ε / log p) (by positivity))] with r k
  have := key (exp_pos _) ((k _ (.refl _)).mono (by linarith) l₂ le_rfl)
  rw [pos_of_isConj_pow (.refl _), show ε / log p * (r * log p) = ε * r by field_simp] at this
  exact this.resolve_right (not_lt.2 (by positivity))

end Cleared
end FiniteCoverTheory.Generic.PrimeWeightArithmetic
