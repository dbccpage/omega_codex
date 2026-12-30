import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients

private theorem e1_bin {R : Type} [CommRing R] (z : R) (i : ℕ) :
    ∃ c n : R, (1 + z) ^ i = 1 + i * z + n * z ^ 2 + c * z ^ 3 ∧ 2 * n = i * (i - 1) := by
  induction i with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨c, n, h, hn⟩ := ih
    refine ⟨c + n + c * z, n + i, ?_, ?_⟩
    · rw [pow_succ, h]; push_cast; ring
    · push_cast; linear_combination hn

private theorem e1_core {R : Type} [CommRing R] (v a d : R) (i j : ℕ)
    (h : (1 + 2 * v) ^ i * (1 + v) ^ j = (1 + v ^ 3 * d) * (1 + v ^ 2 * a)) :
    ∃ D : R, 2 * (2 * i + j) * v + ((2 * i + j) ^ 2 - (2 * i + j) - 2 * i) * v ^ 2 = 2 * v ^ 2 * a + v ^ 3 * D := by
  obtain ⟨c, n, h1, hn⟩ := e1_bin (2 * v) i
  obtain ⟨c', m, h2, hm⟩ := e1_bin v j
  rw [h1, h2] at h
  refine ⟨2 * (d * (1 + v ^ 2 * a) - (c' + 2 * i * m + 4 * n * j + 8 * c + v * (2 * i * c' + 4 * n * m + 8 * c * j)
    + v ^ 2 * (4 * n * c' + 8 * c * m) + v ^ 3 * 8 * c * c')), ?_⟩
  linear_combination 2 * h - 4 * v ^ 2 * hn - v ^ 2 * hm

private def closedUnitBallSubring₃ (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

private theorem fermat_exists_eq_pow_prime_mul_one_add (p : ℕ) [Fact p.Prime] (r : ℚ_[p]) (hr : ‖r‖ = 1) :
    ∃ a : ℚ_[p], ‖a‖ ≤ 1 ∧ r = r ^ p * (1 + p * a) := by
  let s : ℤ_[p] := ⟨r, hr.le⟩
  have h : s - s ^ p ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨b, hb⟩ := h
  have hb' : r - r ^ p = p * (b : ℚ_[p]) := by
    have := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hb
    simp only [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_natCast] at this
    exact this
  have hr0 : r ≠ 0 := by intro h0; simp [h0] at hr
  refine ⟨b / r ^ p, ?_, ?_⟩
  · rw [norm_div, norm_pow, hr, one_pow, div_one]; exact b.2
  · have : r ^ p ≠ 0 := pow_ne_zero _ hr0
    field_simp
    linear_combination hb'

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
private theorem e1_nat (n : ℕ) : ‖(n : K)‖ < 1 ↔ p ∣ n := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_natCast_lt_one_iff]

private theorem e1_unit {n : ℕ} (h : ¬ p ∣ n) : ‖(n : K)‖ = 1 :=
  le_antisymm (IsUltrametricDist.norm_natCast_le_one K n) (not_lt.1 fun h' => h ((e1_nat (p := p) n).1 h'))

private theorem e1_two (hp : p ≠ 2) : ‖(2 : K)‖ = 1 := by
  have : ¬ p ∣ 2 := fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h)
  simpa using e1_unit (K := K) this

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] K] in
private theorem e1_div {v : K} (hv0 : v ≠ 0) (hmax : ∀ t : K, ‖t‖ < 1 → ‖t‖ ≤ ‖v‖) (t : K) (ht : ‖t‖ < 1) :
    ∃ s : closedUnitBallSubring₃ K, t = v * s := by
  refine ⟨⟨t / v, ?_⟩, by field_simp⟩
  change ‖t / v‖ ≤ 1
  rw [norm_div]
  exact div_le_one_of_le₀ (hmax t ht) (norm_nonneg _)

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] K] in
private theorem norm_mul_lt_one_of_mem_closedUnitBallSubring {v : K} (hv1 : ‖v‖ < 1) {s : K} (hs : s ∈ closedUnitBallSubring₃ K) : ‖v * s‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans_lt hv1

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] K] in
private theorem e1_one {v : K} (hv1 : ‖v‖ < 1) : ‖1 + v‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hv1.ne')]
  simpa using hv1.le

private theorem e1_step (hp : p ≠ 2) {v : K} (hv1 : ‖v‖ < 1) (hmax : ∀ t : K, ‖t‖ < 1 → ‖t‖ ≤ ‖v‖) (hpv : ‖(p : K)‖ < ‖v‖)
    (hno : ∀ (a : ℚ_[p]) (s : K), ‖a‖ ≤ 1 → s ∈ closedUnitBallSubring₃ K → v ^ 2 ≠ p * algebraMap _ K a + v ^ 3 * s)
    (i j : ℕ) (y : K) (a : ℚ_[p]) (ha : ‖a‖ ≤ 1) (h : (1 + 2 * v) ^ i * (1 + v) ^ j = y ^ p * (1 + p * algebraMap _ K a)) :
    p ∣ i ∧ p ∣ j := by
  have hP : p.Prime := Fact.out
  have hv0 : v ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hpv)
  have h2 := e1_two (K := K) hp
  have h20 : (2 : K) ≠ 0 := by intro h0; simp [h0] at h2
  have c2 : ((2 : closedUnitBallSubring₃ K) : K) = 2 := rfl
  let V : closedUnitBallSubring₃ K := ⟨v, hv1.le⟩
  let A : closedUnitBallSubring₃ K := ⟨algebraMap _ K a, show ‖_‖ ≤ 1 by rwa [norm_algebraMap']⟩
  obtain ⟨π, hπ⟩ := e1_div hv0 hmax (p / v) (by rw [norm_div, div_lt_one (norm_pos_iff.2 hv0)]; exact hpv)
  have hπ' : (p : closedUnitBallSubring₃ K) = V ^ 2 * π := by
    apply Subtype.ext
    change ((p : closedUnitBallSubring₃ K) : K) = v ^ 2 * π
    rw [SubringClass.coe_natCast]
    field_simp at hπ
    linear_combination hπ
  have hy : ‖y‖ = 1 := by
    have := congrArg norm h
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, e1_one hv1, e1_one (by rw [norm_mul, h2, one_mul]; exact hv1),
      e1_one (norm_mul_lt_one_of_mem_closedUnitBallSubring (hpv.trans hv1) A.2)] at this
    simp only [one_pow, mul_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hP.ne_zero).1 this.symm
  let Y : closedUnitBallSubring₃ K := ⟨y, hy.le⟩
  have H : (1 + 2 * V) ^ i * (1 + V) ^ j = Y ^ p * (1 + p * A) := by
    apply Subtype.ext
    simpa [V, A, Y, c2] using h
  obtain ⟨ρ, hρ⟩ := exists_add_pow_prime_eq hP (1 : closedUnitBallSubring₃ K) (Y - 1)
  rw [add_sub_cancel, one_pow] at hρ
  have hw : ‖y - 1‖ < 1 := by
    have hd : V ∣ (Y - 1) ^ p := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      have hV : Ideal.Quotient.mk (Ideal.span {V}) V = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      have H1 := congrArg (Ideal.Quotient.mk (Ideal.span {V})) H
      rw [hρ, hπ'] at H1
      simp only [map_mul, map_add, map_pow, map_one, hV] at H1 ⊢
      simpa using H1
    obtain ⟨s, hs⟩ := hd
    have h3 : (y - 1) ^ p = v * s := by simpa [V, Y] using congrArg Subtype.val hs
    have h4 := norm_mul_lt_one_of_mem_closedUnitBallSubring hv1 s.2
    rw [← h3, norm_pow] at h4
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hP.ne_zero).1 h4
  obtain ⟨w, hw'⟩ := e1_div hv0 hmax _ hw
  have hw2 : Y - 1 = V * w := Subtype.ext (by simpa [V, Y] using hw')
  obtain ⟨k, hk⟩ : ∃ k, p = k + 3 := ⟨p - 3, by have := hP.two_le; omega⟩
  have hY : Y ^ p = 1 + V ^ 3 * (V ^ k * w ^ p + π * w * ρ) := by
    rw [hρ, hw2, hπ', mul_pow]
    have : V ^ p = V ^ k * V ^ 3 := by rw [← pow_add, ← hk]
    rw [this]; ring
  rw [hY, hπ', mul_assoc (V ^ 2)] at H
  obtain ⟨D, hD⟩ := e1_core V _ _ i j H
  have hV0 : V ≠ 0 := fun h0 => hv0 (congrArg Subtype.val h0)
  have h5 : p ∣ 2 * i + j := by
    have h6 : ((2 * (2 * i + j) : ℕ) : closedUnitBallSubring₃ K) = V * (2 * (π * A) + V * D - ((2 * i + j) ^ 2 - (2 * i + j) - 2 * i)) := by
      apply mul_left_cancel₀ hV0
      push_cast
      linear_combination hD
    have h7 := congrArg Subtype.val h6
    rw [SubringClass.coe_natCast, Subring.coe_mul] at h7
    have h8 : p ∣ 2 * (2 * i + j) := (e1_nat (K := K) _).1 (h7 ▸ norm_mul_lt_one_of_mem_closedUnitBallSubring hv1 (Subtype.prop _))
    exact ((Nat.Prime.dvd_mul hP).1 h8).resolve_left fun h => hp ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).1 h)
  have hi : p ∣ i := by
    by_contra hi
    obtain ⟨m, hm⟩ := h5
    have hm' : (2 * i + j : closedUnitBallSubring₃ K) = V ^ 2 * π * m := by rw [← hπ']; exact_mod_cast congrArg (Nat.cast : ℕ → closedUnitBallSubring₃ K) hm
    rw [hm'] at hD
    have h9 : 2 * i * V ^ 2 = -2 * p * A + V ^ 3 * (2 * π * m + V ^ 3 * (π * m) ^ 2 - V * π * m - D) := by
      rw [hπ']; linear_combination -hD
    generalize 2 * π * m + V ^ 3 * (π * m) ^ 2 - V * π * m - D = E at h9
    have h10 : 2 * i * v ^ 2 = -2 * p * algebraMap _ K a + v ^ 3 * E := by
      simpa [V, A, c2] using congrArg Subtype.val h9
    have hiK := e1_unit (K := K) hi
    have hi0 : (i : K) ≠ 0 := by intro h0; simp [h0] at hiK
    refine hno (-a / i) (E / (2 * i)) ?_ ?_ ?_
    · rw [norm_div, norm_neg, e1_unit (K := ℚ_[p]) hi, div_one]; exact ha
    · change ‖_‖ ≤ 1
      rw [norm_div, norm_mul, h2, hiK, mul_one, div_one]; exact E.2
    · rw [map_div₀, map_neg, map_natCast]
      field_simp
      linear_combination h10
  exact ⟨hi, (Nat.dvd_add_right (hi.mul_left 2)).1 h5⟩

private theorem e1_ex [FiniteDimensional ℚ_[p] K] (hp : p ≠ 2) (hn : 3 ≤ Module.finrank ℚ_[p] K) {z : K} (hz1 : ‖z‖ < 1)
    (hmax : ∀ t : K, ‖t‖ < 1 → ‖t‖ ≤ ‖z‖) (hpz : ‖(p : K)‖ < ‖z‖) :
    ∃ v : K, ‖v‖ = ‖z‖ ∧ ∀ (a : ℚ_[p]) (s : K), ‖a‖ ≤ 1 → s ∈ closedUnitBallSubring₃ K → v ^ 2 ≠ p * algebraMap _ K a + v ^ 3 * s := by
  classical
  by_contra hc
  push Not at hc
  have hP : p.Prime := Fact.out
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hpz)
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h2 := e1_two (K := K) hp
  have h20 : (2 : K) ≠ 0 := by intro h0; simp [h0] at h2
  have hq0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hP.ne_zero
  have hp0 : (p : K) ≠ 0 := by rw [← map_natCast (algebraMap ℚ_[p] K)]; exact (_root_.map_ne_zero _).2 hq0
  have hpp : 0 < ‖(p : K)‖ := norm_pos_iff.2 hp0
  obtain ⟨a0, s0, ha0, hs0, h0⟩ := hc z rfl
  have h1 : ‖(p : K)‖ * ‖a0‖ = ‖z‖ ^ 2 := by
    have : p * algebraMap _ K a0 = z ^ 2 * (1 + z * -s0) := by linear_combination -h0
    have := congrArg norm this
    rwa [norm_mul, norm_mul, norm_algebraMap', norm_pow, e1_one (norm_mul_lt_one_of_mem_closedUnitBallSubring hz1 (neg_mem hs0)), mul_one] at this
  have h3 : ‖(p : K)‖ ≤ ‖z‖ ^ 2 := by
    have := hmax (p / z) (by rw [norm_div, div_lt_one hzp]; exact hpz)
    rwa [norm_div, div_le_iff₀ hzp, ← sq] at this
  have ha1 : ‖a0‖ = 1 := le_antisymm ha0 (by nlinarith)
  have ha2 : algebraMap _ K a0 ≠ 0 := (_root_.map_ne_zero _).2 (by intro h; simp [h] at ha1)
  have C1 : ∀ u ∈ closedUnitBallSubring₃ K, ∃ b : ℚ_[p], ‖u ^ 2 - algebraMap _ K b‖ < 1 := by
    intro u hu
    rcases (show ‖u‖ ≤ 1 from hu).lt_or_eq with h | h
    · exact ⟨0, by rw [map_zero, sub_zero, sq]; exact norm_mul_lt_one_of_mem_closedUnitBallSubring h hu⟩
    · obtain ⟨a, s, ha, hs, h4⟩ := hc (u * z) (by rw [norm_mul, h, one_mul])
      have hm : algebraMap _ K (a / a0) ∈ closedUnitBallSubring₃ K := show ‖_‖ ≤ 1 by rwa [norm_algebraMap', norm_div, ha1, div_one]
      refine ⟨a / a0, ?_⟩
      have : u ^ 2 - algebraMap _ K (a / a0) = z * (u ^ 3 * s - algebraMap _ K (a / a0) * s0) := by
        rw [map_div₀]
        apply mul_left_cancel₀ (pow_ne_zero 2 hz0)
        apply mul_left_cancel₀ ha2
        have h5 := mul_div_cancel₀ (algebraMap _ K a) ha2
        linear_combination algebraMap _ K a0 * h4 - algebraMap _ K a * h0 + (z ^ 3 * s0 - z ^ 2) * h5
      rw [this]
      exact norm_mul_lt_one_of_mem_closedUnitBallSubring hz1 (sub_mem (mul_mem (pow_mem hu _) hs) (mul_mem hm hs0))
  have C2 : ∀ u ∈ closedUnitBallSubring₃ K, ∃ (b : ℚ_[p]) (s : closedUnitBallSubring₃ K), u - algebraMap _ K b = z * s := by
    intro u hu
    obtain ⟨b, hb⟩ := C1 u hu
    obtain ⟨b', hb'⟩ := C1 (u + 1) (add_mem hu (one_mem _))
    refine ⟨(b' - b - 1) / 2, e1_div hz0 hmax _ ?_⟩
    have : u - algebraMap _ K ((b' - b - 1) / 2) = (((u + 1) ^ 2 - algebraMap _ K b') + -(u ^ 2 - algebraMap _ K b)) / 2 := by
      rw [map_div₀, map_sub, map_sub, map_one, map_ofNat]
      field_simp
      ring
    rw [this, norm_div, h2, div_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hb' (by rwa [norm_neg]))
  let F : Submodule ℚ_[p] K := Submodule.span ℚ_[p] (({1, z} : Finset K) : Set K)
  have C3 : ∀ u ∈ closedUnitBallSubring₃ K, ∃ f ∈ F, ∃ s ∈ closedUnitBallSubring₃ K, u = f + p * s := by
    intro u hu
    obtain ⟨b, s, hb⟩ := C2 u hu
    obtain ⟨b', s', hb'⟩ := C2 s s.2
    refine ⟨b • 1 + b' • z, add_mem (F.smul_mem _ (Submodule.subset_span (by simp))) (F.smul_mem _ (Submodule.subset_span (by simp))),
      z ^ 2 / p * s', mul_mem ?_ s'.2, ?_⟩
    · change ‖_‖ ≤ 1
      rw [norm_div, norm_pow, ← h1, ha1, mul_one, div_self hpp.ne']
    · rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, mul_div_cancel₀ _ hp0]
      linear_combination hb + z * hb'
  have hF : ∃ x, x ∉ F := by
    by_contra hF
    push Not at hF
    have h4 : F = ⊤ := eq_top_iff.2 fun x _ => hF x
    have h5 : Module.finrank ℚ_[p] F ≤ 2 := (finrank_span_finset_le_card _).trans Finset.card_le_two
    rw [h4, finrank_top] at h5
    omega
  have hqn : ‖(p : ℚ_[p])‖ = ‖(p : K)‖ := by rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  have hc1 : 1 < ‖(p : ℚ_[p])⁻¹‖ := by rw [norm_inv, hqn]; exact (one_lt_inv₀ hpp).2 (hpz.trans hz1)
  obtain ⟨x, hx, hx'⟩ := riesz_lemma_of_norm_lt hc1 (R := ‖(p : ℚ_[p])⁻¹‖ ^ 2) (by nlinarith) F.closed_of_finiteDimensional hF
  have hu : (p : K) ^ 2 * x ∈ closedUnitBallSubring₃ K := by
    change ‖_‖ ≤ 1
    rw [norm_inv, hqn, inv_pow] at hx
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (mul_inv_cancel₀ (by positivity)).le
  obtain ⟨f1, hf1, s1, hs1, e1⟩ := C3 _ hu
  obtain ⟨f2, hf2, s2, hs2, e2⟩ := C3 _ hs1
  obtain ⟨f3, hf3, s3, hs3, e3⟩ := C3 _ hs2
  have h6 := hx' _ (add_mem (F.smul_mem (p : ℚ_[p])⁻¹ (add_mem (F.smul_mem (p : ℚ_[p])⁻¹ hf1) hf2)) hf3)
  have h7 : x - ((p : ℚ_[p])⁻¹ • ((p : ℚ_[p])⁻¹ • f1 + f2) + f3) = p * s3 := by
    rw [Algebra.smul_def, Algebra.smul_def, map_inv₀, map_natCast]
    field_simp
    linear_combination e1 + p * e2 + p ^ 2 * e3
  rw [h7] at h6
  exact (norm_mul_lt_one_of_mem_closedUnitBallSubring (hpz.trans hz1) hs3).not_ge h6
end

theorem e1_holds : E1 := by
  intro p _ K _ _ _ hp _ hn ⟨z0, hz0, hz0'⟩
  haveI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  haveI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  have hK : IsCompact (Metric.ball (0 : K) 1) :=
    (isCompact_closedBall 0 1).of_isClosed_subset (IsUltrametricDist.isClosed_ball _ _) Metric.ball_subset_closedBall
  obtain ⟨z, hz, hm⟩ := hK.exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hmax : ∀ t : K, ‖t‖ < 1 → ‖t‖ ≤ ‖z‖ := fun t ht => hm (by simpa using ht)
  have hpz := hz0.trans_le (hmax _ hz0')
  obtain ⟨v, hv, hno⟩ := e1_ex hp hn hz1 hmax hpz
  rw [← hv] at hz1 hmax hpz
  have h2 := e1_two (K := K) hp
  have h2' := e1_two (K := ℚ_[p]) hp
  have h20 : (2 : K) ≠ 0 := by intro h0; simp [h0] at h2
  have e : -(1 + 2 * v) - 1 = -2 * (1 + v) := by ring
  refine ⟨-(1 + 2 * v), ?_, ?_, fun i j y r hr h => ?_⟩
  · rw [norm_neg, e1_one (by rwa [norm_mul, h2, one_mul])]
  · rw [e, norm_mul, norm_neg, h2, e1_one hz1, one_mul]
  · obtain ⟨a, ha, hb⟩ := fermat_exists_eq_pow_prime_mul_one_add p (r / ((-1) ^ i * (-2) ^ j)) (by simp [hr, h2'])
    refine e1_step hp hz1 hmax hpz hno i j (y * algebraMap _ K (r / ((-1) ^ i * (-2) ^ j))) a ha ?_
    have h3 := congrArg (algebraMap ℚ_[p] K) hb
    rw [map_mul, map_pow, map_add, map_mul, map_natCast, map_one] at h3
    rw [mul_pow, mul_assoc, ← h3, map_div₀, ← mul_div_assoc, ← h, e, neg_eq_neg_one_mul (1 + 2 * v), mul_pow, mul_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_ofNat]
    have : (-2 : K) ^ j ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 h20)
    have : (-1 : K) ^ i ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    field_simp
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
