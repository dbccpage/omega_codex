import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField

private theorem q1_bin {R : Type} [CommRing R] (t v : R) (i : ℕ) :
    ∃ c : R, 2 * (1 - t * v) ^ i = 2 - 2 * i * t * v + i * (i - 1) * t ^ 2 * v ^ 2 + v ^ 3 * c := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨c, h⟩ := ih
    refine ⟨c * (1 - t * v) - i * (i - 1) * t ^ 3, ?_⟩
    rw [pow_succ, ← mul_assoc, h]; push_cast; ring

private theorem q1_core {R : Type} [CommRing R] (v e d : R) (i j : ℕ)
    (h : (1 - e * v) ^ i * (1 - v) ^ j = (1 + v ^ 3 * d) * (1 - e ^ 2 * v) ^ (i + j)) :
    ∃ D : R, 4 * (i * e + j - (i + j) * e ^ 2) * v = 2 * v ^ 2 * ((i * e + j - (i + j) * e ^ 2) * (i * e + j + (i + j) * e ^ 2)
      - (i * e ^ 2 + j - (i + j) * e ^ 4)) + v ^ 3 * D := by
  obtain ⟨c1, h1⟩ := q1_bin e v i
  obtain ⟨c2, h2⟩ := q1_bin 1 v j
  obtain ⟨c3, h3⟩ := q1_bin (e ^ 2) v (i + j)
  have H : 2 * (1 - e * v) ^ i * (2 * (1 - 1 * v) ^ j) = 2 * (1 + v ^ 3 * d) * (2 * (1 - e ^ 2 * v) ^ (i + j)) := by
    rw [one_mul]; linear_combination 4 * h
  rw [h1, h2, h3] at H
  push_cast at H
  refine ⟨-2 * i * e * j * (j - 1) - 2 * j * i * (i - 1) * e ^ 2 + v * i * (i - 1) * e ^ 2 * j * (j - 1)
    + (2 - 2 * i * e * v + i * (i - 1) * e ^ 2 * v ^ 2) * c2 + (2 - 2 * j * v + j * (j - 1) * v ^ 2) * c1 + v ^ 3 * c1 * c2
    - 2 * (c3 + d * (2 - 2 * (i + j) * e ^ 2 * v + (i + j) * (i + j - 1) * e ^ 4 * v ^ 2 + v ^ 3 * c3)), ?_⟩
  linear_combination -H

private def normLeOneSubring (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

section
variable {K : Type} [NormedField K] [IsUltrametricDist K]

private theorem q1_div {v : K} (hv0 : v ≠ 0) (hmax : ∀ t : K, ‖t‖ < 1 → ‖t‖ ≤ ‖v‖) (t : K) (ht : ‖t‖ < 1) :
    ∃ s : normLeOneSubring K, t = v * s := by
  refine ⟨⟨t / v, ?_⟩, by field_simp⟩
  change ‖t / v‖ ≤ 1
  rw [norm_div]
  exact div_le_one_of_le₀ (hmax t ht) (norm_nonneg _)

private theorem q1_div2 {v : K} (hv0 : v ≠ 0) (hmax : ∀ t : K, ‖t‖ < 1 → ‖t‖ ≤ ‖v‖) (t : K) (ht : ‖t‖ < ‖v‖) :
    ∃ s : normLeOneSubring K, t = v ^ 2 * s := by
  obtain ⟨s, hs⟩ := q1_div hv0 hmax (t / v) (by rw [norm_div, div_lt_one (norm_pos_iff.2 hv0)]; exact ht)
  refine ⟨s, ?_⟩
  field_simp at hs
  linear_combination hs

private theorem norm_mul_lt_one_of_mem_normLeOneSubring {v : K} (hv1 : ‖v‖ < 1) {s : K} (hs : s ∈ normLeOneSubring K) : ‖v * s‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans_lt hv1

theorem q1_one {v : K} (hv1 : ‖v‖ < 1) : ‖1 - v‖ = 1 := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hv1.ne')]
  simpa using hv1.le

omit [IsUltrametricDist K] in
theorem norm_eq_one_of_pow_eq_one_of_ne_zero {z : K} {n : ℕ} (hn : n ≠ 0) (h : z ^ n = 1) : ‖z‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 (by rw [← norm_pow, h, norm_one])

theorem q1_step {p : ℕ} (hP : p.Prime) (hp : p ≠ 2) (hnat : ∀ n : ℕ, ‖(n : K)‖ < 1 → p ∣ n) {v e : K} (he : e ^ 2 + e + 1 = 0)
    (hv1 : ‖v‖ < 1) (hmax : ∀ t : K, ‖t‖ < 1 → ‖t‖ ≤ ‖v‖) (hpv : ‖(p : K)‖ < ‖v‖) (i j : ℕ)
    (hA : ‖4 * (i * e + j - (i + j) * e ^ 2)‖ < 1 → ‖4 * (i * e + j - (i + j) * e ^ 2)‖ < ‖v‖)
    (y : K) (h : (1 - e * v) ^ i * (1 - v) ^ j = y ^ p * (1 - e ^ 2 * v) ^ (i + j)) :
    p ∣ 12 * i ∧ p ∣ 12 * j := by
  have hv0 : v ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hpv)
  have he1 : ‖e‖ = 1 := norm_eq_one_of_pow_eq_one_of_ne_zero (n := 3) (by norm_num) (by linear_combination (e - 1) * he)
  have c4 : ((4 : normLeOneSubring K) : K) = 4 := rfl
  let V : normLeOneSubring K := ⟨v, hv1.le⟩
  let E : normLeOneSubring K := ⟨e, he1.le⟩
  have hE : E ^ 2 + E + 1 = 0 := Subtype.ext (by simpa [E] using he)
  obtain ⟨π, hπ⟩ := q1_div2 hv0 hmax p hpv
  have hπ' : (p : normLeOneSubring K) = V ^ 2 * π := Subtype.ext (by simpa [V] using hπ)
  have hy : ‖y‖ = 1 := by
    have := congrArg norm h
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, q1_one hv1, q1_one (by simpa [he1] using hv1),
      q1_one (by simpa [he1] using hv1)] at this
    simp only [one_pow, mul_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hP.ne_zero).1 this.symm
  let Y : normLeOneSubring K := ⟨y, hy.le⟩
  have H : (1 - E * V) ^ i * (1 - V) ^ j = Y ^ p * (1 - E ^ 2 * V) ^ (i + j) := by
    apply Subtype.ext
    simpa [V, E, Y] using h
  obtain ⟨ρ, hρ⟩ := exists_add_pow_prime_eq hP (1 : normLeOneSubring K) (Y - 1)
  rw [add_sub_cancel, one_pow] at hρ
  have hw : ‖y - 1‖ < 1 := by
    have hd : V ∣ (Y - 1) ^ p := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      have hV : Ideal.Quotient.mk (Ideal.span {V}) V = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      have H1 := congrArg (Ideal.Quotient.mk (Ideal.span {V})) H
      rw [hρ, hπ'] at H1
      generalize (Y - 1) = W at H1 ⊢
      simp only [map_mul, map_add, map_sub, map_pow, map_one, hV] at H1 ⊢
      simpa using H1
    obtain ⟨s, hs⟩ := hd
    have h3 : (y - 1) ^ p = v * s := by simpa [V, Y] using congrArg Subtype.val hs
    have h4 := norm_mul_lt_one_of_mem_normLeOneSubring hv1 s.2
    rw [← h3, norm_pow] at h4
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hP.ne_zero).1 h4
  obtain ⟨w, hw'⟩ := q1_div hv0 hmax _ hw
  have hw2 : Y - 1 = V * w := Subtype.ext (by simpa [V, Y] using hw')
  obtain ⟨k, hk⟩ : ∃ k, p = k + 3 := ⟨p - 3, by have := hP.two_le; omega⟩
  have hY : Y ^ p = 1 + V ^ 3 * (V ^ k * w ^ p + π * w * ρ) := by
    rw [hρ, hw2, hπ', mul_pow]
    have : V ^ p = V ^ k * V ^ 3 := by rw [← pow_add, ← hk]
    rw [this]; ring
  rw [hY] at H
  obtain ⟨D, hD⟩ := q1_core V _ _ i j H
  have hV0 : V ≠ 0 := fun h0 => hv0 (congrArg Subtype.val h0)
  have key : ∀ (n : ℕ) (s : normLeOneSubring K), (n : normLeOneSubring K) = V * s → p ∣ n := by
    intro n s hs
    have h7 := congrArg Subtype.val hs
    rw [SubringClass.coe_natCast, Subring.coe_mul] at h7
    exact hnat _ (h7 ▸ norm_mul_lt_one_of_mem_normLeOneSubring hv1 s.2)
  obtain ⟨s, hs⟩ : ∃ s : normLeOneSubring K, 4 * (i * E + j - (i + j) * E ^ 2) = V * s :=
    ⟨_, mul_left_cancel₀ hV0 (show _ = V * (V * (2 * ((i * E + j - (i + j) * E ^ 2) * (i * E + j + (i + j) * E ^ 2)
      - (i * E ^ 2 + j - (i + j) * E ^ 4)) + V * D)) by linear_combination hD)⟩
  have hs' : 4 * (i * e + j - (i + j) * e ^ 2) = v * s := by simpa [V, E, c4] using congrArg Subtype.val hs
  obtain ⟨r, hr⟩ := q1_div2 hv0 hmax _ (hA (by rw [hs']; exact norm_mul_lt_one_of_mem_normLeOneSubring hv1 s.2))
  have hr' : 4 * (i * E + j - (i + j) * E ^ 2) = V ^ 2 * r := Subtype.ext (by simpa [V, E, c4] using hr)
  have hB : 4 * (i * E ^ 2 + j - (i + j) * E ^ 4) = V * (V * r * (i * E + j + (i + j) * E ^ 2) + 2 * D - 2 * r) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hV0)
    linear_combination 2 * hD + (V ^ 2 * (i * E + j + (i + j) * E ^ 2) - 2 * V) * hr'
  generalize V * r * (i * E + j + (i + j) * E ^ 2) + 2 * D - 2 * r = b at hB
  refine ⟨key _ (E ^ 2 * s + E * b) ?_, key _ (s + b) ?_⟩
  · push_cast
    linear_combination E ^ 2 * hs + E * hB + 4 * (i * (E ^ 3 - 3 * E + 3) + j * (E ^ 3 - E)) * hE
  · push_cast
    linear_combination hs + hB + 4 * (i * (E ^ 2 - E) + j * (E ^ 2 - E + 1)) * hE

private theorem q1_uniq {n : ℕ} (hn : ‖(n : K)‖ = 1) {z : K} (hz : z ^ n = 1) (h : ‖z - 1‖ < 1) : z = 1 := by
  by_contra h1
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let Z : normLeOneSubring K := ⟨z, (norm_eq_one_of_pow_eq_one_of_ne_zero hn0 hz).le⟩
  have h2 : ∑ k ∈ Finset.range n, z ^ k = 0 := by
    have := mul_geom_sum z n
    rw [hz, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
  obtain ⟨s, hs⟩ : Z - 1 ∣ ∑ k ∈ Finset.range n, (Z ^ k - 1) := Finset.dvd_sum fun k _ => sub_one_dvd_pow_sub_one Z k
  have h3 : ∑ k ∈ Finset.range n, z ^ k - n = (z - 1) * s := by simpa [Z] using congrArg Subtype.val hs
  have h4 := norm_mul_lt_one_of_mem_normLeOneSubring h s.2
  rw [← h3, h2, zero_sub, norm_neg, hn] at h4
  exact h4.false

theorem q1_u [ProperSpace K] (h3 : ‖((3 : ℕ) : K)‖ = 1) {ω : K} (hω : IsPrimitiveRoot ω 3) :
    ∃ u : K, ‖u‖ = 1 ∧ ∀ z, z ^ 3 ≠ u := by
  let S : Set K := {z | ∃ n, z ^ 3 ^ n = 1}
  have hS : ∀ z ∈ S, ‖z‖ = 1 := fun z ⟨n, hn⟩ => norm_eq_one_of_pow_eq_one_of_ne_zero (by positivity) hn
  obtain ⟨t, -, ht, hc⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : K) 1) one_pos
  have hf : S.Finite := by
    refine (ht.biUnion (t := fun x => S ∩ Metric.ball x 1) fun x _ => Set.Subsingleton.finite ?_).subset fun z hz => ?_
    · rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
      have hb0 : b ≠ 0 := by intro h; simpa [h] using hS b hb
      have hd : ‖a - b‖ < 1 := by
        rw [← dist_eq_norm]
        exact (IsUltrametricDist.dist_triangle_max a x b).trans_lt (max_lt ha' (Metric.mem_ball'.1 hb'))
      have hb1 := hS b hb
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      refine (div_eq_one_iff_eq hb0).1 (q1_uniq (n := 3 ^ (m + n)) (by rw [Nat.cast_pow, norm_pow, h3, one_pow]) ?_ ?_)
      · rw [div_pow, pow_add, pow_mul, hm, mul_comm, pow_mul b, hn]; simp
      · rwa [div_sub_one hb0, norm_div, hb1, div_one]
    · have := hc (show z ∈ Metric.closedBall (0 : K) 1 by simpa using (hS z hz).le)
      simp only [Set.mem_iUnion] at this ⊢
      obtain ⟨x, hx, hx'⟩ := this
      exact ⟨x, hx, hz, hx'⟩
  haveI : Finite S := hf
  by_contra hc
  push Not at hc
  let f : S → S := fun z => ⟨z.1 ^ 3, by obtain ⟨n, hn⟩ := z.2; exact ⟨n, by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]⟩⟩
  have hs : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨z, hz⟩ := hc u (hS u hu)
    obtain ⟨n, hn⟩ := hu
    exact ⟨⟨z, n + 1, by rw [pow_succ', pow_mul, hz, hn]⟩, Subtype.ext hz⟩
  have := Finite.injective_iff_surjective.2 hs (a₁ := ⟨ω, 1, by simpa using hω.pow_eq_one⟩) (a₂ := ⟨1, 0, by simp⟩)
    (Subtype.ext (by simpa [f] using hω.pow_eq_one))
  exact hω.ne_one (by norm_num) (congrArg Subtype.val this)
end

theorem q1_cyc {K F : Type} [Field K] [Field F] [Algebra K F] [IsGalois K F] [FiniteDimensional K F] [IsCyclic (F ≃ₐ[K] F)]
    {a b : K} (ha : ∀ z, z ^ 3 ≠ a) (hb : ∀ z, z ^ 3 ≠ b) (hab : ∀ z, z ^ 3 ≠ a * b) (hab' : ∀ z, z ^ 3 ≠ b / a)
    {α β : F} (hα : α ^ 3 = algebraMap K F a) (hβ : β ^ 3 = algebraMap K F b) : False := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := F ≃ₐ[K] F)
  have key : ∀ (c : K) (γ : F), (∀ z, z ^ 3 ≠ c) → γ ^ 3 = algebraMap K F c → σ γ ≠ γ := by
    intro c γ hc hγ h
    have h1 : Subgroup.zpowers σ ≤ MulAction.stabilizer _ γ := Subgroup.zpowers_le.2 h
    obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed γ).2 fun f => h1 (hσ f)
    exact hc z ((algebraMap K F).injective (by rw [map_pow, hz, hγ]))
  have key2 : ∀ (c : K) (γ : F), (∀ z, z ^ 3 ≠ c) → γ ^ 3 = algebraMap K F c → γ ≠ 0 ∧ σ γ ^ 2 + σ γ * γ + γ ^ 2 = 0 := by
    intro c γ hc hγ
    have h1 := key c γ hc hγ
    refine ⟨by rintro rfl; simp at h1, mul_left_cancel₀ (sub_ne_zero.2 h1) ?_⟩
    have : σ γ ^ 3 = γ ^ 3 := by rw [← map_pow, hγ, AlgEquiv.commutes]
    linear_combination this
  obtain ⟨a0, h1⟩ := key2 a α ha hα
  obtain ⟨b0, h2⟩ := key2 b β hb hβ
  have h3 := key _ (α * β) hab (by rw [mul_pow, map_mul, hα, hβ])
  have h4 := key _ (β / α) hab' (by rw [div_pow, map_div₀, hα, hβ])
  rw [map_div₀, Ne, div_eq_div_iff ((_root_.map_ne_zero _).2 a0) a0] at h4
  rw [map_mul] at h3
  refine mul_ne_zero (sub_ne_zero.2 h3) (sub_ne_zero.2 h4) ?_
  linear_combination -σ β * β * h1 + σ α * α * h2

end ProPGrothendieck.ForallProSigmaSurfaceQuotients
