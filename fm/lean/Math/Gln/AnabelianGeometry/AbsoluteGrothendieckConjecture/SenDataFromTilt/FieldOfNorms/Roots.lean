import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.RelativeApproximation

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open Filter Topology

noncomputable section

def powTaylorRemainder {R : Type*} [CommRing R] (w d : R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1), d ^ j * w ^ (n - j) * ((n + 2).choose (j + 2) : R)

theorem add_pow_eq_taylor_powTaylorRemainder {R : Type*} [CommRing R] (w d : R) (n : ℕ) :
    (w + d) ^ (n + 2) = w ^ (n + 2) + ((n + 2 : ℕ) : R) * w ^ (n + 1) * d +
      d ^ 2 * powTaylorRemainder w d n := by
  rw [add_comm w d, add_pow, Finset.sum_range_succ', Finset.sum_range_succ', powTaylorRemainder,
    Finset.mul_sum]
  have h : ∀ j ∈ Finset.range (n + 1), d ^ (j + 1 + 1) * w ^ (n + 2 - (j + 1 + 1)) *
      ((n + 2).choose (j + 1 + 1) : R) = d ^ 2 * (d ^ j * w ^ (n - j) * ((n + 2).choose (j + 2) : R)) := by
    intro j _
    have e : n + 2 - (j + 1 + 1) = n - j := by omega
    rw [e]; ring
  rw [Finset.sum_congr rfl h]
  have e1 : n + 2 - (0 + 1) = n + 1 := by omega
  have e0 : n + 2 - 0 = n + 2 := by omega
  rw [e1, e0]
  simp only [zero_add, pow_one, pow_zero, one_mul, Nat.choose_one_right, Nat.choose_zero_right,
    Nat.cast_one, mul_one]
  push_cast
  ring

theorem powTaylorRemainder_le {F : Type} [NormedField F] [IsUltrametricDist F] {w d : F} (n : ℕ)
    (hw : ‖w‖ ≤ 1) (hd : ‖d‖ ≤ 1) : ‖powTaylorRemainder w d n‖ ≤ 1 := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 : ‖d‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hd
  have h2 : ‖w‖ ^ (n - j) ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  have h3 : ‖((n + 2).choose (j + 2) : F)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one F _
  calc ‖d‖ ^ j * ‖w‖ ^ (n - j) * ‖((n + 2).choose (j + 2) : F)‖ ≤ 1 * 1 * 1 := by
        gcongr
    _ = 1 := by ring

theorem unit_root_eq {F : Type} [NormedField F] [IsUltrametricDist F] (n : ℕ)
    (hm : ‖((n + 2 : ℕ) : F)‖ = 1) {t : F} (ht : ‖t‖ < 1) (h : (1 + t) ^ (n + 2) = 1) :
    t = 0 := by
  rw [add_pow_eq_taylor_powTaylorRemainder, one_pow, one_pow, mul_one] at h
  have hQ := powTaylorRemainder_le (w := (1 : F)) (d := t) n (by rw [norm_one]) ht.le
  have e : ((n + 2 : ℕ) : F) * t = -(t ^ 2 * powTaylorRemainder 1 t n) := by
    linear_combination h
  have hn : ‖t‖ ≤ ‖t‖ ^ 2 := by
    have := congrArg norm e
    rw [norm_neg, norm_mul, norm_mul, hm, one_mul, norm_pow] at this
    calc ‖t‖ = ‖t‖ ^ 2 * ‖powTaylorRemainder 1 t n‖ := this
      _ ≤ ‖t‖ ^ 2 := mul_le_of_le_one_right (pow_nonneg (norm_nonneg t) 2) hQ
  by_contra h0
  have hpos : 0 < ‖t‖ := norm_pos_iff.2 h0
  nlinarith

theorem exists_pow_eq_of_norm_sub_one_lt_one {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (n : ℕ) (hm : ‖((n + 2 : ℕ) : F)‖ = 1) {u : F} (hu : ‖u - 1‖ < 1) :
    ∃ v : F, v ^ (n + 2) = u ∧ ‖v - 1‖ ≤ ‖u - 1‖ := by
  set r := ‖u - 1‖ with hr
  set m : F := ((n + 2 : ℕ) : F) with hmdef
  have hm0 : m ≠ 0 := by intro h; rw [h, norm_zero] at hm; exact zero_ne_one hm
  let g : F → F := fun v => v - (v ^ (n + 2) - u) / m
  let vs : ℕ → F := fun k => g^[k] 1
  have hvs : ∀ k, vs (k + 1) = g (vs k) := fun k => Function.iterate_succ_apply' g k 1
  have hr0 : 0 ≤ r := norm_nonneg _
  have inv : ∀ k, ‖vs k - 1‖ ≤ r ∧ ‖vs k ^ (n + 2) - u‖ ≤ r ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [vs, hr0], ?_⟩
      simp only [vs, Function.iterate_zero, id, one_pow, zero_add, pow_one]
      rw [norm_sub_rev]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      set v := vs k with hv
      set d : F := -((v ^ (n + 2) - u) / m) with hd
      have hvd : vs (k + 1) = v + d := by rw [hvs]; simp only [g, hd]; ring
      have hdn : ‖d‖ = ‖v ^ (n + 2) - u‖ := by rw [hd, norm_neg, norm_div, hm, div_one]
      have hrk : r ^ (k + 1) ≤ r := pow_le_of_le_one hr0 hu.le (by omega)
      have hd1 : ‖d‖ ≤ r := hdn ▸ h2.trans hrk
      have hvn : ‖v‖ ≤ 1 := by
        have e : v = 1 + (v - 1) := by ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (by rw [norm_one]) (h1.trans hu.le))
      refine ⟨?_, ?_⟩
      · rw [hvd]
        have e : v + d - 1 = (v - 1) + d := by ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hd1)
      · rw [hvd, add_pow_eq_taylor_powTaylorRemainder]
        have hpow : ‖v ^ (n + 1) - 1‖ ≤ r := by
          have := norm_pow_sub_pow_le_mul_norm (u := v) (a := (1 : F)) hr0 hu.le (by rw [norm_one, mul_one]; exact h1)
            (n + 1)
          rwa [one_pow, norm_one, mul_one] at this
        have e : v ^ (n + 2) + m * v ^ (n + 1) * d + d ^ 2 * powTaylorRemainder v d n - u =
            (v ^ (n + 2) - u) * (-(v ^ (n + 1) - 1)) + d ^ 2 * powTaylorRemainder v d n := by
          rw [hd]; field_simp; ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, norm_neg]
          calc ‖v ^ (n + 2) - u‖ * ‖v ^ (n + 1) - 1‖ ≤ r ^ (k + 1) * r :=
                mul_le_mul h2 hpow (norm_nonneg _) (pow_nonneg hr0 _)
            _ = r ^ (k + 1 + 1) := (pow_succ r (k + 1)).symm
        · rw [norm_mul, norm_pow]
          have hQ := powTaylorRemainder_le n hvn (hd1.trans hu.le)
          have h2' : ‖d‖ ≤ r ^ (k + 1) := hdn ▸ h2
          calc ‖d‖ ^ 2 * ‖powTaylorRemainder v d n‖ ≤ (r ^ (k + 1) * r) * 1 := by
                rw [pow_two]
                exact mul_le_mul (mul_le_mul h2' hd1 (norm_nonneg _) (pow_nonneg hr0 _)) hQ
                  (norm_nonneg _) (by positivity)
            _ = r ^ (k + 1 + 1) := by rw [mul_one, ← pow_succ]
  have hstep : ∀ k, dist (vs k) (vs (k + 1)) ≤ r * r ^ k := by
    intro k
    rw [hvs, dist_eq_norm]
    have : vs k - g (vs k) = (vs k ^ (n + 2) - u) / m := by simp only [g]; ring
    rw [this, norm_div, hm, div_one, ← pow_succ']
    exact (inv k).2
  have hc : CauchySeq vs := cauchySeq_of_le_geometric r r hu hstep
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, ?_, ?_⟩
  · have t1 : Tendsto (fun k => vs k ^ (n + 2) - u) atTop (𝓝 (v ^ (n + 2) - u)) :=
      ((continuous_pow (n + 2)).tendsto v |>.comp hv).sub_const u
    have t2 : Tendsto (fun k => vs k ^ (n + 2) - u) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun k => (inv k).2)
      have := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hu
      simpa [pow_succ] using this.mul_const r
    have := tendsto_nhds_unique t1 t2
    exact sub_eq_zero.1 this
  · have hcl : IsClosed {x : F | ‖x - 1‖ ≤ r} :=
      isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    exact hcl.mem_of_tendsto hv (Eventually.of_forall fun k => (inv k).1)

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
