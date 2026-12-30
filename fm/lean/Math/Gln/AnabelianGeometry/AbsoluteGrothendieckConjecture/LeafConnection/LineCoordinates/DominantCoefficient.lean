import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.PowerSeriesBounds

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
open PowerSeries Filter Topology
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC]

def isLastDominantIndex (ρ : ℝ) (f : PowerSeries CC) (N : ℕ) (a : ℝ) : Prop :=
  0 < a ∧ coeffBoundedAtRadius ρ f a ∧ ‖coeff N f‖ * ρ ^ N = a ∧ ∀ n, N < n → ‖coeff n f‖ * ρ ^ n < a

theorem c1_top_ex {ρ : ℝ} (h0 : 0 < ρ) {f : PowerSeries CC} (hf : IsRestricted ρ f) (hne : f ≠ 0) :
    ∃ N a, isLastDominantIndex ρ f N a := by
  have ht := (isRestricted_iff ρ f).1 hf
  have hfin : ∀ b : ℝ, 0 < b → {n : ℕ | b ≤ ‖coeff n f‖ * ρ ^ n}.Finite := fun b hb => by
    have := ht.eventually (gt_mem_nhds hb)
    rw [eventually_cofinite] at this
    simpa using this
  obtain ⟨n0, hn0⟩ : ∃ n, coeff n f ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (PowerSeries.ext fun n => by simp [hc n])
  have hp : 0 < ‖coeff n0 f‖ * ρ ^ n0 := by have := norm_pos_iff.2 hn0; positivity
  obtain ⟨n1, h1, h1m⟩ := Set.exists_max_image _ (fun n => ‖coeff n f‖ * ρ ^ n) (hfin _ hp) ⟨n0, Set.mem_setOf.2 le_rfl⟩
  have hp1 : 0 < ‖coeff n1 f‖ * ρ ^ n1 := hp.trans_le h1
  have hb : coeffBoundedAtRadius ρ f (‖coeff n1 f‖ * ρ ^ n1) := fun n => by
    by_cases h : ‖coeff n0 f‖ * ρ ^ n0 ≤ ‖coeff n f‖ * ρ ^ n
    · exact h1m n h
    · exact (not_le.1 h).le.trans h1
  obtain ⟨N, hN, hNm⟩ := Set.exists_max_image _ (fun n : ℕ => n) (hfin _ hp1) ⟨n1, Set.mem_setOf.2 le_rfl⟩
  exact ⟨N, _, hp1, hb, le_antisymm (hb N) hN, fun n hn => not_le.1 fun h => absurd (hNm n h) hn.not_ge⟩

variable [IsUltrametricDist CC]

theorem c1_top_mul {ρ : ℝ} (h0 : 0 < ρ) {f g : PowerSeries CC} {N M : ℕ} {a b : ℝ} (hf : isLastDominantIndex ρ f N a)
    (hg : isLastDominantIndex ρ g M b) : isLastDominantIndex ρ (f * g) (N + M) (a * b) := by
  obtain ⟨ha, hfb, hfe, hfl⟩ := hf
  obtain ⟨hb, hgb, hge, hgl⟩ := hg
  have key : ∀ i j n : ℕ, i + j = n → (N < i ∨ M < j) → ‖coeff i f * coeff j g‖ * ρ ^ n < a * b := by
    intro i j n h hij
    rw [c1_term f g h]
    rcases hij with hi | hj
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hfl i hi) (hgb j) (by positivity) hb
    · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hfb i) (hgl j hj) (by positivity) ha
  refine ⟨by positivity, c1_bd_mul h0.le hfb hgb, ?_, fun n hn => ?_⟩
  · refine le_antisymm (c1_bd_mul h0.le hfb hgb _) (not_lt.1 fun hl => ?_)
    have hm : (N, M) ∈ Finset.HasAntidiagonal.antidiagonal (N + M) := Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    have e := coeff_mul (N + M) f g
    rw [← Finset.add_sum_erase _ _ hm, ← sub_eq_iff_eq_add, sub_eq_add_neg] at e
    have h2 := c1_sum_lt ((Finset.HasAntidiagonal.antidiagonal (N + M)).erase (N, M))
      (fun x => coeff x.1 f * coeff x.2 g) (w := ρ ^ (N + M)) (by positivity) (mul_pos ha hb) fun x hx => by
        obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hx
        have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 h2
        refine key _ _ _ h3 ?_
        by_contra hc
        exact h1 (Prod.ext (by simp only; omega) (by simp only; omega))
    rw [← norm_neg] at h2
    have h3 := (c1_add_le (by positivity) (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt hl h2)
    rw [e, c1_term f g rfl, hfe, hge] at h3
    exact lt_irrefl _ h3
  · rw [coeff_mul]
    refine c1_sum_lt _ _ (by positivity) (mul_pos ha hb) fun x hx => ?_
    have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    exact key _ _ _ h3 (by omega)

theorem c1_top_pow {ρ : ℝ} (h0 : 0 < ρ) {f : PowerSeries CC} {N : ℕ} {a : ℝ} (hf : isLastDominantIndex ρ f N a) (k : ℕ) :
    isLastDominantIndex ρ (f ^ (k + 1)) ((k + 1) * N) (a ^ (k + 1)) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have := c1_top_mul h0 ih hf
    rwa [← pow_succ, ← pow_succ, ← Nat.succ_mul] at this

theorem c1_bd_of_pow {ρ σ C : ℝ} (h0 : 0 < ρ) (hσ : 0 < σ) {f : PowerSeries CC} (hf : IsRestricted ρ f)
    (h : ∀ n : ℕ, coeffBoundedAtRadius ρ (f ^ n) (C * σ ^ n)) : coeffBoundedAtRadius ρ f σ := by
  by_cases hne : f = 0
  · intro n; simp [hne, hσ.le]
  obtain ⟨N, a, ht⟩ := c1_top_ex h0 hf hne
  refine c1_bd_mono ht.2.1 (c1_pow_le (C := C) hσ fun n => ?_)
  rcases n with _ | n
  · simpa using h 0 0
  · rw [← (c1_top_pow h0 ht n).2.2.1]; exact h _ _

theorem c1_dom {x q e : PowerSeries CC} {c : CC} {ε : ℝ} (hε : ε < 1) (hx0 : constantCoeff x = 0)
    (hx : IsRestricted 1 x) (hq : IsRestricted 1 q) (he : coeffBoundedAtRadius 1 e ε) (h : X = C c + x * q + e) :
    coeffBoundedAtRadius 1 x ‖coeff 1 x‖ := by
  have hc : ∀ n, coeff (n + 1) (x * q) = coeff (n + 1) (X : PowerSeries CC) - coeff (n + 1) e := fun n => by
    conv_rhs => rw [h]
    simp
  have he' : ∀ n, ‖coeff n e‖ < 1 := fun n => by simpa using (he n).trans_lt hε
  have h1 : 1 ≤ ‖coeff 1 (x * q)‖ := by
    by_contra hl
    have h2 := IsUltrametricDist.norm_add_le_max (coeff 1 (x * q)) (coeff 1 e)
    rw [hc 0, sub_add_cancel, coeff_one_X, norm_one, ← coeff_one_X (R := CC), ← hc 0] at h2
    exact absurd h2 (max_lt (not_le.1 hl) (he' 1)).not_ge
  have hne : x * q ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
  obtain ⟨N, a, hN⟩ := c1_top_ex one_pos hx (left_ne_zero_of_mul hne)
  obtain ⟨M, b, hM⟩ := c1_top_ex one_pos hq (right_ne_zero_of_mul hne)
  have hT := c1_top_mul one_pos hN hM
  have hab : 1 ≤ a * b := h1.trans (by simpa using hT.2.1 1)
  have hN0 : N ≠ 0 := by
    rintro rfl
    have := hN.2.2.1
    simp [hx0] at this
    exact hN.1.ne this
  have hN1 : N = 1 := by
    by_contra hn
    obtain ⟨k, hk⟩ : ∃ k, N + M = k + 1 + 1 := ⟨N + M - 2, by omega⟩
    have := hT.2.2.1
    rw [hk, hc, coeff_X, if_neg (by omega), zero_sub, norm_neg, one_pow, mul_one] at this
    exact absurd (he' (k + 1 + 1)) (this ▸ hab).not_gt
  subst hN1
  have := hN.2.2.1
  rw [one_pow, mul_one] at this
  rw [this]; exact hN.2.1

theorem c1_shift {ρ : ℝ} (h0 : 0 < ρ) {f : PowerSeries CC} (hf : IsRestricted ρ f) :
    ∃ Q : PowerSeries CC, f = C (constantCoeff f) + X * Q ∧ IsRestricted ρ Q := by
  refine ⟨mk fun n => coeff (n + 1) f, ?_, ?_⟩
  · rw [add_comm]; exact eq_X_mul_shift_add_const f
  · rw [isRestricted_iff'] at hf ⊢
    have := ((tendsto_add_atTop_iff_nat 1).2 hf).mul_const ρ⁻¹
    rw [zero_mul] at this
    refine this.congr fun n => ?_
    rw [coeff_mk, pow_succ]; field_simp

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
