import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Derivations

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

variable {R : Type} [NormedField R] [IsUltrametricDist R] [CharZero R]

theorem ultrametric_norm_sum_le₄ {ι : Type} (t : Finset ι) (f : ι → R) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ t, ‖f i‖ ≤ r) : ‖∑ i ∈ t, f i‖ ≤ r :=
  Finset.sum_induction f (fun a => ‖a‖ ≤ r)
    (fun a b ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb))
    (by simpa using hr) h

theorem ultrametric_norm_sub_le₃ {a b : R} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))

theorem derivation_iterate_add (δ : Derivation ℤ R R) (n : ℕ) (a b : R) :
    δ^[n] (a + b) = δ^[n] a + δ^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem derivation_iterate_sum (δ : Derivation ℤ R R) (n : ℕ) {ι : Type} (s : Finset ι) (g : ι → R) :
    δ^[n] (∑ i ∈ s, g i) = ∑ i ∈ s, δ^[n] (g i) :=
  iterate_sum_of_map_add δ (map_add δ) n s g

theorem pow_mul_iterate_derivation_eq_descFactorial_mul (δ : Derivation ℤ R R) {y E : R} (hy : δ y = 1) {k : ℕ} (hE : y * δ E = k * E)
    (n : ℕ) : y ^ n * δ^[n] E = (k.descFactorial n : R) * E := by
  rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_range_natCast_sub]
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : δ (∏ i ∈ Finset.range n, ((k : R) - i)) = 0 := by
      rw [Finset.prod_range_natCast_sub]; exact δ.map_natCast _
    have h1 := congrArg δ ih
    rw [δ.leibniz, δ.leibniz, hc, δ.leibniz_pow, hy] at h1
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, nsmul_eq_mul] at h1
    rw [Function.iterate_succ_apply', Finset.prod_range_succ]
    rcases n with _ | n
    · simpa using hE
    · simp only [Nat.add_sub_cancel] at h1
      linear_combination y * h1 - ((n + 1 : ℕ) : R) * ih +
        (∏ i ∈ Finset.range (n + 1), ((k : R) - i)) * hE

def hasDividedPowerBound (δ : Derivation ℤ R R) (w : R) (r : ℝ) : Prop :=
  ∀ n : ℕ, ‖δ^[n] w‖ ≤ ‖(n.factorial : R)‖ * r

theorem bd_eig (δ : Derivation ℤ R R) {y E : R} (hy : δ y = 1) (hn : ‖y‖ = 1) {k : ℕ}
    (hE : y * δ E = k * E) : hasDividedPowerBound δ E ‖E‖ := by
  intro n
  have h := congrArg norm (pow_mul_iterate_derivation_eq_descFactorial_mul δ hy hE n)
  rw [norm_mul, norm_pow, hn, one_pow, one_mul, norm_mul] at h
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_descFactorial k n
  rw [h, hc, Nat.cast_mul, norm_mul]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one R c)

theorem hasDividedPowerBound_sum (δ : Derivation ℤ R R) {ι : Type} (s : Finset ι) (g : ι → R) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, hasDividedPowerBound δ (g i) ‖g i‖ ∧ ‖g i‖ ≤ r) : hasDividedPowerBound δ (∑ i ∈ s, g i) r := by
  intro n
  rw [derivation_iterate_sum]
  refine ultrametric_norm_sum_le₄ _ _ (by positivity) fun i hi => ((h i hi).1 n).trans ?_
  gcongr
  exact (h i hi).2

theorem hasDividedPowerBound_div (δ : Derivation ℤ R R) {f g : R} (hf : hasDividedPowerBound δ f ‖f‖) (hg : hasDividedPowerBound δ g ‖g‖) :
    hasDividedPowerBound δ (f / g) ‖f / g‖ := by
  by_cases h0 : g = 0
  · intro n
    rw [h0, div_zero, Function.iterate_fixed (map_zero δ), norm_zero, mul_zero]
  set w := f / g with hw
  have hfw : f = w * g := by rw [hw, div_mul_cancel₀ _ h0]
  have hgp : 0 < ‖g‖ := norm_pos_iff.2 h0
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := iterate_leibniz_of_map_add (R := R) δ.toLinearMap.toAddMonoidHom
      (fun a b => by simpa using δ.leibniz a b) n w g
    change δ^[n] (w * g) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * (δ^[k] w * δ^[n - k] g) at h1
    rw [Finset.sum_range_succ, ← hfw] at h1
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Function.iterate_zero,
      id_eq] at h1
    have h2 : ‖δ^[n] w * g‖ ≤ ‖(n.factorial : R)‖ * ‖w‖ * ‖g‖ := by
      rw [eq_sub_of_add_eq' h1.symm]
      refine ultrametric_norm_sub_le₃ ((hf n).trans (by rw [hfw, norm_mul, mul_assoc])) ?_
      refine ultrametric_norm_sum_le₄ _ _ (by positivity) fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [← Nat.choose_mul_factorial_mul_factorial hk'.le, Nat.cast_mul, Nat.cast_mul,
        norm_mul, norm_mul, norm_mul, norm_mul]
      calc _ ≤ ‖(n.choose k : R)‖ * ((‖(k.factorial : R)‖ * ‖w‖) *
            (‖((n - k).factorial : R)‖ * ‖g‖)) := by gcongr; exacts [ih k hk', hg _]
        _ = _ := by ring
    rw [norm_mul] at h2
    exact le_of_mul_le_mul_right h2 hgp

theorem norm_eigenvector_le_norm_sum (δ : Derivation ℤ R R) {y : R} (hy : δ y = 1) (hn : ‖y‖ = 1) (T : AddSubgroup R)
    (hT : ∀ w ∈ T, hasDividedPowerBound δ w ‖w‖) (E : ℕ → R) (hE : ∀ k, E k ∈ T ∧ y * δ (E k) = k * E k)
    (N : ℕ) : ∀ k < N, ‖E k‖ ≤ ‖∑ l ∈ Finset.range N, E l‖ := by
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    have h1 : y ^ N * δ^[N] (∑ l ∈ Finset.range (N + 1), E l) = (N.factorial : R) * E N := by
      rw [derivation_iterate_sum, Finset.mul_sum, Finset.sum_range_succ, pow_mul_iterate_derivation_eq_descFactorial_mul δ hy (hE N).2,
        Nat.descFactorial_self, Finset.sum_eq_zero, zero_add]
      intro l hl
      rw [pow_mul_iterate_derivation_eq_descFactorial_mul δ hy (hE l).2, Nat.descFactorial_of_lt (Finset.mem_range.1 hl)]
      simp
    have h2 := hT _ (T.sum_mem (t := Finset.range (N + 1)) fun l _ => (hE l).1) N
    have h3 := congrArg norm h1
    rw [norm_mul, norm_pow, hn, one_pow, one_mul, norm_mul] at h3
    have hpos : 0 < ‖(N.factorial : R)‖ := norm_pos_iff.2 (by exact_mod_cast N.factorial_ne_zero)
    have hN : ‖E N‖ ≤ ‖∑ l ∈ Finset.range (N + 1), E l‖ :=
      le_of_mul_le_mul_left (h3 ▸ h2) hpos
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · refine (ih k h).trans ?_
      rw [← add_sub_cancel_right (∑ l ∈ Finset.range N, E l) (E N), ← Finset.sum_range_succ]
      exact ultrametric_norm_sub_le₃ le_rfl hN
    · exact hN

theorem mono_eig {g : ℕ} (δ : Derivation ℤ R R) (y : Fin g → R) (j : Fin g)
    (hy : ∀ i, δ (y i) = if i = j then 1 else 0) (c : R) (hc : δ c = 0) (m : Fin g →₀ ℕ) :
    y j * δ (c * ∏ i, y i ^ m i) = (m j : R) * (c * ∏ i, y i ^ m i) := by
  have h1 : δ (∏ i ∈ Finset.univ.erase j, y i ^ m i) = 0 :=
    Finset.prod_induction _ (fun a => δ a = 0) (fun a b ha hb => by simp [ha, hb]) (by simp)
      (fun i hi => by simp [δ.leibniz_pow, hy, (Finset.mem_erase.1 hi).1])
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), δ.leibniz, δ.leibniz, h1, hc,
    δ.leibniz_pow, hy, if_pos rfl]
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, nsmul_eq_mul]
  rcases hm : m j with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]; ring

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
