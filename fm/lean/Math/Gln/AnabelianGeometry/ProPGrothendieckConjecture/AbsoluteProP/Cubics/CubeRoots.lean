import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Cubics.CyclicCubeRoots

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField

private theorem q1_root {F : Type} [Field F] {d r : F} (hd : d ≠ 1) (h : r ^ 3 = 3 * d * r + d + d ^ 2) : ∃ x, x ^ 3 = d ∧ r = x + x ^ 2 := by
  have h1 := sub_ne_zero.2 hd
  refine ⟨(r ^ 2 - r - 2 * d) / (d - 1), ?_, ?_⟩
  · field_simp
    linear_combination (r ^ 3 - 3 * r ^ 2 + (3 - 3 * d) * r + d ^ 2 + 4 * d - 1) * h
  · field_simp
    linear_combination -(r - 2) * h

private theorem q1_full {p : ℕ} (hP : p.Prime) (hp : p ≠ 2) (hp3 : p ≠ 3) {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (hnat : ∀ n : ℕ, ‖(n : K)‖ < 1 ↔ p ∣ n) {d ω : K} (hω : ω ^ 2 + ω + 1 = 0) (hd1 : ‖d‖ < 1) (hd0 : d ≠ 0)
    (hmax : ∀ t : K, ‖t‖ < 1 → ‖t‖ ≤ ‖d‖) (a : Fin 3 → L) (hL : ∀ M : IntermediateField K L, (∀ i, a i ∈ M) → M = ⊤)
    (ha : ∀ t : L, t ^ 3 - 3 * algebraMap K L d * t - algebraMap K L d - algebraMap K L d ^ 2 = (t - a 0) * (t - a 1) * (t - a 2))
    (i j : ℕ) (y : L) (h : cr a ^ i * (1 - cr a) ^ j = y ^ p) : p ∣ i ∧ p ∣ j := by
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨x, hx, h0⟩ := q1_root (d := algebraMap K L d) (r := a 0)
    (by rw [← map_one (algebraMap K L), (algebraMap K L).injective.ne_iff]; rintro rfl; simp at hd1) (by linear_combination ha (a 0))
  have s1 : a 2 = -a 0 - a 1 := by linear_combination (ha 1 + ha (-1) - 2 * ha 0) / 2
  have s2 : a 0 * a 1 + a 0 * a 2 + a 1 * a 2 = -3 * x ^ 3 := by linear_combination (ha (-1) - ha 1) / 2 + 3 * hx
  obtain ⟨η, hη, h1⟩ : ∃ η : K, η ^ 2 + η + 1 = 0 ∧ a 1 = algebraMap K L η * x + algebraMap K L η ^ 2 * x ^ 2 := by
    have hw := congrArg (algebraMap K L) hω
    rw [map_add, map_add, map_pow, map_one, map_zero] at hw
    have : (a 1 - (algebraMap K L ω * x + algebraMap K L ω ^ 2 * x ^ 2)) * (a 1 - (algebraMap K L ω ^ 2 * x + algebraMap K L ω * x ^ 2)) = 0 := by
      rw [s1, h0] at s2
      generalize algebraMap K L ω = w at hw ⊢
      linear_combination -s2 + (-a 1 * (x + x ^ 2) + (w - 1) * (x ^ 2 + x ^ 4) + (w ^ 2 - w + 1) * x ^ 3) * hw
    rcases mul_eq_zero.1 this with h2 | h2
    · exact ⟨ω, hω, sub_eq_zero.1 h2⟩
    · refine ⟨ω ^ 2, by linear_combination (ω ^ 2 - ω + 1) * hω, ?_⟩
      rw [map_pow]
      linear_combination h2 - x ^ 2 * algebraMap K L ω * (algebraMap K L ω - 1) * hw
  have he := congrArg (algebraMap K L) hη
  rw [map_add, map_add, map_pow, map_one, map_zero] at he
  have hr : Module.finrank K L ≤ 3 := by
    have m := mem_adjoin_simple_self K x
    have m0 : a 0 ∈ K⟮x⟯ := h0 ▸ add_mem m (pow_mem m _)
    have m1 : a 1 ∈ K⟮x⟯ := h1 ▸ add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) m) (mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _) (pow_mem m _))
    have m2 : a 2 ∈ K⟮x⟯ := s1 ▸ sub_mem (neg_mem m0) m1
    have h2 := adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) x)
    rw [hL K⟮x⟯ (fun i => by fin_cases i <;> assumption), finrank_top'] at h2
    have h3 := natDegree_le_natDegree (minpoly.min K x (monic_X_pow_sub_C d (n := 3) (by norm_num)) (by simp [hx]))
    rw [natDegree_X_pow_sub_C] at h3
    omega
  letI := spectralNorm.normedField K L
  haveI : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  have hn : ∀ c : K, ‖algebraMap K L c‖ = ‖c‖ := fun c => spectralNorm_extends c
  have hxd : ‖x‖ ^ 3 = ‖d‖ := by rw [← norm_pow, hx, hn]
  have hx1 : ‖x‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 (hxd ▸ hd1)
  have hx0 : x ≠ 0 := by rintro rfl; exact hd0 (by simpa using hxd.symm)
  have hlt : ∀ c : K, ‖algebraMap K L c‖ < 1 → ‖algebraMap K L c‖ < ‖x‖ := fun c hc => by
    rw [hn] at hc ⊢
    exact (hmax c hc).trans_lt (hxd ▸ pow_lt_self_of_lt_one₀ (norm_pos_iff.2 hx0) hx1 (by norm_num))
  have hmx : ∀ t : L, ‖t‖ < 1 → ‖t‖ ≤ ‖x‖ := fun t ht => by
    have h2 := (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) t)).ne'
    have h3 : ‖t‖ ^ (minpoly K t).natDegree = ‖(minpoly K t).coeff 0‖ := by
      change spectralNorm K L t ^ _ = _
      rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) h2]
    have h4 := hmax _ (h3 ▸ pow_lt_one₀ (norm_nonneg _) ht h2)
    rw [← h3, ← hxd] at h4
    exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (norm_nonneg _)
      ((pow_le_pow_of_le_one (norm_nonneg _) ht.le ((minpoly.natDegree_le t).trans hr)).trans h4)
  have hA := hlt (4 * ((6 * i : ℕ) * η + (6 * j : ℕ) - ((6 * i : ℕ) + (6 * j : ℕ)) * η ^ 2))
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat] at hA
  generalize algebraMap K L η = e at h1 he hA
  have he3 : e ^ 3 = 1 := by linear_combination (e - 1) * he
  have he1 : ‖e‖ = 1 := norm_eq_one_of_pow_eq_one_of_ne_zero (by norm_num) he3
  have u0 : 1 - e ^ 2 * x ≠ 0 := norm_ne_zero_iff.1 (by rw [q1_one (by simpa [he1] using hx1)]; exact one_ne_zero)
  have e1 : e - 1 ≠ 0 := by
    intro h2
    have : (3 : L) = 0 := by linear_combination he - (e + 2) * h2
    norm_num at this
  have c1 : cr a * (1 - e ^ 2 * x) = -e ^ 2 * (1 - e * x) := by
    have h2 : a 1 - a 0 = (e - 1) * x * (1 - e ^ 2 * x) := by rw [h1, h0]; linear_combination x ^ 2 * he3
    rw [cr, h2, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (mul_ne_zero e1 hx0) u0), s1, h1, h0]
    linear_combination (1 - e ^ 2 * x) * ((x - (e - 1) * x ^ 2) * he3 - (x + x ^ 2) * he)
  have c2 : (1 - cr a) * (1 - e ^ 2 * x) = -e * (1 - x) := by linear_combination -c1 + (1 - e * x) * he
  have c3 : (1 - e * x) ^ 6 = cr a ^ 6 * (1 - e ^ 2 * x) ^ 6 := by
    rw [← mul_pow, c1, mul_pow, show (-e ^ 2) ^ 6 = (e ^ 3) ^ 4 by ring, he3, one_pow, one_mul]
  have c4 : (1 - x) ^ 6 = (1 - cr a) ^ 6 * (1 - e ^ 2 * x) ^ 6 := by
    rw [← mul_pow, c2, mul_pow, show (-e) ^ 6 = (e ^ 3) ^ 2 by ring, he3, one_pow, one_mul]
  have hs := q1_step hP hp (fun n h => (hnat n).1 (by rwa [← hn, map_natCast])) he hx1 hmx
    (by rw [← map_natCast (algebraMap K L)]; exact hlt _ (by rw [hn]; exact (hnat p).2 dvd_rfl)) (6 * i) (6 * j) hA (y ^ 6) (by
      rw [pow_mul, pow_mul, c3, c4, ← pow_mul y, mul_comm 6 p, pow_mul y, ← h]
      generalize 1 - e ^ 2 * x = u
      generalize 1 - cr a = w
      ring)
  have hc : p.Coprime (2 ^ 3 * 3 ^ 2) := Nat.Coprime.mul_right (((Nat.coprime_primes hP Nat.prime_two).2 hp).pow_right _)
    (((Nat.coprime_primes hP Nat.prime_three).2 hp3).pow_right _)
  exact ⟨hc.dvd_of_dvd_mul_left (by convert hs.1 using 1; ring), hc.dvd_of_dvd_mul_left (by convert hs.2 using 1; ring)⟩

theorem q1_of (_ : L1) (_ : L2) (_ : L3) : Q1 := by
  intro p _ K _ _ _ hp hp3 ⟨ω, hω⟩
  have hP : p.Prime := Fact.out
  haveI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  haveI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hnat : ∀ n : ℕ, ‖(n : K)‖ < 1 ↔ p ∣ n := fun n => by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_natCast_lt_one_iff]
  have hK : IsCompact (Metric.ball (0 : K) 1) :=
    (isCompact_closedBall 0 1).of_isClosed_subset (IsUltrametricDist.isClosed_ball _ _) Metric.ball_subset_closedBall
  obtain ⟨z, hz, hm⟩ := hK.exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hmax : ∀ t : K, ‖t‖ < 1 → ‖t‖ ≤ ‖z‖ := fun t ht => hm (by simpa using ht)
  have hz0 : 0 < ‖z‖ := (norm_pos_iff.2 (Nat.cast_ne_zero.2 hP.ne_zero)).trans_le (hmax _ ((hnat p).2 dvd_rfl))
  obtain ⟨u, hu, hu'⟩ := q1_u (le_antisymm (IsUltrametricDist.norm_natCast_le_one K 3) (not_lt.1 fun h =>
    hp3 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_three).1 ((hnat 3).1 h)))) hω
  have hc : ∀ (c : K) (k : ℕ), k ≠ 0 → k < 3 → ‖c‖ = ‖z‖ ^ k → ∀ t, t ^ 3 ≠ c := by
    rintro _ k h0 h3 h t rfl
    rw [norm_pow] at h
    have h1 := hmax t ((pow_lt_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 (h ▸ pow_lt_one₀ hz0.le hz1 h0))
    exact ((pow_le_pow_left₀ (norm_nonneg _) h1 3).trans_lt (pow_lt_pow_right_of_lt_one₀ hz0 hz1 h3)).ne h
  haveI : NeZero p := ⟨hP.ne_zero⟩
  haveI := IsCyclotomicExtension.isGalois {p} K (CyclotomicField p K)
  haveI := IsCyclotomicExtension.finiteDimensional {p} K (CyclotomicField p K)
  haveI := isCyclic_of_injective _ ((IsCyclotomicExtension.zeta_spec p K (CyclotomicField p K)).autToPow_injective K)
  obtain ⟨d, hd, hd'⟩ : ∃ d : K, ‖d‖ = ‖z‖ ∧ ∀ x, x ^ 3 ≠ algebraMap K (CyclotomicField p K) d := by
    by_contra h
    push Not at h
    obtain ⟨α, hα⟩ := h z rfl
    obtain ⟨β, hβ⟩ := h (u * z) (by simp [hu])
    exact q1_cyc (hc _ 1 one_ne_zero (by norm_num) (by simp)) (hc _ 1 one_ne_zero (by norm_num) (by simp [hu]))
      (hc _ 2 two_ne_zero (by norm_num) (by simp [hu, sq])) (by rwa [mul_div_cancel_right₀ _ (norm_pos_iff.1 hz0)]) hα hβ
  rw [← hd] at hz1 hmax hz0
  have hev : ∀ (F : Type) [Field F] [Algebra K F] (t : F), ((cb (0, -3 * d, -d - d ^ 2)).map (algebraMap K F)).eval t =
      t ^ 3 - 3 * algebraMap K F d * t - algebraMap K F d - algebraMap K F d ^ 2 := by
    intro F _ _ t
    simp only [cb, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    simp only [map_zero, map_mul, map_neg, map_sub, map_pow, map_ofNat]
    ring
  refine ⟨(0, -3 * d, -d - d ^ 2), irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr => ?_, fun a ha i j y h => ?_⟩
  · have : (cb (0, -3 * d, -d - d ^ 2)).natDegree = 3 := by unfold cb; compute_degree!
    rw [natDegree_map, this]; decide
  · rw [IsRoot, hev] at hr
    obtain ⟨x, hx, -⟩ := q1_root (d := algebraMap K _ d) (r := r) (fun h => hd' 1 (by rw [h, one_pow])) (by linear_combination hr)
    exact hd' x hx
  · letI : NontriviallyNormedField K := ⟨⟨d⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ hz0).2 hz1⟩⟩
    have ha' : ∀ t, ((cb (0, -3 * d, -d - d ^ 2)).map (algebraMap K _)).eval t = (t - a 0) * (t - a 1) * (t - a 2) := fun t => by
      rw [ha, Fin.prod_univ_three]; simp
    have hw : ω ^ 2 + ω + 1 = 0 := mul_left_cancel₀ (sub_ne_zero.2 (hω.ne_one (by norm_num))) (by linear_combination hω.pow_eq_one)
    refine q1_full hP hp hp3 hnat hw hz1 (norm_pos_iff.1 hz0) hmax a (fun M hM => ?_) (fun t => (hev _ t).symm.trans (ha' t)) i j y h
    apply toSubalgebra_injective
    rw [top_toSubalgebra, eq_top_iff, ← SplittingField.adjoin_rootSet, Algebra.adjoin_le_iff]
    intro t ht
    have h1 := aeval_eq_zero_of_mem_rootSet ht
    rw [← eval_map_algebraMap, ha', mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at h1
    rcases h1 with (h1 | h1) | h1 <;> exact h1 ▸ hM _
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
