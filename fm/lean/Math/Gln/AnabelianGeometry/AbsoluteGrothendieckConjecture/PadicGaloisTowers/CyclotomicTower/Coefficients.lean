import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Level

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem isPrimitiveRoot_pow_prime_pow_sub {m j : ℕ} (hjm : j ≤ m) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    IsPrimitiveRoot (ζ ^ p ^ (m - j)) (p ^ j) := by
  have h := hζ.pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) (pow_dvd_pow p (Nat.sub_le m j))
  rwa [Nat.pow_div (Nat.sub_le m j) hp.out.pos, Nat.sub_sub_self hjm] at h

theorem totient_prime_pow_eq_pow_mul_totient {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (p ^ m).totient = p ^ (m - j) * (p ^ j).totient := by
  rw [Nat.totient_prime_pow hp.out (by omega), Nat.totient_prime_pow hp.out (by omega),
    ← mul_assoc, ← pow_add]
  congr 2; omega

theorem norm_primitiveRoot_pow_sub_one {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ (p ^ m)) : ‖ζ ^ p ^ (m - j) - 1‖ = ‖ζ - 1‖ ^ p ^ (m - j) := by
  have h1 := normRootOfUnitySubOne_holds p m (by omega) ζ hζ
  have h2 := normRootOfUnitySubOne_holds p j hj _ (isPrimitiveRoot_pow_prime_pow_sub hjm hζ)
  rw [totient_prime_pow_eq_pow_mul_totient hj hjm, pow_mul] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    (Nat.totient_pos.2 (pow_pos hp.out.pos j)).ne').1 (h2.trans h1.symm)

theorem cyclotomicTower_norm_mem_zpow {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    ∀ x ∈ cyclotomicLayer p (ζ ^ p ^ (m - j)), x ≠ 0 →
      ∃ k : ℤ, ‖x‖ = ‖ζ - 1‖ ^ (((p ^ (m - j) : ℕ) : ℤ) * k) := by
  intro x hx hx0
  obtain ⟨k, hk⟩ := exists_norm_eq_zpow_of_mem_cyclotomicLayer hj (isPrimitiveRoot_pow_prime_pow_sub hjm hζ) hx hx0
  refine ⟨k, ?_⟩
  rw [hk, norm_primitiveRoot_pow_sub_one hj hjm hζ, zpow_mul, zpow_natCast]

theorem mem_cyclotomicLayer_of_mem_maxUnramified (z : ℂ_[p]) {x : ℂ_[p]} (hx : x ∈ completedMaxUnramified p) : x ∈ cyclotomicLayer p z :=
  (cyclotomicLayer p z).algebraMap_mem (⟨x, hx⟩ : completedMaxUnramified p)

theorem mul_sum_pow_mul_eq_cyclic_shift (N' : ℕ) (z c : ℂ_[p]) (a : ℕ → ℂ_[p]) (hc : z ^ (N' + 1) = c) :
    z * ∑ i ∈ Finset.range (N' + 1), z ^ i * a i =
      ∑ i ∈ Finset.range (N' + 1), z ^ i * (if i = 0 then c * a N' else a (i - 1)) := by
  subst hc
  conv_rhs => rw [Finset.sum_range_succ']
  conv_lhs => rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, one_mul]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by ring)
  · ring

theorem cyclotomicTower_span_powers {m j : ℕ} (_hjm : j ≤ m) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ m))
    {y : ℂ_[p]} (hy : y ∈ cyclotomicLayer p ζ) :
    ∃ a : ℕ → ℂ_[p], (∀ i, a i ∈ cyclotomicLayer p (ζ ^ p ^ (m - j))) ∧
      y = ∑ i ∈ Finset.range (p ^ (m - j)), ζ ^ i * a i := by
  have hζj : ζ ^ p ^ (m - j) ∈ cyclotomicLayer p (ζ ^ p ^ (m - j)) :=
    IntermediateField.mem_adjoin_simple_self _ _
  generalize hKj : cyclotomicLayer p (ζ ^ p ^ (m - j)) = Kj at hζj ⊢
  obtain ⟨N', hN'⟩ : ∃ N', p ^ (m - j) = N' + 1 :=
    ⟨p ^ (m - j) - 1, by have := pow_pos hp.out.pos (m - j); omega⟩
  have hc : ζ ^ (N' + 1) = ζ ^ p ^ (m - j) := by rw [hN']
  generalize ζ ^ p ^ (m - j) = c at hζj hc
  rw [hN']
  let P : ℂ_[p] → Prop := fun y => ∃ a : ℕ → ℂ_[p], (∀ i, a i ∈ Kj) ∧
    y = ∑ i ∈ Finset.range (N' + 1), ζ ^ i * a i
  have hPc : ∀ x ∈ Kj, P x := by
    intro x hx
    refine ⟨fun i => if i = 0 then x else 0, fun i => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact hx
      · exact zero_mem _
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have hPadd : ∀ x y, P x → P y → P (x + y) := by
    rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨fun i => a i + b i, fun i => add_mem (ha i) (hb i), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hPζ : ∀ x, P x → P (ζ * x) := by
    rintro x ⟨a, ha, rfl⟩
    refine ⟨fun i => if i = 0 then c * a N' else a (i - 1), fun i => ?_, mul_sum_pow_mul_eq_cyclic_shift N' ζ c a hc⟩
    dsimp only; split_ifs
    · exact mul_mem hζj (ha _)
    · exact ha _
  have hPpow : ∀ x ∈ Kj, ∀ i : ℕ, P (ζ ^ i * x) := by
    intro x hx i
    induction i with
    | zero => rw [pow_zero, one_mul]; exact hPc x hx
    | succ i ih => rw [pow_succ', mul_assoc]; exact hPζ _ ih
  obtain ⟨f, hf, -, rfl⟩ := exists_eval_natDegree_lt_totient (pow_pos hp.out.pos m) hζ hy
  rw [eval_eq_sum_range]
  refine Finset.sum_induction _ P hPadd (hPc 0 (zero_mem _)) (fun i _ => ?_)
  rw [mul_comm]
  exact hPpow _ (hKj ▸ mem_cyclotomicLayer_of_mem_maxUnramified _ (hf i)) i

theorem exists_polynomial_coeff_mem_subfield {N : ℕ} (hN : 0 < N) (a : Fin N → ℂ_[p]) (S : Subfield ℂ_[p])
    (ha : ∀ i, a i ∈ S) (x : ℂ_[p]) :
    ∃ f : ℂ_[p][X], (∀ n, f.coeff n ∈ S) ∧ (∀ i : Fin N, f.coeff i = a i) ∧ f.natDegree < N ∧
      f.eval x = ∑ k : Fin N, x ^ (k : ℕ) * a k := by
  classical
  refine ⟨∑ k : Fin N, C (a k) * X ^ (k : ℕ), fun n => ?_, fun i => ?_, ?_, ?_⟩
  · rw [finsetSum_coeff]
    refine S.sum_mem (fun k _ => ?_)
    rw [coeff_C_mul_X_pow]; split_ifs
    · exact ha k
    · exact zero_mem _
  · rw [finsetSum_coeff, Finset.sum_eq_single i]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro b _ hb
      rw [coeff_C_mul_X_pow, if_neg (fun h => hb (Fin.ext h.symm))]
    · intro h; exact absurd (Finset.mem_univ i) h
  · by_cases h0 : (∑ k : Fin N, C (a k) * X ^ (k : ℕ)) = 0
    · rw [h0, natDegree_zero]; exact hN
    · exact (natDegree_lt_iff_degree_lt h0).2 (degree_sum_fin_lt a)
  · rw [eval_finsetSum]
    exact Finset.sum_congr rfl (fun k _ => by rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm])

theorem norm_coeff_le_prime_mul_norm_sum {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ (p ^ m)) (a : Fin (p ^ (m - j)) → ℂ_[p])
    (ha : ∀ i, a i ∈ cyclotomicLayer p (ζ ^ p ^ (m - j))) (i : Fin (p ^ (m - j))) :
    ‖a i‖ ≤ p * ‖∑ k : Fin (p ^ (m - j)), ζ ^ (k : ℕ) * a k‖ := by
  have hN : 0 < p ^ (m - j) := pow_pos hp.out.pos _
  obtain ⟨f, hfS, hfa, hfd, hfe⟩ :=
    exists_polynomial_coeff_mem_subfield hN a (cyclotomicLayer p (ζ ^ p ^ (m - j))).toSubfield ha ζ
  generalize hy : (∑ k : Fin (p ^ (m - j)), ζ ^ (k : ℕ) * a k) = y at hfe ⊢
  obtain ⟨hs0, hs1, -⟩ := norm_eq_norm_sub_one_zpow_totient_mul (by omega) hζ
  have hg := taylor_coeff_mem_subfield _ f (one_mem _) hfS
  have hgd : (taylor 1 f).natDegree < p ^ (m - j) := by rw [natDegree_taylor]; exact hfd
  have hev : (taylor 1 f).eval (ζ - 1) = y := by rw [taylor_eval, sub_add_cancel, hfe]
  obtain ⟨h1, -⟩ := exists_norm_eval_eq_norm_coeff_mul_pow ((cyclotomicLayer p (ζ ^ p ^ (m - j))) : Set ℂ_[p]) hs0 hs1 (p ^ (m - j))
    (cyclotomicTower_norm_mem_zpow hj hjm hζ) (ζ - 1) rfl (taylor 1 f) hg hgd
  rw [hev] at h1
  have hB0 : 0 ≤ ‖y‖ / ‖ζ - 1‖ ^ (p ^ (m - j) - 1) :=
    div_nonneg (norm_nonneg _) (pow_nonneg hs0.le _)
  have hgB : ∀ k, ‖(taylor 1 f).coeff k‖ ≤ ‖y‖ / ‖ζ - 1‖ ^ (p ^ (m - j) - 1) := by
    intro k
    by_cases hk : k < p ^ (m - j)
    · rw [le_div_iff₀ (pow_pos hs0 _)]
      calc ‖(taylor 1 f).coeff k‖ * ‖ζ - 1‖ ^ (p ^ (m - j) - 1)
            ≤ ‖(taylor 1 f).coeff k‖ * ‖ζ - 1‖ ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0.le hs1.le (by omega))
              (norm_nonneg _)
        _ ≤ ‖y‖ := h1 k
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact hB0
  have hft : f = taylor (-1) (taylor 1 f) := by rw [taylor_taylor, neg_add_cancel, taylor_zero]
  have hai : ‖a i‖ ≤ ‖y‖ / ‖ζ - 1‖ ^ (p ^ (m - j) - 1) := by
    rw [← hfa i, hft]
    exact taylor_bound _ (by rw [norm_neg, norm_one]) hB0 hgB _
  have hsN : (p : ℝ)⁻¹ ≤ ‖ζ - 1‖ ^ p ^ (m - j) := by
    have h2 := normRootOfUnitySubOne_holds p j hj _ (isPrimitiveRoot_pow_prime_pow_sub hjm hζ)
    rw [norm_primitiveRoot_pow_sub_one hj hjm hζ] at h2
    rw [← h2]
    exact pow_le_of_le_one (pow_nonneg hs0.le _) (pow_le_one₀ hs0.le hs1.le)
      (Nat.totient_pos.2 (pow_pos hp.out.pos j)).ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h1p : 1 ≤ (p : ℝ) * ‖ζ - 1‖ ^ (p ^ (m - j) - 1) := by
    have : ‖ζ - 1‖ ^ p ^ (m - j) ≤ ‖ζ - 1‖ ^ (p ^ (m - j) - 1) :=
      pow_le_pow_of_le_one hs0.le hs1.le (by omega)
    calc (1 : ℝ) = p * (p : ℝ)⁻¹ := (mul_inv_cancel₀ hp0.ne').symm
      _ ≤ p * ‖ζ - 1‖ ^ (p ^ (m - j) - 1) := mul_le_mul_of_nonneg_left (hsN.trans this) hp0.le
  refine hai.trans ?_
  rw [div_le_iff₀ (pow_pos hs0 _)]
  nlinarith [norm_nonneg y]

variable (p) in
theorem cyclotomicLayerCoefficients_holds : cyclotomicLayerCoefficients p := by
  intro m j hj hjm ζ hζ
  refine ⟨fun y hy => ?_, fun a ha i => norm_coeff_le_prime_mul_norm_sum hj hjm hζ a ha i⟩
  obtain ⟨a, ha, hya⟩ := cyclotomicTower_span_powers hjm hζ hy
  exact ⟨fun i => a i, fun i => ha i, by rw [hya, Finset.sum_range (fun i => ζ ^ i * a i)]⟩

theorem compatible_roots_add_pow_eq (ζ : ℕ → ℂ_[p]) (hc : ∀ j, ζ (j + 1) ^ p = ζ j) (j d : ℕ) :
    ζ (j + d) ^ p ^ d = ζ j := by
  induction d with
  | zero => rw [pow_zero, pow_one, Nat.add_zero]
  | succ d ih => rw [← Nat.add_assoc, pow_succ', pow_mul, hc, ih]

variable (p) in
theorem cyclotomicTowerOfCompatibleRoots_holds : cyclotomicTowerOfCompatibleRoots p := by
  intro ζ hζ hc j m hj hjm
  have hpow : ζ m ^ p ^ (m - j) = ζ j := by
    have := compatible_roots_add_pow_eq ζ hc j (m - j)
    rwa [Nat.add_sub_cancel' hjm] at this
  have hK : AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.completedMaxUnramifiedAdjoin p (ζ j) = cyclotomicLayer p (ζ m ^ p ^ (m - j)) := by
    rw [hpow]; rfl
  obtain ⟨hsp, hbd⟩ := cyclotomicLayerCoefficients_holds p m j hj hjm (ζ m) (hζ m)
  refine ⟨fun c hcK hsum i => ?_, fun y hy => ?_⟩
  · have h := hbd c (fun k => hK ▸ hcK k) i
    have h0 : ∑ k : Fin (p ^ (m - j)), ζ m ^ (k : ℕ) * c k = 0 := by
      rw [← hsum]; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [h0, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  · obtain ⟨a, ha, hya⟩ := hsp y hy
    have hya' : y = ∑ k : Fin (p ^ (m - j)), a k * ζ m ^ (k : ℕ) := by
      rw [hya]; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    refine ⟨a, fun k => hK ▸ ha k, hya', fun i => ?_⟩
    have := hbd a ha i
    rwa [← hya] at this

end AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂
