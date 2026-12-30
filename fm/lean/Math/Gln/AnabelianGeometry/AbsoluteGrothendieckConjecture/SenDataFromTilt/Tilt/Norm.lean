import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Tilt.Field

namespace AbsoluteGrothendieck.SenDataFromTilt.T1

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Ideal Filter Topology

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

instance tiltField_normedField : NormedField (TiltField p) := (tiltAbsoluteValue p).toNormedField

variable {p}

theorem tiltField_norm_def (x : TiltField p) : ‖x‖ = ‖tiltFieldSharp p x‖ := rfl

theorem tiltField_norm_eq_norm_untiltHom (a : TiltIntegers p) : ‖tiltIntegersInclusion p a‖ = ‖untiltHom p a‖ := by
  rw [tiltField_norm_def, tiltFieldSharp_alg]

variable (p)

instance tiltField_isUltrametricDist : IsUltrametricDist (TiltField p) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (fun x y => tiltFieldSharp_add_le x y)

theorem padicComplex_exists_compatible_roots (y : ℂ_[p]) : ∃ r : ℕ → ℂ_[p], r 0 = y ∧ ∀ n, r (n + 1) ^ p = r n := by
  let t : ℕ → ℂ_[p] := fun n => Nat.rec (motive := fun _ => ℂ_[p]) y
    (fun _ w => Classical.choose (IsAlgClosed.exists_pow_nat_eq w hp.out.pos)) n
  exact ⟨t, rfl, fun n => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (t n) hp.out.pos)⟩

variable {p}

theorem exists_untiltHom_eq_of_norm_le_one (y : ℂ_[p]) (hy : ‖y‖ ≤ 1) : ∃ a : TiltIntegers p, untiltHom p a = y := by
  obtain ⟨r, hr0, hr⟩ := padicComplex_exists_compatible_roots p y
  have h0 : ‖r 0‖ ≤ 1 := hr0 ▸ hy
  refine ⟨preTiltOfRootSystem r h0 hr, ?_⟩
  rw [untiltHom_apply, preTiltOfRootSystem_untilt]
  exact hr0

variable (p)

theorem tiltField_exists_ne_zero_norm_ne_one : ∃ x : TiltField p, x ≠ 0 ∧ ‖x‖ ≠ 1 := by
  obtain ⟨a, ha⟩ := exists_untiltHom_eq_of_norm_le_one (p : ℂ_[p]) (padicComplex_norm_prime_lt_one₄ p).le
  refine ⟨tiltIntegersInclusion p a, fun h => ?_, ?_⟩
  · have := congrArg norm h
    rw [tiltField_norm_eq_norm_untiltHom, ha, norm_zero] at this
    exact (padicComplex_norm_prime_pos p).ne' this
  · rw [tiltField_norm_eq_norm_untiltHom, ha]; exact (padicComplex_norm_prime_lt_one₄ p).ne

instance tiltField_nontriviallyNormedField : NontriviallyNormedField (TiltField p) :=
  NontriviallyNormedField.ofNormNeOne (tiltField_exists_ne_zero_norm_ne_one p)

instance tiltField_charP₂ : CharP (TiltField p) p :=
  charP_of_injective_algebraMap (IsFractionRing.injective (TiltIntegers p) (TiltField p)) p

instance tiltField_perfectRing : PerfectRing (TiltField p) p := by
  have : ExpChar (TiltField p) p := ExpChar.prime hp.out
  refine PerfectRing.ofSurjective _ p (fun x => ?_)
  obtain ⟨a, s, hs, rfl⟩ := tiltField_exists_eq_div x
  obtain ⟨a', rfl⟩ := (frobeniusEquiv (TiltIntegers p) p).surjective a
  obtain ⟨s', rfl⟩ := (frobeniusEquiv (TiltIntegers p) p).surjective s
  refine ⟨tiltIntegersInclusion p a' / tiltIntegersInclusion p s', ?_⟩
  simp only [frobenius_def, frobeniusEquiv_apply, div_pow, map_pow]

theorem exists_norm_prime_pow_prime_pow_lt (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, ‖(p : ℂ_[p])‖ ^ (p ^ n) < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (padicComplex_norm_prime_lt_one₄ p)
  refine ⟨n, lt_of_le_of_lt ?_ hn⟩
  exact pow_le_pow_of_le_one (norm_nonneg _) (padicComplex_norm_prime_lt_one₄ p).le (Nat.lt_pow_self hp.out.one_lt).le

variable {p}

theorem exists_limit_tiltIntegers_of_cauchy (w : ℕ → TiltIntegers p) (hw : ∀ n : ℕ, ∃ M, ∀ m ≥ M, ∀ k ≥ M,
    ‖untiltHom p (w m - w k)‖ ≤ ‖(p : ℂ_[p])‖ ^ (p ^ n)) :
    ∃ L : TiltIntegers p, ∀ n, ∃ M, ∀ m ≥ M, ‖untiltHom p (w m - L)‖ ≤ ‖(p : ℂ_[p])‖ ^ (p ^ n) := by
  choose M hM using hw
  let M' : ℕ → ℕ := fun n => (Finset.range (n + 1)).sup M
  have hM' : ∀ n i, i ≤ n → M i ≤ M' n := fun n i hi =>
    Finset.le_sup (f := M) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hc : ∀ n m k, M n ≤ m → M n ≤ k → PreTilt.coeff n (w m) = PreTilt.coeff n (w k) := by
    intro n m k hm hk
    rw [← sub_eq_zero, ← map_sub, tiltIntegers_coeff_eq_zero_iff]
    exact hM n m hm k hk
  let L : TiltIntegers p := (⟨fun n => PreTilt.coeff n (w (M' n)), fun n => by
      show PreTilt.coeff (n + 1) (w (M' (n + 1))) ^ p = PreTilt.coeff n (w (M' n))
      rw [PreTilt.coeff_pow_p]
      exact hc n _ _ (hM' (n + 1) n (Nat.le_succ n)) (hM' n n le_rfl)⟩ :
    Perfection (ModP (unitBallSubring ℂ_[p]) p) p)
  refine ⟨L, fun n => ⟨M n, fun m hm => ?_⟩⟩
  rw [← tiltIntegers_coeff_eq_zero_iff, map_sub, sub_eq_zero]
  exact hc n m (M' n) hm (hM' n n le_rfl)

variable (p)

instance tiltField_completeSpace : CompleteSpace (TiltField p) := by
  refine Metric.complete_of_cauchySeq_tendsto (fun u hu => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hu 1 one_pos
  have hb : ∀ m, ∃ a, u (m + N) - u N = tiltIntegersInclusion p a := fun m => exists_tiltIntegers_of_norm_tiltFieldSharp_le_one (by
    rw [← tiltField_norm_def, ← dist_eq_norm]; exact (hN (m + N) (Nat.le_add_left N m)).le)
  choose w hw using hb
  have hcau : ∀ n : ℕ, ∃ M, ∀ m ≥ M, ∀ k ≥ M,
      ‖untiltHom p (w m - w k)‖ ≤ ‖(p : ℂ_[p])‖ ^ (p ^ n) := by
    intro n
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu _ (pow_pos (padicComplex_norm_prime_pos p) (p ^ n))
    refine ⟨M, fun m hm k hk => ?_⟩
    have : tiltIntegersInclusion p (w m - w k) = u (m + N) - u (k + N) := by
      rw [map_sub, ← hw, ← hw]; ring
    rw [← tiltField_norm_eq_norm_untiltHom, this, ← dist_eq_norm]
    exact (hM _ (by omega) _ (by omega)).le
  obtain ⟨L, hL⟩ := exists_limit_tiltIntegers_of_cauchy w hcau
  refine ⟨u N + tiltIntegersInclusion p L, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat N, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_norm_prime_pow_prime_pow_lt p ε hε
  obtain ⟨M, hM⟩ := hL n
  refine ⟨M, fun m hm => ?_⟩
  have : u (m + N) - (u N + tiltIntegersInclusion p L) = tiltIntegersInclusion p (w m - L) := by
    rw [map_sub, ← hw]; ring
  rw [dist_eq_norm, this, tiltField_norm_eq_norm_untiltHom]
  exact lt_of_le_of_lt (hM m hm) hn

end

end AbsoluteGrothendieck.SenDataFromTilt.T1
