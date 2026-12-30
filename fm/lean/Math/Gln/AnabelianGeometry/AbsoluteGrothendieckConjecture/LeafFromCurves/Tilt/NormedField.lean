import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.Tilt.FractionField

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 Ideal Filter Topology

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [hK : Fact (‖(p : K)‖ = (p : ℝ)⁻¹)]

instance instNormedFieldTiltFractionField : NormedField (tiltFractionField₂ p K) := (tiltAbsoluteValue₂ p K).toNormedField

variable {p K}

theorem tiltFractionField_norm_def (x : tiltFractionField₂ p K) : ‖x‖ = ‖tiltSharp p K x‖ := rfl

theorem norm_preTiltInclusion (a : unitBallPreTilt p K) : ‖preTiltInclusion p K a‖ = ‖untiltToField p K a‖ := by
  rw [tiltFractionField_norm_def, tiltSharp_preTiltInclusion]

variable (p K)

instance instIsUltrametricDistTiltFractionField : IsUltrametricDist (tiltFractionField₂ p K) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (fun x y => sh_add_le x y)

variable [IsAlgClosed K]

theorem exists_compatible_prime_roots (y : K) : ∃ r : ℕ → K, r 0 = y ∧ ∀ n, r (n + 1) ^ p = r n := by
  let t : ℕ → K := fun n => Nat.rec (motive := fun _ => K) y
    (fun _ w => Classical.choose (IsAlgClosed.exists_pow_nat_eq w hp.out.pos)) n
  exact ⟨t, rfl, fun n => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (t n) hp.out.pos)⟩

variable {p K}

theorem exists_untiltToField_eq_of_norm_le_one (y : K) (hy : ‖y‖ ≤ 1) : ∃ a : unitBallPreTilt p K, untiltToField p K a = y := by
  obtain ⟨r, hr0, hr⟩ := exists_compatible_prime_roots p K y
  have h0 : ‖r 0‖ ≤ 1 := hr0 ▸ hy
  refine ⟨af1_flat r h0 hr, ?_⟩
  rw [untiltToField_apply, af1_flat_untilt]
  exact hr0

variable (p K)

theorem tiltFractionField_exists_norm_ne_one : ∃ x : tiltFractionField₂ p K, x ≠ 0 ∧ ‖x‖ ≠ 1 := by
  obtain ⟨a, ha⟩ := exists_untiltToField_eq_of_norm_le_one (p := p) (p : K) (norm_prime_lt_one_untilt p K).le
  refine ⟨preTiltInclusion p K a, fun h => ?_, ?_⟩
  · have := congrArg norm h
    rw [norm_preTiltInclusion, ha, norm_zero] at this
    exact (norm_prime_pos_untilt p K).ne' this
  · rw [norm_preTiltInclusion, ha]; exact (norm_prime_lt_one_untilt p K).ne

instance tiltNontriviallyNormedField : NontriviallyNormedField (tiltFractionField₂ p K) :=
  NontriviallyNormedField.ofNormNeOne (tiltFractionField_exists_norm_ne_one p K)

instance instCharPTiltFractionField : CharP (tiltFractionField₂ p K) p :=
  charP_of_injective_algebraMap (IsFractionRing.injective (unitBallPreTilt p K) (tiltFractionField₂ p K)) p

instance instPerfectRingTiltFractionField : PerfectRing (tiltFractionField₂ p K) p := by
  have : ExpChar (tiltFractionField₂ p K) p := ExpChar.prime hp.out
  refine PerfectRing.ofSurjective _ p (fun x => ?_)
  obtain ⟨a, s, hs, rfl⟩ := exists_eq_preTiltInclusion_div x
  obtain ⟨a', rfl⟩ := (frobeniusEquiv (unitBallPreTilt p K) p).surjective a
  obtain ⟨s', rfl⟩ := (frobeniusEquiv (unitBallPreTilt p K) p).surjective s
  refine ⟨preTiltInclusion p K a' / preTiltInclusion p K s', ?_⟩
  simp only [frobenius_def, frobeniusEquiv_apply, div_pow, map_pow]

theorem exists_norm_prime_pow_pow_lt (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, ‖(p : K)‖ ^ (p ^ n) < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_prime_lt_one_untilt p K)
  refine ⟨n, lt_of_le_of_lt ?_ hn⟩
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_prime_lt_one_untilt p K).le (Nat.lt_pow_self hp.out.one_lt).le

variable {p K}

theorem exists_limit_tiltIntegers_of_cauchy₂ (w : ℕ → unitBallPreTilt p K) (hw : ∀ n : ℕ, ∃ M, ∀ m ≥ M, ∀ k ≥ M,
    ‖untiltToField p K (w m - w k)‖ ≤ ‖(p : K)‖ ^ (p ^ n)) :
    ∃ L : unitBallPreTilt p K, ∀ n, ∃ M, ∀ m ≥ M, ‖untiltToField p K (w m - L)‖ ≤ ‖(p : K)‖ ^ (p ^ n) := by
  choose M hM using hw
  let M' : ℕ → ℕ := fun n => (Finset.range (n + 1)).sup M
  have hM' : ∀ n i, i ≤ n → M i ≤ M' n := fun n i hi =>
    Finset.le_sup (f := M) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hc : ∀ n m k, M n ≤ m → M n ≤ k → PreTilt.coeff n (w m) = PreTilt.coeff n (w k) := by
    intro n m k hm hk
    rw [← sub_eq_zero, ← map_sub, preTilt_coeff_eq_zero_iff_norm_untilt_le]
    exact hM n m hm k hk
  let L : unitBallPreTilt p K := (⟨fun n => PreTilt.coeff n (w (M' n)), fun n => by
      show PreTilt.coeff (n + 1) (w (M' (n + 1))) ^ p = PreTilt.coeff n (w (M' n))
      rw [PreTilt.coeff_pow_p]
      exact hc n _ _ (hM' (n + 1) n (Nat.le_succ n)) (hM' n n le_rfl)⟩ :
    Perfection (ModP (ultrametricClosedUnitBallSubring K) p) p)
  refine ⟨L, fun n => ⟨M n, fun m hm => ?_⟩⟩
  rw [← preTilt_coeff_eq_zero_iff_norm_untilt_le, map_sub, sub_eq_zero]
  exact hc n m (M' n) hm (hM' n n le_rfl)

variable (p K)

instance instCompleteSpaceTiltFractionField : CompleteSpace (tiltFractionField₂ p K) := by
  refine Metric.complete_of_cauchySeq_tendsto (fun u hu => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hu 1 one_pos
  have hb : ∀ m, ∃ a, u (m + N) - u N = preTiltInclusion p K a := fun m => exists_preTiltInclusion_of_norm_tiltSharp_le_one (by
    rw [← tiltFractionField_norm_def, ← dist_eq_norm]; exact (hN (m + N) (Nat.le_add_left N m)).le)
  choose w hw using hb
  have hcau : ∀ n : ℕ, ∃ M, ∀ m ≥ M, ∀ k ≥ M,
      ‖untiltToField p K (w m - w k)‖ ≤ ‖(p : K)‖ ^ (p ^ n) := by
    intro n
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu _ (pow_pos (norm_prime_pos_untilt p K) (p ^ n))
    refine ⟨M, fun m hm k hk => ?_⟩
    have : preTiltInclusion p K (w m - w k) = u (m + N) - u (k + N) := by
      rw [map_sub, ← hw, ← hw]; ring
    rw [← norm_preTiltInclusion, this, ← dist_eq_norm]
    exact (hM _ (by omega) _ (by omega)).le
  obtain ⟨L, hL⟩ := exists_limit_tiltIntegers_of_cauchy₂ w hcau
  refine ⟨u N + preTiltInclusion p K L, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat N, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_norm_prime_pow_pow_lt p K ε hε
  obtain ⟨M, hM⟩ := hL n
  refine ⟨M, fun m hm => ?_⟩
  have : u (m + N) - (u N + preTiltInclusion p K L) = preTiltInclusion p K (w m - L) := by
    rw [map_sub, ← hw]; ring
  rw [dist_eq_norm, this, norm_preTiltInclusion]
  exact lt_of_le_of_lt (hM m hm) hn

end

end AbsoluteGrothendieck.TiltCurvesLeaf
