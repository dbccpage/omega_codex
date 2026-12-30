import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Decomposition.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.GroupRing

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters Finset Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem torsionCharacterNearOne_thm (S : W4Base p Cp G) : TorsionCharacterNearOne S := by
  intro hW
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  have hp1 := one_lt_prime_cast_real₅ (p := p)
  have hq0 := inv_prime_cast_real_pos (p := p)
  have hq1 := inv_prime_cast_real_lt_one (p := p)
  have hr0 := invPrimeCubeRadius_pos (p := p)
  have hpC := S.norm_p
  obtain ⟨n0, hn0⟩ := hW.T_sub
  obtain ⟨N1, N2, hN1, hN2, hNid⟩ := exists_hodgeTate_matrix_dual S
  set Kψ : ℝ := ∑ i, (∑ j, ‖N1 i j‖ + ∑ l, ‖N2 i l‖) + 1 with hKψ
  have hK0 : 0 < Kψ := by
    have : 0 ≤ ∑ i, (∑ j, ‖N1 i j‖ + ∑ l, ‖N2 i l‖) :=
      Finset.sum_nonneg fun i _ => add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    linarith
  have hN1le : ∀ j, ∑ i, ‖N1 i j‖ ≤ Kψ := by
    intro j
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hN2le : ∀ l, ∑ i, ‖N2 i l‖ ≤ Kψ := by
    intro l
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
    exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  have hR0 : ∀ j, 0 < ‖S.vr‖ * ‖S.ta j‖ := fun j =>
    mul_pos (norm_pos_iff.2 S.baseElementNeZero) (norm_pos_iff.2 (base_ta_ne_zero S j))
  have hR1 : ∀ l, 0 < ‖S.vr' l‖ := fun l => norm_pos_iff.2 (S.vr'_ne l)
  have ht : Tendsto (fun c : ℕ => Kψ * ((p : ℝ)⁻¹ ^ c * invPrimeCubeRadius p)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (invPrimeCubeRadius p)).const_mul Kψ
    rwa [zero_mul, mul_zero] at this
  have hev : ∀ᶠ c in atTop, n0 ≤ c ∧
      (∀ j, Kψ * ((p : ℝ)⁻¹ ^ c * invPrimeCubeRadius p) ≤ ‖S.vr‖ * ‖S.ta j‖) ∧
      (∀ l, Kψ * ((p : ℝ)⁻¹ ^ c * invPrimeCubeRadius p) ≤ ‖S.vr' l‖) := by
    refine (eventually_ge_atTop n0).and (Filter.Eventually.and ?_ ?_)
    · exact Filter.eventually_all.2 fun j => (ht.eventually (gt_mem_nhds (hR0 j))).mono
        fun _ h => h.le
    · exact Filter.eventually_all.2 fun l => (ht.eventually (gt_mem_nhds (hR1 l))).mono
        fun _ h => h.le
  obtain ⟨c, hc0, hcj, hcl⟩ := hev.exists
  refine ⟨c + 2, ?_⟩
  intro C1 hC1 hCC1 _hC1F n hn _hTn y hyC hy
  set K := n - c with hKd
  have hKk : n - (c + 2) + 2 = K := by omega
  have hw : ∀ i, ‖y i ^ (p ^ K) - 1‖ ≤ invPrimeCubeRadius p := by
    intro i
    have := pow_pk2 hpC (n - (c + 2)) (hy i)
    rwa [hKk] at this
  have hyne : ∀ i, y i ≠ 0 := by
    intro i h0
    have h1 := hy i
    rw [h0, zero_sub, norm_neg, norm_one] at h1
    have : (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ (n - (c + 2))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (div_neg_of_neg_of_pos (by norm_num)
        (pow_pos hp0 _))
    linarith
  choose L hLC hLn hLe using fun i =>
    exp_surj hpC C1 hC1 (pow_mem (hyC i) (p ^ K)) (hw i)
  have hLr : ∀ i, ‖L i‖ ≤ invPrimeCubeRadius p := fun i => (hLn i).trans (hw i)
  set μ : Fin S.h → Cp := fun i => (p : Cp) ^ c * L i with hμ
  have hμn : ∀ i, ‖μ i‖ ≤ (p : ℝ)⁻¹ ^ c * invPrimeCubeRadius p := by
    intro i
    rw [hμ]
    dsimp only
    rw [norm_mul, norm_pow, hpC]
    exact mul_le_mul_of_nonneg_left (hLr i) (pow_nonneg hq0.le _)
  have hμC : ∀ i, μ i ∈ C1 := fun i =>
    mul_mem (pow_mem (natCast_mem C1 p) c) (hLC i)
  set B := (p : ℝ)⁻¹ ^ c * invPrimeCubeRadius p with hB
  have hB0 : 0 ≤ B := mul_nonneg (pow_nonneg hq0.le _) hr0.le
  refine ⟨fun j => ∑ i, μ i * N1 i j, fun l => ∑ i, μ i * N2 i l, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j => sum_mem fun i _ => mul_mem (hμC i) (hCC1 (hN1 i j))
  · exact fun l => sum_mem fun i _ => mul_mem (hμC i) (hCC1 (hN2 i l))
  · intro j
    refine le_trans ?_ (hcj j)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖μ i * N1 i j‖ ≤ ∑ i, B * ‖N1 i j‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hμn i) (norm_nonneg _)
      _ = B * ∑ i, ‖N1 i j‖ := by rw [Finset.mul_sum]
      _ ≤ B * Kψ := mul_le_mul_of_nonneg_left (hN1le j) hB0
      _ = Kψ * B := mul_comm _ _
  · intro l
    refine le_trans ?_ (hcl l)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖μ i * N2 i l‖ ≤ ∑ i, B * ‖N2 i l‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hμn i) (norm_nonneg _)
      _ = B * ∑ i, ‖N2 i l‖ := by rw [Finset.mul_sum]
      _ ≤ B * Kψ := mul_le_mul_of_nonneg_left (hN2le l) hB0
      _ = Kψ * B := mul_comm _ _
  refine ⟨fun a => ∏ i, padicPowerFun S.ι (y i) (L i) K ((p : ℚ_[p]) ^ n * a i), ?_, ?_, ?_⟩
  · intro a ha b hb
    dsimp only
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.add_apply, mul_add]
    exact padicPowerFun_mul hpC S.ι S.ι_cont (hyne i) (hLr i) (hLe i)
      (ball_of_lat S ha i) (ball_of_lat S hb i)
  · intro t htT
    dsimp only
    have htl : t ∈ S.lat n0 := hn0 htT
    have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hpK : (p : ℚ_[p]) ^ K ≠ 0 := pow_ne_zero _ hpq
    have hnK : (p : ℚ_[p]) ^ n = (p : ℚ_[p]) ^ K * (p : ℚ_[p]) ^ c := by
      rw [← pow_add]; congr 1; omega
    have hball : ∀ i, ‖(p : ℚ_[p]) ^ c * t i‖ ≤ 1 := by
      intro i
      have hlat : t ∈ S.lat c := by
        intro i'
        exact (norm_le_pow_of_mem_lat S htl i').trans (pow_le_pow_right₀ hp1.le hc0)
      exact ball_of_lat S hlat i
    have hsmall : ∀ i, ‖(p : ℚ_[p]) ^ n * t i‖ ≤ (p : ℝ) ^ (-(K : ℤ)) := by
      intro i
      have h1 := hball i
      rw [hnK, mul_assoc, norm_mul, Padic.norm_p_pow]
      exact mul_le_of_le_one_right (zpow_pos hp0 _).le h1
    have hY : ∀ i, padicPowerFun S.ι (y i) (L i) K ((p : ℚ_[p]) ^ n * t i) =
        normedFieldExpSeries (unitBallEmbeddingExtend S.ι ((p : ℚ_[p]) ^ c * t i) * L i) := by
      intro i
      rw [padicPowerFun_small hpC S.ι S.ι_cont (hyne i) (hLr i) (hLe i) (hsmall i), hnK, mul_assoc,
        mul_div_cancel_left₀ _ hpK]
    simp_rw [hY]
    rw [← normedFieldExpSeries_sum₂ hpC Finset.univ _ fun i _ =>
      unitBallEmbeddingExtend_mul_le S.ι S.ι_cont _ (hLr i)]
    congr 1
    symm
    have hpc : (p : Cp) ^ c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
    have hcj' : ∀ j, (p : Cp) ^ c * S.c j t =
        ∑ i, unitBallEmbeddingExtend S.ι ((p : ℚ_[p]) ^ c * t i) * S.c j (Pi.single i 1) := fun j =>
      lin_scale S.ι S.ι_cont (S.c j) (S.c_cont j) t c hball
    have hul' : ∀ l, (p : Cp) ^ c * S.up l t =
        ∑ i, unitBallEmbeddingExtend S.ι ((p : ℚ_[p]) ^ c * t i) * S.up l (Pi.single i 1) := fun l =>
      lin_scale S.ι S.ι_cont (S.up l) (S.up_cont l) t c hball
    refine mul_left_cancel₀ hpc ?_
    unfold lieCoordPairing
    conv_lhs => rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [← mul_assoc, hcj', hul', Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin S.e)),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd := pairing_dual_combination_eq S N1 N2 hNid μ i
    set A := unitBallEmbeddingExtend S.ι ((p : ℚ_[p]) ^ c * t i)
    calc ∑ j, A * S.c j (Pi.single i 1) * (∑ i', μ i' * N1 i' j) +
          ∑ l, A * S.up l (Pi.single i 1) * (∑ i', μ i' * N2 i' l)
        = A * (∑ j, S.c j (Pi.single i 1) * (∑ i', μ i' * N1 i' j) +
          ∑ l, S.up l (Pi.single i 1) * (∑ i', μ i' * N2 i' l)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
      _ = (p : Cp) ^ c * (A * L i) := by rw [hd, hμ]; ring
  · intro m
    dsimp only
    refine Finset.prod_congr rfl fun i _ => ?_
    have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have e : (p : ℚ_[p]) ^ n * scaledLatticeVector S n m i = (m i : ℚ_[p]) := by
      unfold scaledLatticeVector
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hpq, add_neg_cancel, zpow_zero, one_mul]
    rw [e]
    exact padicPowerFun_int hpC S.ι S.ι_cont (hyne i) (hLr i) (hLe i) (m i)

theorem nsmul_lat (S : W4Base p Cp G) {n k : ℕ} (hk : k ≤ n) {b : padicRationalSpace p S.h}
    (hb : b ∈ S.lat n) : (p ^ k : ℕ) • b ∈ S.lat (n - k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  intro i
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p]
  calc ((p : ℝ)⁻¹) ^ k * ‖b i‖ ≤ ((p : ℝ)⁻¹) ^ k * (p : ℝ) ^ (k + j) :=
        mul_le_mul_of_nonneg_left (hb i) (by positivity)
    _ = (p : ℝ) ^ j := by
        rw [pow_add, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hp0.ne'), one_mul]

theorem nsmul_vec (S : W4Base p Cp G) {n k : ℕ} (hk : k ≤ n) (m : Fin S.h → ℤ) :
    (p ^ k : ℕ) • scaledLatticeVector S n m = scaledLatticeVector S (n - k) m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  funext i
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Pi.smul_apply, nsmul_eq_mul, scaledLatticeVector, Nat.cast_pow]
  rw [← mul_assoc]
  congr 1
  rw [← zpow_natCast, ← zpow_add₀ hp0]
  congr 1
  push_cast
  ring

theorem lieCoordPairing_nsmul (S : W4Base p Cp G) (m : ℕ) (t : padicRationalSpace p S.h)
    (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp) :
    lieCoordPairing S (m • t) δ δ' = lieCoordPairing S t (fun j => (m : Cp) * δ j) (fun l => (m : Cp) * δ' l) := by
  unfold lieCoordPairing
  simp only [map_nsmul]
  simp only [nsmul_eq_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun l _ => by ring

theorem torsionCharacterNearOneRadius_thm (S : W4Base p Cp G) : TorsionCharacterNearOneRadius S := by
  intro hW ρ hρ
  obtain ⟨m0, hm0⟩ := torsionCharacterNearOne_thm S hW
  obtain ⟨n0, hn0⟩ := hW.T_sub
  have hpC := S.norm_p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set B : ℝ := ∑ j, ‖S.vr‖ * ‖S.ta j‖ + ∑ l, ‖S.vr' l‖ with hB
  have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun j _ => by positivity)
    (Finset.sum_nonneg fun l _ => norm_nonneg _)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hρ (by linarith : (0 : ℝ) < B + 1))
    (inv_lt_one_of_one_lt₀ hp1)
  have hkB : ((p : ℝ)⁻¹) ^ k * B ≤ ρ := by
    have h1 : ((p : ℝ)⁻¹) ^ k * (B + 1) < ρ := by
      rwa [lt_div_iff₀ (by linarith)] at hk
    nlinarith [pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ p)) k]
  refine ⟨m0 + n0 + k, ?_⟩
  intro C1 hC1 hCC1 hC1F n hn hTn y hyC hy
  have hkn : k ≤ n := by omega
  have hm0n : m0 ≤ n - k := by omega
  have hTn' : S.T ⊆ (S.lat (n - k) : Set (padicRationalSpace p S.h)) :=
    hn0.trans fun t ht => S.lat_mono (by omega) ht
  have hy' : ∀ i, ‖y i - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ (n - k - m0)) := fun i =>
    (hy i).trans (prime_rpow_neg_div_pow_mono (by omega))
  obtain ⟨δ0, δ0', hδC, hδ'C, hδr, hδ'r, Y0, hY0m, hY0T, hY0v⟩ :=
    hm0 C1 hC1 hCC1 hC1F (n - k) hm0n hTn' y hyC hy'
  have hpkC : ((p ^ k : ℕ) : Cp) ∈ C1 := natCast_mem C1 _
  have hnorm : ‖((p ^ k : ℕ) : Cp)‖ = ((p : ℝ)⁻¹) ^ k := by
    rw [Nat.cast_pow, norm_pow, hpC]
  refine ⟨fun j => ((p ^ k : ℕ) : Cp) * δ0 j, fun l => ((p ^ k : ℕ) : Cp) * δ0' l,
    fun j => C1.mul_mem hpkC (hδC j), fun l => C1.mul_mem hpkC (hδ'C l), fun j => ?_, fun l => ?_,
    fun b => Y0 ((p ^ k : ℕ) • b), ?_, ?_, ?_⟩
  · rw [norm_mul, hnorm]
    refine (mul_le_mul_of_nonneg_left (hδr j) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hkB)
    exact (Finset.single_le_sum (f := fun j => ‖S.vr‖ * ‖S.ta j‖)
      (fun j _ => by positivity) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => norm_nonneg _))
  · rw [norm_mul, hnorm]
    refine (mul_le_mul_of_nonneg_left (hδ'r l) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hkB)
    exact (Finset.single_le_sum (f := fun l => ‖S.vr' l‖)
      (fun l _ => norm_nonneg _) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => by positivity))
  · intro a ha b hb
    simp only [smul_add]
    exact hY0m _ (nsmul_lat S hkn ha) _ (nsmul_lat S hkn hb)
  · intro t ht
    have hmt : (p ^ k : ℕ) • t ∈ S.T :=
      (mem_smallExponents_iff S).2 (AddSubgroup.nsmul_mem _ ((mem_smallExponents_iff S).1 ht) _)
    simp only
    rw [hY0T _ hmt, lieCoordPairing_nsmul]
  · intro mm
    simp only
    rw [nsmul_vec S hkn, hY0v]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A
