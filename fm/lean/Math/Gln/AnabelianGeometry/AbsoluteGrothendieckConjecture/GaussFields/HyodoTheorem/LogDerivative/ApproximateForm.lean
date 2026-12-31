import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.AlgebraicCaseMain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.RootSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.FromApproximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ValueGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.DerivationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.AlgebraicDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.PrincipalUnits

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type u} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem gaussField_derivation_one {S : gaussFieldSetting p CC} {D : Fin S.g → CC → CC} (hD : isLogDerivations S D)
    (i : Fin S.g) : D i 1 = 0 := by
  have h := (hD i).2.2.1 1 S.FF.one_mem 1 S.FF.one_mem
  rw [mul_one, one_mul] at h
  linear_combination -h

theorem kummerLogDerivApproxAt_of_dense_of_normBound [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (h1 : kummerLogDerivAlgebraicUnitAt S) (h2 : valueGroupEqConstantsAt S) (h3 : algebraicElementsDenseAt S)
    (h4 : kummerMapNearOneVanishesAt S) (h4b : logDerivationNormBoundAt S) : kummerLogDerivApproxAt S := by
  intro ε r κ D f rf κf hK hD hf hf0 hrf hκf k
  have hε := hK.1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨l, hlC, hfl⟩ := h2 f hf hf0
  have hl0 : l ≠ 0 := by
    intro h; rw [h, norm_zero, norm_eq_zero] at hfl; exact hf0 hfl
  have hlF : l ∈ S.FF := constants_mem_FF S l hlC
  have hf1F : f / l ∈ S.FF := div_mem hf hlF
  have hf1n : ‖f / l‖ = 1 := by rw [norm_div, hfl, div_self (norm_ne_zero_iff.2 hl0)]
  set A : ℝ := ‖S.de‖⁻¹ ^ 3 with hA
  have hA0 : 0 ≤ A := by positivity
  set e : ℝ := min ((p : ℝ) ^ (-(2 * k : ℝ)) / 2) ((p : ℝ) ^ (-(k : ℝ)) / (A + 1)) with he
  have hq2 : 0 < (p : ℝ) ^ (-(2 * k : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have he0 : 0 < e := lt_min (by linarith) (div_pos (prime_rpow_neg_pos (p := p) k) (by linarith))
  have hq21 : (p : ℝ) ^ (-(2 * k : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have he1 : e < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨f0, hf0F, hyp399, hf0e⟩ := h3 (f / l) hf1F e he0
  have hf0n : ‖f0‖ = 1 := by
    have hlt : ‖f0 - f / l‖ < ‖f / l‖ := by rw [norm_sub_rev, hf1n]; linarith
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
    rw [add_sub_cancel, hf1n] at this
    rw [this]
    rw [hf1n] at hlt
    exact max_eq_left hlt.le
  have hf00 : f0 ≠ 0 := by intro h; rw [h, norm_zero] at hf0n; exact zero_ne_one hf0n
  set w : CC := f / l / f0 - 1 with hw
  have hwF : w ∈ S.FF := sub_mem (div_mem hf1F hf0F) S.FF.one_mem
  have hwn : ‖w‖ = ‖f / l - f0‖ := by
    have : w = (f / l - f0) / f0 := by rw [hw]; field_simp
    rw [this, norm_div, hf0n, div_one]
  have hw2k : ‖w‖ < (p : ℝ) ^ (-(2 * k : ℝ)) := by
    rw [hwn]; have := min_le_left ((p : ℝ) ^ (-(2 * k : ℝ)) / 2) ((p : ℝ) ^ (-(k : ℝ)) / (A + 1))
    linarith
  have hwk : A * ‖w‖ ≤ (p : ℝ) ^ (-(k : ℝ)) := by
    have h1' : ‖w‖ ≤ (p : ℝ) ^ (-(k : ℝ)) / (A + 1) := by
      rw [hwn]; exact hf0e.trans (min_le_right _ _)
    have hk0 := prime_rpow_neg_pos (p := p) k
    calc A * ‖w‖ ≤ A * ((p : ℝ) ^ (-(k : ℝ)) / (A + 1)) := mul_le_mul_of_nonneg_left h1' hA0
      _ ≤ (p : ℝ) ^ (-(k : ℝ)) := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hw1 : ‖w‖ < 1 := lt_of_lt_of_le hw2k hq21
  have h1wn : ‖1 + w‖ = 1 := by
    have hlt : ‖w‖ < ‖(1 : CC)‖ := by rw [norm_one]; exact hw1
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
    rw [norm_one, max_eq_left hw1.le] at this
    exact this
  have h1w0 : (1 : CC) + w ≠ 0 := by
    intro h; rw [h, norm_zero] at h1wn; exact zero_ne_one h1wn
  have h1wF : (1 : CC) + w ∈ S.FF := add_mem S.FF.one_mem hwF
  have hfeq : f = l * f0 * (1 + w) := by
    rw [hw, add_sub_cancel]
    field_simp
  obtain ⟨rl, hrl, hrlC⟩ := exists_isCompatiblePowRoots_mem_constants S l hlC
  have hκl := isKummerMap_zero_of_mem_constants S ε rl hrlC
  obtain ⟨rf0, hrf0⟩ := exists_isCompatiblePowRoots (p := p) f0
  obtain ⟨κf0, hκf0⟩ := exists_isKummerMap_of_isCompatiblePowRoots S hε hf0F hf00 hrf0
  have hrh : isCompatiblePowRoots p (1 + w) (fun n => rf n / (rl n * rf0 n)) := by
    have hlf : isCompatiblePowRoots p (l * f0) (fun n => rl n * rf0 n) :=
      ⟨by simp [hrl.1, hrf0.1], fun n => by simp only [mul_pow, hrl.2 n, hrf0.2 n]⟩
    have := isCompatiblePowRoots_div hrf hlf
    rwa [show f / (l * f0) = 1 + w by rw [hfeq]; field_simp] at this
  obtain ⟨κh, hκh⟩ := exists_isKummerMap_of_isCompatiblePowRoots S hε h1wF h1w0 hrh
  have hprod := isKummerMap_mul hε (isKummerMap_mul hε hκl hκf0) hκh
  have heq : (fun n => rl n * rf0 n * (rf n / (rl n * rf0 n))) = rf := by
    funext n
    have a1 := isCompatiblePowRoots_ne_zero hrl hl0 n
    have a2 := isCompatiblePowRoots_ne_zero hrf0 hf00 n
    field_simp
  rw [heq] at hprod
  have hκeq := isKummerMap_unique hε (isCompatiblePowRoots_ne_zero hrf hf0) hκf hprod
  obtain ⟨u, hu⟩ := h1 ε r κ D f0 rf0 κf0 hK hD hf0F hyp399 hf0n hrf0 hκf0
  refine ⟨u, fun σ => ?_⟩
  have hDf : ∀ i, D i f / f = D i f0 / f0 + D i w / (1 + w) := by
    intro i
    have hf' : f0 * (1 + w) ∈ S.FF := mul_mem hf0F h1wF
    have e1 : D i f = l * (f0 * D i w + (1 + w) * D i f0) := by
      rw [hfeq, mul_assoc, (hD i).2.2.1 _ hlF _ hf', (hD i).2.2.2.1 _ hlC,
        (hD i).2.2.1 _ hf0F _ h1wF, (hD i).2.1 _ S.FF.one_mem _ hwF, gaussField_derivation_one hD i]
      ring
    rw [e1, hfeq]
    field_simp
    ring
  rw [congrFun hκeq σ]
  simp only [map_add, map_zero, zero_add, hDf, add_mul, Finset.sum_add_distrib]
  have e2 : S.zp (κf0 σ) + S.zp (κh σ) -
      (∑ i, D i f0 / f0 * S.zp (κ i σ) + ∑ i, D i w / (1 + w) * S.zp (κ i σ)) - (σ.1 u - u) =
      (S.zp (κf0 σ) - ∑ i, D i f0 / f0 * S.zp (κ i σ) - (σ.1 u - u)) +
      (S.zp (κh σ) - ∑ i, D i w / (1 + w) * S.zp (κ i σ)) := by ring
  rw [e2, hu σ, sub_self, zero_add]
  have e0 := prime_rpow_neg_nonneg (p := p) k
  apply norm_sub_le_of_le_of_le_ultrametric
  · have h := norm_zp_sub_toZModPow_val_le S k (κh σ)
    rwa [h4 ε k w _ κh hε hwF hw2k hrh hκh σ, ZMod.val_zero, Nat.cast_zero, sub_zero] at h
  · apply norm_sum_le_of_forall_le_ultrametric₂ _ _ e0
    intro i _
    apply norm_mul_le_of_le_of_le_one₂ _ (gaussFieldSetting_norm_zp_le_one S _) e0
    rw [norm_div, h1wn, div_one]
    exact (h4b D hD w hwF i).trans hwk

theorem kummerLogDerivApprox_of_pkg (hpkg : ainfModXiSqDataExists.{u}) : kummerLogDerivApprox.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact kummerLogDerivApproxAt_of_dense_of_normBound S (kummerLogDerivAlgebraicUnitAt_of_hasAinfModXiSqData S fun ε hε => hpkg p CC S ε hε)
    (valueGroupEqConstantsAt_holds S) (algebraicElementsDense_holds S) (kummerMapNearOneVanishes_holds S)
    (logDerivationNormBoundAt_holds S)

theorem kummerLogDerivOfAxLemma_of_pkg (hpkg : ainfModXiSqDataExists.{u}) : kummerLogDerivOfAxLemma.{u} := by
  intro p _ CC _ _ _ _ _ S hAx
  exact kummerLogDerivCoboundary_of_approx S hAx (kummerLogDerivApprox_of_pkg hpkg p CC S)

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
