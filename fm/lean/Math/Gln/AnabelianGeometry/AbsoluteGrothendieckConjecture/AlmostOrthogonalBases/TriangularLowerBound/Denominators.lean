import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TriangularLowerBound.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerSpectralNormMultiplicative

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G}

theorem weighted_downward_induction_bound (hN : W4Norm S) {n k : ℕ} (K c M s : ℝ) (hc : 0 < c) (hM : 0 ≤ M) (hs : 0 ≤ s)
    (nb : Fin k → ℝ) (hnb : ∀ j, 0 ≤ nb j) (g Dp : Fin k → S.Ainf) (ee : Fin k → Fin k → S.Ainf)
    (hg : ∀ j, g j ∈ S.A n ⊤) (hDp : ∀ j, Dp j ∈ S.A n ⊤) (hee : ∀ j i, ee j i ∈ S.A n ⊤)
    (hh : ∀ i, S.snorm (Dp i + ∑ j ∈ univ.filter (fun j => i < j), g j * ee j i) * nb i ≤
      K * (s * M))
    (heeb : ∀ j i, i < j → S.snorm (ee j i) * nb i ≤ K * (s * nb j))
    (hD : ∀ i, c * s * S.snorm (g i) ≤ S.snorm (Dp i)) :
    ∀ i : Fin k, s * (S.snorm (g i) * nb i) ≤ (max K 0 / c + 1) ^ (k - i.val) * (s * M) := by
  set Kp := max K 0 with hKp
  set a := Kp / c + 1 with ha
  set M' := s * M with hM'
  have hM0 : 0 ≤ M' := mul_nonneg hs hM
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have ha1 : 1 ≤ a := by
    have : 0 ≤ Kp / c := div_nonneg hKp0 hc.le
    linarith
  have hca : Kp ≤ c * a := by
    rw [ha, mul_add, mul_div_cancel₀ _ hc.ne', mul_one]; linarith
  have key : ∀ m, ∀ i : Fin k, k - i.val = m → s * (S.snorm (g i) * nb i) ≤ a ^ m * M' := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      by_cases hb0 : nb i ≤ 0
      · have h1 : s * (S.snorm (g i) * nb i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hs
            (mul_nonpos_of_nonneg_of_nonpos (snorm_nonneg S _) hb0)
        exact h1.trans (mul_nonneg (pow_nonneg (by linarith) _) hM0)
      have hbpos : 0 < nb i := not_le.1 hb0
      have hm1 : 1 ≤ m := by have := i.isLt; omega
      set B := Kp * (a ^ (m - 1) * M') with hB
      have hB0 : 0 ≤ B := mul_nonneg hKp0 (mul_nonneg (pow_nonneg (by linarith) _) hM0)
      have hterm : ∀ j ∈ univ.filter (fun j => i < j),
          S.snorm (g j * ee j i) ≤ B / nb i := by
        intro j hj
        have hij : i < j := (Finset.mem_filter.1 hj).2
        have hjm : k - j.val < m := by
          have := j.isLt; have : i.val < j.val := hij; omega
        have hIH := ih _ hjm j rfl
        have hpow : a ^ (k - j.val) ≤ a ^ (m - 1) := pow_le_pow_right₀ ha1 (by omega)
        have hgj : s * (S.snorm (g j) * nb j) ≤ a ^ (m - 1) * M' :=
          hIH.trans (mul_le_mul_of_nonneg_right hpow hM0)
        rw [le_div_iff₀ hbpos]
        have hmul := snorm_mul_le S (A_le_R0 S n (hg j)) (A_le_R0 S n (hee j i))
        have hcj : S.snorm (ee j i) * nb i ≤ Kp * (s * nb j) :=
          (heeb j i hij).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg hs (hnb j)))
        calc S.snorm (g j * ee j i) * nb i ≤ S.snorm (g j) * S.snorm (ee j i) * nb i :=
              mul_le_mul_of_nonneg_right hmul hbpos.le
          _ = S.snorm (g j) * (S.snorm (ee j i) * nb i) := by ring
          _ ≤ S.snorm (g j) * (Kp * (s * nb j)) :=
              mul_le_mul_of_nonneg_left hcj (snorm_nonneg S _)
          _ = Kp * (s * (S.snorm (g j) * nb j)) := by ring
          _ ≤ Kp * (a ^ (m - 1) * M') := mul_le_mul_of_nonneg_left hgj hKp0
      set T := ∑ j ∈ univ.filter (fun j => i < j), g j * ee j i with hT
      have hTmem : T ∈ S.A n ⊤ := sum_mem fun j _ => mul_mem (hg j) (hee j i)
      have hTle : S.snorm T ≤ B / nb i :=
        AbsoluteGrothendieck.MultivariableSenOperator.Leaf.multiplicativeFormalGroup_lemma7 (S := S) hN _ _
          (fun j _ => mul_mem (hg j) (hee j i)) (div_nonneg hB0 hbpos.le) hterm
      have hTb : S.snorm T * nb i ≤ B := by
        have := mul_le_mul_of_nonneg_right hTle hbpos.le
        rwa [div_mul_cancel₀ _ hbpos.ne'] at this
      have hDg : Dp i = (Dp i + T) - T := by rw [add_sub_cancel_right]
      have hmax : S.snorm (Dp i) ≤ max (S.snorm (Dp i + T)) (S.snorm T) := by
        rw [hDg]
        rw [add_sub_cancel_right]
        have h := AbsoluteGrothendieck.SenModuleBundle.Bd.snorm_sub S (add_mem (hDp i) hTmem) hTmem
        rwa [add_sub_cancel_right] at h
      have hpow1 : 1 ≤ a ^ (m - 1) := one_le_pow₀ ha1
      have hKM : K * M' ≤ B := by
        calc K * M' ≤ Kp * M' := mul_le_mul_of_nonneg_right (le_max_left _ _) hM0
          _ = Kp * (1 * M') := by ring
          _ ≤ B := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow1 hM0) hKp0
      have hcg : c * (s * (S.snorm (g i) * nb i)) ≤ B := by
        calc c * (s * (S.snorm (g i) * nb i)) = (c * s * S.snorm (g i)) * nb i := by ring
          _ ≤ S.snorm (Dp i) * nb i := mul_le_mul_of_nonneg_right (hD i) hbpos.le
          _ ≤ max (S.snorm (Dp i + T)) (S.snorm T) * nb i :=
              mul_le_mul_of_nonneg_right hmax hbpos.le
          _ = max (S.snorm (Dp i + T) * nb i) (S.snorm T * nb i) :=
              max_mul_of_nonneg _ _ hbpos.le
          _ ≤ B := max_le ((hh i).trans hKM) hTb
      have hBle : B ≤ c * (a ^ m * M') := by
        have hm' : a ^ m = a * a ^ (m - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hm', hB]
        have hx : 0 ≤ a ^ (m - 1) * M' := mul_nonneg (pow_nonneg (by linarith) _) hM0
        calc Kp * (a ^ (m - 1) * M') ≤ (c * a) * (a ^ (m - 1) * M') :=
              mul_le_mul_of_nonneg_right hca hx
          _ = c * (a * a ^ (m - 1) * M') := by ring
      exact le_of_mul_le_mul_left (hcg.trans hBle) hc
  exact fun i => key _ i rfl

def triangularCoeffDenom (dA : S.Ainf →+ S.Ainf) (e : S.Ainf) {k : ℕ} (g d : Fin k → S.Ainf)
    (cc : Fin k → Fin k → S.Ainf) (i : Fin k) : S.Ainf :=
  (∏ l, d l) * (dA (g i) + e * g i) +
    ∑ j ∈ univ.filter (fun j => i < j), g j * ((∏ l ∈ univ.erase j, d l) * cc j i)

theorem expand_triangularCoeffDenom {q k : ℕ} (Φ : (Fin q → S.Ainf) →+ (Fin q → S.Ainf)) (dA : S.Ainf →+ S.Ainf)
    (b : Fin k → Fin q → S.Ainf) (cc : Fin k → Fin k → S.Ainf) (d : Fin k → S.Ainf) (e0 e : S.Ainf)
    (g : Fin k → S.Ainf)
    (hL : ∀ j, Φ (g j • b j) = dA (g j) • b j + g j • Φ (b j))
    (hΦ : ∀ j, d j • (Φ (b j) - e0 • b j) = ∑ i ∈ univ.filter (fun i => i < j), cc j i • b i) :
    (∏ l, d l) • (Φ (∑ j, g j • b j) - e • ∑ j, g j • b j) =
      ∑ i, triangularCoeffDenom dA (e0 - e) g d cc i • b i := by
  have hu : Φ (∑ j, g j • b j) = ∑ j, (dA (g j) • b j + g j • Φ (b j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hL j
  rw [hu]
  funext x
  have hdx : ∀ j, d j * (Φ (b j) x - e0 * b j x) =
      ∑ i ∈ univ.filter (fun i => i < j), cc j i * b i x := by
    intro j
    have := congrFun (hΦ j) x
    simpa only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul] using this
  have hP : ∀ j, (∏ l, d l) = d j * ∏ l ∈ univ.erase j, d l := fun j =>
    (Finset.mul_prod_erase univ d (Finset.mem_univ j)).symm
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul]
  have hm : e * ∑ j, g j * b j x = ∑ j, e * (g j * b j x) := by rw [Finset.mul_sum]
  have h1 : (∏ l, d l) * (∑ j, (dA (g j) * b j x + g j * Φ (b j) x) - e * ∑ j, g j * b j x) =
      ∑ j, ((∏ l, d l) * (dA (g j) + (e0 - e) * g j) * b j x +
        g j * (∏ l ∈ univ.erase j, d l) * (d j * (Φ (b j) x - e0 * b j x))) := by
    rw [hm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hP j]
    ring
  rw [h1]
  simp only [hdx]
  have hswap : ∑ j, g j * (∏ l ∈ univ.erase j, d l) *
        ∑ i ∈ univ.filter (fun i => i < j), cc j i * b i x =
      ∑ i, (∑ j ∈ univ.filter (fun j => i < j), g j * ((∏ l ∈ univ.erase j, d l) * cc j i)) *
        b i x := by
    simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [triangularCoeffDenom]
  ring

end

end AbsoluteGrothendieck.UniformSenBounds.Core
