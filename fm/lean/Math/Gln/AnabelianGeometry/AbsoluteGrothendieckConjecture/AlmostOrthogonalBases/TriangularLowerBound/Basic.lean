import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ConnectionEigenvectors.Eigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.ConnectionBound.RestrictedConnection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Derivation

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G}

def triangularCoeff (dA : S.Ainf →+ S.Ainf) (e : S.Ainf) {k : ℕ} (g : Fin k → S.Ainf)
    (cc : Fin k → Fin k → S.Ainf) (i : Fin k) : S.Ainf :=
  dA (g i) + e * g i + ∑ j ∈ univ.filter (fun j => i < j), g j * cc j i

theorem map_sum_sub_smul_eq_sum_triangularCoeff {q k : ℕ} (Φ : (Fin q → S.Ainf) →+ (Fin q → S.Ainf)) (dA : S.Ainf →+ S.Ainf)
    (b : Fin k → Fin q → S.Ainf) (cc : Fin k → Fin k → S.Ainf) (e0 e : S.Ainf)
    (g : Fin k → S.Ainf)
    (hL : ∀ j, Φ (g j • b j) = dA (g j) • b j + g j • Φ (b j))
    (hΦ : ∀ j, Φ (b j) = e0 • b j + ∑ i ∈ univ.filter (fun i => i < j), cc j i • b i) :
    Φ (∑ j, g j • b j) - e • ∑ j, g j • b j =
      ∑ i, triangularCoeff dA (e0 - e) g cc i • b i := by
  have hu : Φ (∑ j, g j • b j) = ∑ j, (dA (g j) • b j + g j • (e0 • b j +
      ∑ i ∈ univ.filter (fun i => i < j), cc j i • b i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hL j, hΦ j]
  rw [hu]
  funext x
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, triangularCoeff]
  have hswap : ∑ j, g j * ∑ i ∈ univ.filter (fun i => i < j), cc j i * b i x =
      ∑ i, (∑ j ∈ univ.filter (fun j => i < j), g j * cc j i) * b i x := by
    simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hR : ∑ i, (dA (g i) + (e0 - e) * g i +
        ∑ j ∈ univ.filter (fun j => i < j), g j * cc j i) * b i x =
      ∑ i, (dA (g i) + (e0 - e) * g i) * b i x +
        ∑ i, (∑ j ∈ univ.filter (fun j => i < j), g j * cc j i) * b i x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hm : e * ∑ j, g j * b j x = ∑ j, e * (g j * b j x) := by rw [Finset.mul_sum]
  rw [hR, ← hswap, ← Finset.sum_add_distrib, hm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem triangularCoeff_mem {n k : ℕ} (dA : S.Ainf →+ S.Ainf) (hdA : ∀ f ∈ S.A n ⊤, dA f ∈ S.A n ⊤)
    {e : S.Ainf} (he : e ∈ S.A n ⊤) {g : Fin k → S.Ainf} (hg : ∀ j, g j ∈ S.A n ⊤)
    {cc : Fin k → Fin k → S.Ainf} (hcc : ∀ j i, cc j i ∈ S.A n ⊤) (i : Fin k) :
    triangularCoeff dA e g cc i ∈ S.A n ⊤ :=
  add_mem (add_mem (hdA _ (hg i)) (mul_mem he (hg i)))
    (sum_mem fun j _ => mul_mem (hg j) (hcc j i))

theorem snorm_mul_le_pow_of_triangular (hN : W4Norm S) {n k : ℕ} (K c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M)
    (dA : S.Ainf →+ S.Ainf) (hdA : ∀ f ∈ S.A n ⊤, dA f ∈ S.A n ⊤) (e : S.Ainf)
    (he : e ∈ S.A n ⊤) (nb : Fin k → ℝ) (hnb : ∀ j, 0 ≤ nb j) (g : Fin k → S.Ainf) (cc : Fin k → Fin k → S.Ainf)
    (hg : ∀ j, g j ∈ S.A n ⊤) (hcc : ∀ j i, cc j i ∈ S.A n ⊤)
    (hh : ∀ i, S.snorm (triangularCoeff dA e g cc i) * nb i ≤ K * M)
    (hccb : ∀ j i, i < j → S.snorm (cc j i) * nb i ≤ K * nb j)
    (hD : ∀ f ∈ S.A n ⊤, c * S.snorm f ≤ S.snorm (dA f + e * f)) :
    ∀ i : Fin k, S.snorm (g i) * nb i ≤ (max K 0 / c + 1) ^ (k - i.val) * M := by
  set Kp := max K 0 with hKp
  set a := Kp / c + 1 with ha
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have ha1 : 1 ≤ a := by
    have : 0 ≤ Kp / c := div_nonneg hKp0 hc.le
    linarith
  have hca : Kp ≤ c * a := by
    rw [ha, mul_add, mul_div_cancel₀ _ hc.ne', mul_one]; linarith
  have key : ∀ m, ∀ i : Fin k, k - i.val = m → S.snorm (g i) * nb i ≤ a ^ m * M := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      by_cases hb0 : nb i ≤ 0
      · have h1 : S.snorm (g i) * nb i ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (snorm_nonneg S _) hb0
        exact h1.trans (mul_nonneg (pow_nonneg (by linarith) _) hM)
      have hbpos : 0 < nb i := not_le.1 hb0
      have hm1 : 1 ≤ m := by have := i.isLt; omega
      set B := Kp * (a ^ (m - 1) * M) with hB
      have hB0 : 0 ≤ B := mul_nonneg hKp0 (mul_nonneg (pow_nonneg (by linarith) _) hM)
      have hterm : ∀ j ∈ univ.filter (fun j => i < j),
          S.snorm (g j * cc j i) ≤ B / nb i := by
        intro j hj
        have hij : i < j := (Finset.mem_filter.1 hj).2
        have hjm : k - j.val < m := by
          have := j.isLt; have : i.val < j.val := hij; omega
        have hIH := ih _ hjm j rfl
        have hpow : a ^ (k - j.val) ≤ a ^ (m - 1) := pow_le_pow_right₀ ha1 (by omega)
        have hgj : S.snorm (g j) * nb j ≤ a ^ (m - 1) * M :=
          hIH.trans (mul_le_mul_of_nonneg_right hpow hM)
        rw [le_div_iff₀ hbpos]
        have hmul := snorm_mul_le S (A_le_R0 S n (hg j)) (A_le_R0 S n (hcc j i))
        have hcj : S.snorm (cc j i) * nb i ≤ Kp * nb j :=
          (hccb j i hij).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hnb j))
        calc S.snorm (g j * cc j i) * nb i ≤ S.snorm (g j) * S.snorm (cc j i) * nb i :=
              mul_le_mul_of_nonneg_right hmul hbpos.le
          _ = S.snorm (g j) * (S.snorm (cc j i) * nb i) := by ring
          _ ≤ S.snorm (g j) * (Kp * nb j) :=
              mul_le_mul_of_nonneg_left hcj (snorm_nonneg S _)
          _ = Kp * (S.snorm (g j) * nb j) := by ring
          _ ≤ Kp * (a ^ (m - 1) * M) := mul_le_mul_of_nonneg_left hgj hKp0
      set T := ∑ j ∈ univ.filter (fun j => i < j), g j * cc j i with hT
      have hTmem : T ∈ S.A n ⊤ := sum_mem fun j _ => mul_mem (hg j) (hcc j i)
      have hTle : S.snorm T ≤ B / nb i :=
        AbsoluteGrothendieck.MultivariableSenOperator.Leaf.multiplicativeFormalGroup_lemma7 (S := S) hN _ _
          (fun j _ => mul_mem (hg j) (hcc j i)) (div_nonneg hB0 hbpos.le) hterm
      have hTb : S.snorm T * nb i ≤ B := by
        have := mul_le_mul_of_nonneg_right hTle hbpos.le
        rwa [div_mul_cancel₀ _ hbpos.ne'] at this
      have hDg : dA (g i) + e * g i = triangularCoeff dA e g cc i - T := by
        simp only [triangularCoeff, hT, add_sub_cancel_right]
      have hDmem : dA (g i) + e * g i ∈ S.A n ⊤ := add_mem (hdA _ (hg i)) (mul_mem he (hg i))
      have hmax : S.snorm (dA (g i) + e * g i) ≤
          max (S.snorm (triangularCoeff dA e g cc i)) (S.snorm T) := by
        rw [hDg]
        exact AbsoluteGrothendieck.SenModuleBundle.Bd.snorm_sub S (triangularCoeff_mem dA hdA he hg hcc i) hTmem
      have hpow1 : 1 ≤ a ^ (m - 1) := one_le_pow₀ ha1
      have hKM : K * M ≤ B := by
        calc K * M ≤ Kp * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM
          _ = Kp * (1 * M) := by ring
          _ ≤ B := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow1 hM) hKp0
      have hcg : c * (S.snorm (g i) * nb i) ≤ B := by
        calc c * (S.snorm (g i) * nb i) = (c * S.snorm (g i)) * nb i := by ring
          _ ≤ S.snorm (dA (g i) + e * g i) * nb i :=
              mul_le_mul_of_nonneg_right (hD _ (hg i)) hbpos.le
          _ ≤ max (S.snorm (triangularCoeff dA e g cc i)) (S.snorm T) * nb i :=
              mul_le_mul_of_nonneg_right hmax hbpos.le
          _ = max (S.snorm (triangularCoeff dA e g cc i) * nb i) (S.snorm T * nb i) :=
              max_mul_of_nonneg _ _ hbpos.le
          _ ≤ B := max_le ((hh i).trans hKM) hTb
      have hBle : B ≤ c * (a ^ m * M) := by
        have hm' : a ^ m = a * a ^ (m - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hm', hB]
        have hx : 0 ≤ a ^ (m - 1) * M := mul_nonneg (pow_nonneg (by linarith) _) hM
        calc Kp * (a ^ (m - 1) * M) ≤ (c * a) * (a ^ (m - 1) * M) :=
              mul_le_mul_of_nonneg_right hca hx
          _ = c * (a * a ^ (m - 1) * M) := by ring
      exact le_of_mul_le_mul_left (hcg.trans hBle) hc
  exact fun i => key _ i rfl

end

end AbsoluteGrothendieck.UniformSenBounds.Core
