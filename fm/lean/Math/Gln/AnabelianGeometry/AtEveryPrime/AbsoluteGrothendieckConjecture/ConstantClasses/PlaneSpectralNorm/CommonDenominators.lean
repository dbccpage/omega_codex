import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.CommonDenominators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.SubringApproximation

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : AbsoluteGrothendieck.ConstantClassPlane.PBAtEveryPrime p h)

theorem exists_common_denominator_approx_atEveryPrime {n : ℕ} {P : IteratedPowerSeries D.K → Prop} (hP : ∀ g, P g → T2 (D.r n) (D.ρ n) g) (hP1 : P 1)
    (hPmul : ∀ g g', P g → P g' → P (g * g'))
    (hden : ∀ g, D.IsConvergentOverSubfield n g → ∀ ε : ℝ, 0 < ε → ∃ Q g', P Q ∧ Q ≠ 0 ∧ P g' ∧ D.ga n (Q * g - g') ≤ ε * D.ga n Q)
    (T : Finset (Fin h → ℤ_[p])) (g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K) (hg : ∀ a ∈ T, D.IsConvergentOverSubfield n (g a))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (Q : IteratedPowerSeries D.K) (g' : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K), P Q ∧ Q ≠ 0 ∧ (∀ a ∈ T, P (g' a)) ∧
      ∀ a ∈ T, D.ga n (Q * g a - g' a) ≤ ε * D.ga n Q := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, fun _ => 0, hP1, one_ne_zero, by simp, by simp⟩
  | insert a T ha ih =>
    obtain ⟨Q0, g0, hQ0, hQ00, hg0, he0⟩ := ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))
    obtain ⟨Q1, g1, hQ1, hQ10, hg1, he1⟩ := hden (g a) (hg a (Finset.mem_insert_self a T)) ε hε
    refine ⟨Q0 * Q1, fun b => if b = a then Q0 * g1 else Q1 * g0 b, hPmul _ _ hQ0 hQ1,
      mul_ne_zero hQ00 hQ10, ?_, ?_⟩
    · intro b hb
      by_cases hba : b = a
      · simp only [hba, if_true]; exact hPmul _ _ hQ0 hg1
      · simp only [hba, if_false]
        exact hPmul _ _ hQ1 (hg0 b ((Finset.mem_insert.1 hb).resolve_left hba))
    · intro b hb
      have tQ0 := hP _ hQ0
      have tQ1 := hP _ hQ1
      have hgb := (hg b hb).1
      by_cases hba : b = a
      · subst hba
        simp only [if_true]
        have e : Q0 * Q1 * g b - Q0 * g1 = Q0 * (Q1 * g b - g1) := by ring
        rw [e, ga_mul_eq_atEveryPrime D tQ0 (T2_sub_atEveryPrime D (levelConvergent_mul_atEveryPrime D tQ1 hgb) (hP _ hg1)), ga_mul_eq_atEveryPrime D tQ0 tQ1]
        calc D.ga n Q0 * D.ga n (Q1 * g b - g1) ≤ D.ga n Q0 * (ε * D.ga n Q1) :=
              mul_le_mul_of_nonneg_left he1 (ga_nonneg_atEveryPrime D n _)
          _ = ε * (D.ga n Q0 * D.ga n Q1) := by ring
      · simp only [hba, if_false]
        have hbT : b ∈ T := (Finset.mem_insert.1 hb).resolve_left hba
        have e : Q0 * Q1 * g b - Q1 * g0 b = Q1 * (Q0 * g b - g0 b) := by ring
        rw [e, ga_mul_eq_atEveryPrime D tQ1 (T2_sub_atEveryPrime D (levelConvergent_mul_atEveryPrime D tQ0 hgb) (hP _ (hg0 b hbT))), ga_mul_eq_atEveryPrime D tQ0 tQ1]
        calc D.ga n Q1 * D.ga n (Q0 * g b - g0 b) ≤ D.ga n Q1 * (ε * D.ga n Q0) :=
              mul_le_mul_of_nonneg_left (he0 b hbT) (ga_nonneg_atEveryPrime D n _)
          _ = ε * (D.ga n Q0 * D.ga n Q1) := by ring

theorem exists_approx_levelRing_common_denominator_atEveryPrime {n : ℕ} {S : Subring (IteratedPowerSeries D.K)} {P : IteratedPowerSeries D.K → Prop} (hPS : ∀ g, P g → g ∈ S)
    (hP : ∀ g, P g → T2 (D.r n) (D.ρ n) g) (hP1 : P 1)
    (hPmul : ∀ g g', P g → P g' → P (g * g'))
    (hden : ∀ g, D.IsConvergentOverSubfield n g → ∀ ε : ℝ, 0 < ε → ∃ Q g', P Q ∧ Q ≠ 0 ∧ P g' ∧ D.ga n (Q * g - g') ≤ ε * D.ga n Q)
    (hbr : ∀ a, D.br a ∈ S) {f : IteratedPowerSeries D.K} {T : Finset (Fin h → ℤ_[p])} {g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K}
    (hfg : D.IsLevelDecomposition₂ n D.F f T g) (ε : ℝ) (hε : 0 < ε) :
    ∃ (Q : IteratedPowerSeries D.K) (g' : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K), P Q ∧ Q ≠ 0 ∧
      (∑ a ∈ T, D.br a * g' a) ∈ S ∧ D.IsLevelDecomposition₂ n ⊤ (∑ a ∈ T, D.br a * g' a) T g' ∧
      (∀ a ∈ T, D.ga n (Q * g a - g' a) ≤ ε * D.ga n Q) ∧
      D.gn n (Q * f - ∑ a ∈ T, D.br a * g' a) ≤ ε * D.ga n Q := by
  obtain ⟨hf, hgT⟩ := hfg
  obtain ⟨Q, g', hQ, hQ0, hg', he⟩ := exists_common_denominator_approx_atEveryPrime D hP hP1 hPmul hden T g (fun a ha => hgT a ha) ε hε
  refine ⟨Q, g', hQ, hQ0, S.sum_mem fun a ha => S.mul_mem (hbr a) (hPS _ (hg' a ha)),
    ⟨rfl, fun a ha => ⟨hP _ (hg' a ha), fun _ _ => Subfield.mem_top _⟩⟩, he, ?_⟩
  have e : Q * f - ∑ a ∈ T, D.br a * g' a = ∑ a ∈ T, ex (D.β a) (D.γ a) * (Q * g a - g' a) := by
    rw [hf, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    show _ - ex (D.β a) (D.γ a) * g' a = _
    ring
  rw [e]
  refine D.componentNorm_le_of_decomposition (T := T) (g := fun a => Q * g a - g' a) ⟨rfl, fun a ha => ⟨?_, fun _ _ => Subfield.mem_top _⟩⟩
    (mul_nonneg hε.le (ga_nonneg_atEveryPrime D n Q)) he
  exact T2_sub_atEveryPrime D (levelConvergent_mul_atEveryPrime D (hP _ hQ) (hgT a ha).1) (hP _ (hg' a ha))

end

end AbsoluteGrothendieck.ConstantClassPlane.Norm
