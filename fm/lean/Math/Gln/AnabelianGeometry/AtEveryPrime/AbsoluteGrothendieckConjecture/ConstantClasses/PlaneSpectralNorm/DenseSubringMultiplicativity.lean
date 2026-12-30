import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.DenseSubringMultiplicativity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.CommonDenominators

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : AbsoluteGrothendieck.ConstantClassPlane.PBAtEveryPrime p h)

theorem levelSpectralNorm_mul_of_dense_atEveryPrime {n : ℕ} {S : Subring (IteratedPowerSeries D.K)} {P : IteratedPowerSeries D.K → Prop}
    (hSA : ∀ f ∈ S, D.A n ⊤ f) (hsp : ∀ f ∈ S, ∀ g ∈ S, D.sp n (f * g) = D.sp n f * D.sp n g)
    (hPS : ∀ g, P g → g ∈ S) (hP : ∀ g, P g → T2 (D.r n) (D.ρ n) g) (hP1 : P 1)
    (hPmul : ∀ g g', P g → P g' → P (g * g'))
    (hden : ∀ g, D.IsConvergentOverSubfield n g → ∀ ε : ℝ, 0 < ε → ∃ Q g', P Q ∧ Q ≠ 0 ∧ P g' ∧ D.ga n (Q * g - g') ≤ ε * D.ga n Q)
    (hbr : ∀ a, D.br a ∈ S) :
    ∀ f g, D.A n D.F f → D.A n D.F g → D.sp n (f * g) = D.sp n f * D.sp n g := by
  intro f g hf hg
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  obtain ⟨gf, hgf⟩ := D.A_rep le_rfl hΞ hf
  obtain ⟨gg, hgg⟩ := D.A_rep le_rfl hΞ hg
  have hfA := D.levelRing_mono_subfield n le_top hf
  have hgA := D.levelRing_mono_subfield n le_top hg
  obtain ⟨SA, hSAi⟩ := D.A_ring n (F' := ⊤) le_top
  have mA : ∀ x y, D.A n ⊤ x → D.A n ⊤ y → D.A n ⊤ (x * y) := fun x y hx hy =>
    (hSAi _).1 (SA.mul_mem ((hSAi _).2 hx) ((hSAi _).2 hy))
  have sA : ∀ x y, D.A n ⊤ x → D.A n ⊤ y → D.A n ⊤ (x - y) := fun x y hx hy =>
    (hSAi _).1 (SA.sub_mem ((hSAi _).2 hx) ((hSAi _).2 hy))
  have hu0 := (D.componentNorm_nonneg_and_spectralNorm_nonneg n f).2
  have hv0 := (D.componentNorm_nonneg_and_spectralNorm_nonneg n g).2
  set M := max (max (D.gn n f) (D.gn n g)) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMf : D.gn n f ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMg : D.gn n g ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  suffices H : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |D.sp n (f * g) - D.sp n f * D.sp n g| ≤ 0 + ε * (M + D.sp n f + D.sp n g + 1) by
    have := le_of_forall_le_add_eps_mul (by linarith) H
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  intro ε hε hε1
  rw [zero_add]
  obtain ⟨Q1, gf', hQ1, hQ10, hf1S, -, -, hgn1⟩ := exists_approx_levelRing_common_denominator_atEveryPrime D hPS hP hP1 hPmul hden hbr hgf ε hε
  obtain ⟨Q2, gg', hQ2, hQ20, hg1S, -, -, hgn2⟩ := exists_approx_levelRing_common_denominator_atEveryPrime D hPS hP hP1 hPmul hden hbr hgg ε hε
  set f1 := ∑ a ∈ Ξ, D.br a * gf' a
  set g1 := ∑ a ∈ Ξ, D.br a * gg' a
  have tQ1 := hP _ hQ1
  have tQ2 := hP _ hQ2
  have hq1 := ga_pos_of_ne_zero_atEveryPrime D tQ1 hQ10
  have hq2 := ga_pos_of_ne_zero_atEveryPrime D tQ2 hQ20
  have aQ1 := mem_levelRing_of_convergent_atEveryPrime D tQ1
  have aQ2 := mem_levelRing_of_convergent_atEveryPrime D tQ2
  have hX := mA _ _ aQ1 hfA
  have hY := mA _ _ aQ2 hgA
  have hf1A := hSA _ hf1S
  have hg1A := hSA _ hg1S
  have e1 : D.sp n (Q1 * f) = D.ga n Q1 * D.sp n f := (D.spectralNorm_eq_and_mul tQ1 hfA).2
  have e2 : D.sp n (Q2 * g) = D.ga n Q2 * D.sp n g := (D.spectralNorm_eq_and_mul tQ2 hgA).2
  have e3 : D.sp n ((Q1 * f) * (Q2 * g)) = D.ga n Q1 * D.ga n Q2 * D.sp n (f * g) := by
    rw [show (Q1 * f) * (Q2 * g) = Q1 * (Q2 * (f * g)) by ring,
      (D.spectralNorm_eq_and_mul tQ1 (mA _ _ aQ2 (mA _ _ hfA hgA))).2, (D.spectralNorm_eq_and_mul tQ2 (mA _ _ hfA hgA)).2]
    ring
  have e4 := hsp _ hf1S _ hg1S
  have d1 : |D.ga n Q1 * D.sp n f - D.sp n f1| ≤ ε * D.ga n Q1 := by
    rw [← e1]; exact (lipschitz_abs_spectralNorm_sub_le_gn_sub_atEveryPrime D hX hf1A).trans hgn1
  have d2 : |D.ga n Q2 * D.sp n g - D.sp n g1| ≤ ε * D.ga n Q2 := by
    rw [← e2]; exact (lipschitz_abs_spectralNorm_sub_le_gn_sub_atEveryPrime D hY hg1A).trans hgn2
  have gX : D.gn n (Q1 * f) = D.ga n Q1 * D.gn n f := (D.componentNorm_eq_and_mul tQ1 hfA).2
  have gY : D.gn n (Q2 * g) = D.ga n Q2 * D.gn n g := (D.componentNorm_eq_and_mul tQ2 hgA).2
  have hf1 : D.gn n f1 ≤ D.ga n Q1 * M := by
    have := D.componentNorm_add_le_max hX (sA _ _ hf1A hX)
    rw [add_sub_cancel] at this
    refine this.trans (max_le ?_ ?_)
    · rw [gX]; exact mul_le_mul_of_nonneg_left hMf hq1.le
    · rw [show f1 - Q1 * f = -(Q1 * f - f1) by ring, (D.componentNorm_neg_and_spectralNorm_neg n _).1]
      refine hgn1.trans ?_
      nlinarith
  have d3 : |D.ga n Q1 * D.ga n Q2 * D.sp n (f * g) - D.sp n f1 * D.sp n g1| ≤
      ε * D.ga n Q1 * D.ga n Q2 * M := by
    rw [← e3, ← e4]
    refine (lipschitz_abs_spectralNorm_sub_le_gn_sub_atEveryPrime D (mA _ _ hX hY) (mA _ _ hf1A hg1A)).trans ?_
    rw [show Q1 * f * (Q2 * g) - f1 * g1 = (Q1 * f - f1) * (Q2 * g) + f1 * (Q2 * g - g1) by ring]
    refine (D.componentNorm_add_le_max (mA _ _ (sA _ _ hX hf1A) hY) (mA _ _ hf1A (sA _ _ hY hg1A))).trans (max_le ?_ ?_)
    · refine (D.componentNorm_mul_le (sA _ _ hX hf1A) hY).trans ?_
      rw [gY]
      calc D.gn n (Q1 * f - f1) * (D.ga n Q2 * D.gn n g) ≤ (ε * D.ga n Q1) * (D.ga n Q2 * M) :=
            mul_le_mul hgn1 (mul_le_mul_of_nonneg_left hMg hq2.le)
              (mul_nonneg hq2.le (D.componentNorm_nonneg_and_spectralNorm_nonneg n g).1) (by positivity)
        _ = _ := by ring
    · refine (D.componentNorm_mul_le hf1A (sA _ _ hY hg1A)).trans ?_
      calc D.gn n f1 * D.gn n (Q2 * g - g1) ≤ (D.ga n Q1 * M) * (ε * D.ga n Q2) :=
            mul_le_mul hf1 hgn2 (D.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 (by positivity)
        _ = _ := by ring
  have hsf1 : |D.sp n f1| ≤ D.ga n Q1 * D.sp n f + ε * D.ga n Q1 := by
    rw [abs_of_nonneg (D.componentNorm_nonneg_and_spectralNorm_nonneg n f1).2]
    linarith [(abs_sub_le_iff.1 d1).2]
  have hq12 : 0 < D.ga n Q1 * D.ga n Q2 := mul_pos hq1 hq2
  have key : D.ga n Q1 * D.ga n Q2 * |D.sp n (f * g) - D.sp n f * D.sp n g| ≤
      D.ga n Q1 * D.ga n Q2 * (ε * (M + D.sp n f + D.sp n g + 1)) := by
    calc D.ga n Q1 * D.ga n Q2 * |D.sp n (f * g) - D.sp n f * D.sp n g|
        = |D.ga n Q1 * D.ga n Q2 * (D.sp n (f * g) - D.sp n f * D.sp n g)| := by
          rw [abs_mul, abs_of_pos hq12]
      _ = |(D.ga n Q1 * D.ga n Q2 * D.sp n (f * g) - D.sp n f1 * D.sp n g1) +
            (D.sp n f1 * (D.sp n g1 - D.ga n Q2 * D.sp n g) +
              (D.ga n Q2 * D.sp n g) * (D.sp n f1 - D.ga n Q1 * D.sp n f))| := by
          congr 1; ring
      _ ≤ |D.ga n Q1 * D.ga n Q2 * D.sp n (f * g) - D.sp n f1 * D.sp n g1| +
            (|D.sp n f1| * |D.ga n Q2 * D.sp n g - D.sp n g1| +
              (D.ga n Q2 * D.sp n g) * |D.ga n Q1 * D.sp n f - D.sp n f1|) := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
          rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hq2.le hv0), abs_sub_comm (D.sp n g1),
            abs_sub_comm (D.sp n f1)]
      _ ≤ ε * D.ga n Q1 * D.ga n Q2 * M +
            ((D.ga n Q1 * D.sp n f + ε * D.ga n Q1) * (ε * D.ga n Q2) +
              (D.ga n Q2 * D.sp n g) * (ε * D.ga n Q1)) := by
          gcongr
      _ ≤ _ := by
          have h0 : 0 ≤ ε * (D.ga n Q1 * D.ga n Q2) := by positivity
          nlinarith
  exact le_of_mul_le_mul_left key hq12

end

end AbsoluteGrothendieck.ConstantClassPlane.Norm
