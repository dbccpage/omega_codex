import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.InvariantBasis.TriangularBases

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def expCoboundary (a : padicRationalSpace p S.h) (σ : G) : S.PS := S.expLin (S.lin (S.act σ a - a))

def coboundaryVector {m Q : ℕ} (e : Fin m → Fin Q → S.Ainf) (k : ℕ) (a : padicRationalSpace p S.h) (σ : G)
    (d : S.PS) (γ : Fin m → S.PS) : Fin Q → S.Ainf :=
  initialCombination S e k (fun j => S.mono 0 (d * (S.semilinearActPowerSeries σ (γ j) * expCoboundary S a σ) - S.semilinearActPowerSeries σ d * γ j))

def almostInvariantConst (M R : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (almostInvariantConst M R k * M) R

theorem almostInvariantConst_nonneg {M R : ℝ} (hR : 0 ≤ R) : ∀ k, 0 ≤ almostInvariantConst M R k
  | 0 => le_rfl
  | k + 1 => le_max_of_le_right hR

variable {S}

theorem tri_lc {m Q : ℕ} (e : Fin m → Fin Q → S.Ainf) (U : Fin m → Fin m → S.PS)
    (kk : Fin m) : triangularCombination S U e kk = initialCombination S e (kk.val + 1) (fun j => S.mono 0 (U j kk)) := by
  rw [triangularCombination_eq, initialCombination_succ]

theorem expCoboundary_mem {a : padicRationalSpace p S.h} {σ : G} (h : S.act σ a - a ∈ S.T) :
    expCoboundary S a σ ∈ S.PolydiscTateAlgebra S.F' := AbsoluteGrothendieck.PadicPeriodAnalysis.R.expLin_lin_mem_OP S h

theorem expCoboundary_le {a : padicRationalSpace p S.h} {σ : G} (h : S.act σ a - a ∈ S.T) :
    S.gauss (expCoboundary S a σ) ≤ 1 :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.gauss_expLin_lin_le_one S
    (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_closure_le S (AddSubgroup.subset_closure h))

theorem OP_fix (H : Subgroup G) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra S.F') : f ∈ S.PolydiscTateAlgebra (S.fix H) :=
  Subring.mem_inf.2 ⟨(Subring.mem_inf.1 hf).1, fun I σ hσ => hσ.2 _ ((Subring.mem_inf.1 hf).2 I)⟩

theorem almost_invariant_vector_norm_le {m Q n i : ℕ} {e : Fin m → Fin Q → S.Ainf} {U : Fin m → Fin m → S.PS} {C : ℝ}
    (hW : W4Norm S) (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    (he : ∀ k i, e k i ∈ S.A n S.F') (hAO : almostOrthogonalUpTo S n U e i C) (hC : 0 ≤ C)
    {H : Subgroup G} (Ut : G → Matrix (Fin Q) (Fin Q) S.Ainf)
    (hiso : ∀ σ ∈ H, ∀ v : Fin Q → S.Ainf, entriesMem S n v →
      vectorSpectralNorm S (matrixTwistedVectorAction S Ut σ v) = vectorSpectralNorm S v)
    (hfix : ∀ σ ∈ H, ∀ k, matrixTwistedVectorAction S Ut σ (e k) = e k)
    {a : padicRationalSpace p S.h} {cR : ℝ} (hR : coboundaryBound S H a cR) :
    ∀ k, k ≤ i → k ≤ m → ∀ (γ : Fin m → S.PS), (∀ j, γ j ∈ S.PolydiscTateAlgebra S.F') →
      ∀ d ∈ S.PolydiscTateAlgebra S.F', d ≠ 0 → ∀ ε : ℝ, 0 ≤ ε →
      (∀ σ ∈ H, S.act σ a - a ∈ S.T →
        vectorSpectralNorm S (coboundaryVector S e k a σ d γ) ≤ ε * S.gauss d ^ 2) →
      vectorSpectralNorm S (initialCombination S e k (fun j => S.mono 0 (γ j))) ≤
        almostInvariantConst (max 1 ((p : ℝ) ^ cR * C)) ((p : ℝ) ^ cR * C) k * ε * S.gauss d := by
  have hpc : 0 < (p : ℝ) ^ cR :=
    Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) cR
  set M := max 1 ((p : ℝ) ^ cR * C) with hM
  set R := (p : ℝ) ^ cR * C with hRdef
  have hR0 : 0 ≤ R := mul_nonneg hpc.le hC
  intro k
  induction k with
  | zero =>
    intro _ _ γ _ d _ _ ε _ _
    rw [initialCombination_zero]
    refine (vectorSpectralNorm_le_of_forall_le S le_rfl fun j => by rw [Pi.zero_apply, spectral_snorm_zero]).trans ?_
    simp [almostInvariantConst]
  | succ k ih =>
    intro hk hkm' γ hγ d hd hd0 ε hε hyp
    have hU := hAO.1
    have hUd := hAO.2.1
    have hkm : k < m := by omega
    let kk : Fin m := ⟨k, hkm⟩
    have hkk : kk.val < i := by show k < i; omega
    have hUk := hU kk kk hkk
    set u := U kk kk with hu
    have hgu := gauss_pos_of_mem_OP S hUk (hUd kk hkk)
    have hgd := gauss_pos_of_mem_OP S hd hd0
    have hγA : ∀ j, S.mono 0 (γ j) ∈ S.A n S.F' := fun j => mono0_mem S (hγ j)
    have hbV : entriesMem S n (triangularCombination S U e kk) := entriesMem_triangularCombination e he (fun j => hU j kk hkk)
    set b := triangularCombination S U e kk with hbdef
    have hb0 := vectorSpectralNorm_nonneg S b
    have htopγ : S.gauss (γ kk) * vectorSpectralNorm S b ≤ R * S.gauss u * ε * S.gauss d := by
      rcases eq_or_lt_of_le hb0 with hb | hb
      · rw [← hb, mul_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hR0 hgu.le) hε) hgd.le
      · have hC1 := hR (γ kk) (OP_fix H (hγ kk)) d (OP_fix H hd) hd0
          (C * S.gauss u * ε / vectorSpectralNorm S b) (fun σ hσ hσa => ?_)
        · have := mul_le_mul_of_nonneg_right hC1 hb.le
          calc S.gauss (γ kk) * vectorSpectralNorm S b
              ≤ (p : ℝ) ^ cR * (C * S.gauss u * ε / vectorSpectralNorm S b) * S.gauss d * vectorSpectralNorm S b :=
                this
            _ = R * S.gauss u * ε * S.gauss d := by rw [hRdef]; field_simp
        · have hcoef : ∀ j, S.mono 0 (d * (S.semilinearActPowerSeries σ (γ j) * expCoboundary S a σ) - S.semilinearActPowerSeries σ d * γ j) ∈
              S.A n S.F' := fun j => mono0_mem S (sub_mem (mul_mem hd (mul_mem
                (semilinearActPowerSeries_mem_OP S σ (hγ j)) (expCoboundary_mem hσa))) (mul_mem (semilinearActPowerSeries_mem_OP S σ hd)
                (hγ j)))
          have ht := top_coeff_norm_le hW hT he hAO kk hkk _ hcoef
          have hy := hyp σ hσ hσa
          rw [snorm_mono_zero_eq_gauss S hW hT (sub_mem (mul_mem hd (mul_mem (semilinearActPowerSeries_mem_OP S σ (hγ kk))
            (expCoboundary_mem hσa))) (mul_mem (semilinearActPowerSeries_mem_OP S σ hd) (hγ kk)))] at ht
          have h2 : S.gauss (d * (S.semilinearActPowerSeries σ (γ kk) * expCoboundary S a σ) - S.semilinearActPowerSeries σ d * γ kk) *
              vectorSpectralNorm S b ≤ C * S.gauss u * (ε * S.gauss d ^ 2) :=
            ht.trans (mul_le_mul_of_nonneg_left hy (mul_nonneg hC hgu.le))
          have h3 : S.semilinearActPowerSeries σ (γ kk) * S.expLin (S.lin (S.act σ a - a)) * d - γ kk * S.semilinearActPowerSeries σ d =
              d * (S.semilinearActPowerSeries σ (γ kk) * expCoboundary S a σ) - S.semilinearActPowerSeries σ d * γ kk := by
            simp only [expCoboundary]; ring
          rw [h3, gauss_act]
          calc S.gauss (d * (S.semilinearActPowerSeries σ (γ kk) * expCoboundary S a σ) - S.semilinearActPowerSeries σ d * γ kk)
              = S.gauss (d * (S.semilinearActPowerSeries σ (γ kk) * expCoboundary S a σ) - S.semilinearActPowerSeries σ d * γ kk) *
                  vectorSpectralNorm S b / vectorSpectralNorm S b := by field_simp
            _ ≤ C * S.gauss u * (ε * S.gauss d ^ 2) / vectorSpectralNorm S b :=
                div_le_div_of_nonneg_right h2 hb.le
            _ = C * S.gauss u * ε / vectorSpectralNorm S b * S.gauss d * S.gauss d := by ring
    let γ' : Fin m → S.PS := fun j => u * γ j - γ kk * U j kk
    have hγ' : ∀ j, γ' j ∈ S.PolydiscTateAlgebra S.F' := fun j =>
      sub_mem (mul_mem hUk (hγ j)) (mul_mem (hγ kk) (hU j kk hkk))
    have hd' : u * d ∈ S.PolydiscTateAlgebra S.F' := mul_mem hUk hd
    have hd0' : u * d ≠ 0 := mul_ne_zero (hUd kk hkk) hd0
    have hN' : initialCombination S e k (fun j => S.mono 0 (γ' j)) =
        S.mono 0 u • initialCombination S e (k + 1) (fun j => S.mono 0 (γ j)) -
          S.mono 0 (γ kk) • b := by
      rw [show k + 1 = kk.val + 1 from rfl, smul_sub_top_term_eq_initialCombination]
      simp only [γ', almostOrth_mono_sub, mono0_mul]
      rfl
    have hhyp' : ∀ σ ∈ H, S.act σ a - a ∈ S.T →
        vectorSpectralNorm S (coboundaryVector S e k a σ (u * d) γ') ≤ (M * ε) * S.gauss (u * d) ^ 2 := by
      intro σ hσ hσa
      have hE := expCoboundary_mem (S := S) hσa
      have le_preimage_slice_box := expCoboundary_le (S := S) hσa
      have hσu := semilinearActPowerSeries_mem_OP S σ hUk
      have hσd := semilinearActPowerSeries_mem_OP S σ hd
      have hσγ := semilinearActPowerSeries_mem_OP S σ (hγ kk)
      have htop0 : coboundaryVector S e k a σ (u * d) γ' = coboundaryVector S e (k + 1) a σ (u * d) γ' := by
        unfold coboundaryVector
        rw [show k + 1 = kk.val + 1 from rfl, initialCombination_succ]
        have : γ' kk = 0 := by simp only [γ']; ring
        rw [this, semilinearActPowerSeries_zero, zero_mul, mul_zero, mul_zero, sub_zero, ainf_mono_zero,
          zero_smul, zero_add]
      set sb := initialCombination S e (k + 1) (fun j => S.mono 0 (S.semilinearActPowerSeries σ (U j kk))) with hsb
      have hbl : b = initialCombination S e (k + 1) (fun j => S.mono 0 (U j kk)) := tri_lc e U kk
      have hid : coboundaryVector S e (k + 1) a σ (u * d) γ' =
          S.mono 0 (u * S.semilinearActPowerSeries σ u) • coboundaryVector S e (k + 1) a σ d γ -
            S.mono 0 (u * d * expCoboundary S a σ * S.semilinearActPowerSeries σ (γ kk)) • sb +
            S.mono 0 (S.semilinearActPowerSeries σ u * S.semilinearActPowerSeries σ d * γ kk) • b := by
        rw [hbl, hsb]
        unfold coboundaryVector
        rw [initialCombination_smul, initialCombination_smul, initialCombination_smul, initialCombination_sub, initialCombination_add]
        congr 1
        funext j
        rw [← mono0_mul, ← mono0_mul, ← mono0_mul, ← almostOrth_mono_sub,
          ← ainf_mono_add]
        congr 1
        simp only [γ', semilinearActPowerSeries_sub, semilinearActPowerSeries_mul]
        ring
      rw [htop0, hid]
      have hpvV : entriesMem S n (coboundaryVector S e (k + 1) a σ d γ) := entriesMem_initialCombination e he fun j =>
        mono0_mem S (sub_mem (mul_mem hd (mul_mem (semilinearActPowerSeries_mem_OP S σ (hγ j)) hE))
          (mul_mem hσd (hγ j)))
      have hsbV : entriesMem S n sb := entriesMem_initialCombination e he fun j =>
        mono0_mem S (semilinearActPowerSeries_mem_OP S σ (hU j kk hkk))
      have hsbn : vectorSpectralNorm S sb = vectorSpectralNorm S b := by
        have := hiso σ hσ b hbV
        rw [hbl, initialCombination, matrixTwistedVectorAction_comb S Ut σ e (hfix σ hσ)] at this
        rw [hbl, hsb]
        unfold initialCombination
        rw [← this]
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        rw [actA_mono0]
      have m1 := mono0_mem (n := n) S (mul_mem hUk hσu)
      have m2 := mono0_mem (n := n) S (mul_mem (mul_mem (mul_mem hUk hd) hE) hσγ)
      have m3 := mono0_mem (n := n) S (mul_mem (mul_mem hσu hσd) (hγ kk))
      refine (vectorSpectralNorm_add_le_max S (entriesMem_sub (entriesMem_smul m1 hpvV) (entriesMem_smul m2 hsbV))
        (entriesMem_smul m3 hbV)).trans (max_le ((vectorSpectralNorm_sub_le_max S (entriesMem_smul m1 hpvV)
        (entriesMem_smul m2 hsbV)).trans (max_le ?_ ?_)) ?_)
      · rw [vectorSpectralNorm_smul_of_entriesMem S hW hT m1 hpvV, snorm_mono_zero_eq_gauss S hW hT (mul_mem hUk hσu),
          gauss_mul_of_mem_OP S hUk hσu, gauss_act, gauss_mul_of_mem_OP S hUk hd]
        have := hyp σ hσ hσa
        calc S.gauss u * S.gauss u * vectorSpectralNorm S (coboundaryVector S e (k + 1) a σ d γ)
            ≤ S.gauss u * S.gauss u * (ε * S.gauss d ^ 2) :=
              mul_le_mul_of_nonneg_left this (mul_nonneg hgu.le hgu.le)
          _ = 1 * ε * (S.gauss u * S.gauss d) ^ 2 := by ring
          _ ≤ M * ε * (S.gauss u * S.gauss d) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
                (sq_nonneg _)
      · rw [vectorSpectralNorm_smul_of_entriesMem S hW hT m2 hsbV, hsbn,
          snorm_mono_zero_eq_gauss S hW hT (mul_mem (mul_mem (mul_mem hUk hd) hE) hσγ),
          gauss_mul_of_mem_OP S (mul_mem (mul_mem hUk hd) hE) hσγ,
          gauss_mul_of_mem_OP S (mul_mem hUk hd) hE, gauss_mul_of_mem_OP S hUk hd, gauss_act]
        calc S.gauss u * S.gauss d * S.gauss (expCoboundary S a σ) * S.gauss (γ kk) * vectorSpectralNorm S b
            ≤ S.gauss u * S.gauss d * 1 * S.gauss (γ kk) * vectorSpectralNorm S b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le_preimage_slice_box
                (mul_nonneg hgu.le hgd.le)) (powerSeries_gauss_nonneg S _)) hb0
            _ = S.gauss u * S.gauss d * (S.gauss (γ kk) * vectorSpectralNorm S b) := by ring
            _ ≤ S.gauss u * S.gauss d * (R * S.gauss u * ε * S.gauss d) :=
              mul_le_mul_of_nonneg_left htopγ (mul_nonneg hgu.le hgd.le)
            _ = R * ε * (S.gauss u * S.gauss d) ^ 2 := by ring
            _ ≤ M * ε * (S.gauss u * S.gauss d) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
                (sq_nonneg _)
      · rw [vectorSpectralNorm_smul_of_entriesMem S hW hT m3 hbV, snorm_mono_zero_eq_gauss S hW hT (mul_mem (mul_mem hσu hσd) (hγ kk)),
          gauss_mul_of_mem_OP S (mul_mem hσu hσd) (hγ kk), gauss_mul_of_mem_OP S hσu hσd,
          gauss_act, gauss_act, gauss_mul_of_mem_OP S hUk hd]
        calc S.gauss u * S.gauss d * S.gauss (γ kk) * vectorSpectralNorm S b
            = S.gauss u * S.gauss d * (S.gauss (γ kk) * vectorSpectralNorm S b) := by ring
          _ ≤ S.gauss u * S.gauss d * (R * S.gauss u * ε * S.gauss d) :=
              mul_le_mul_of_nonneg_left htopγ (mul_nonneg hgu.le hgd.le)
          _ = R * ε * (S.gauss u * S.gauss d) ^ 2 := by ring
          _ ≤ M * ε * (S.gauss u * S.gauss d) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
                (sq_nonneg _)
    have hM1 : 1 ≤ M := le_max_left _ _
    have ih' := ih (by omega) (by omega) γ' hγ' (u * d) hd' hd0' (M * ε)
      (mul_nonneg (zero_le_one.trans hM1) hε) hhyp'
    rw [hN', gauss_mul_of_mem_OP S hUk hd] at ih'
    have hK := almostInvariantConst_nonneg (M := M) hR0 k
    set N := initialCombination S e (k + 1) (fun j => S.mono 0 (γ j)) with hNdef
    have hNV : entriesMem S n N := entriesMem_initialCombination e he hγA
    have hu0 := mono0_mem (n := n) S hUk
    have e1 : S.mono 0 u • N = (S.mono 0 u • N - S.mono 0 (γ kk) • b) + S.mono 0 (γ kk) • b := by
      abel
    have h2 := vectorSpectralNorm_add_le_max S (entriesMem_sub (entriesMem_smul hu0 hNV) (entriesMem_smul (hγA kk) hbV))
      (entriesMem_smul (hγA kk) hbV)
    rw [← e1, vectorSpectralNorm_smul_of_entriesMem S hW hT hu0 hNV, snorm_mono_zero_eq_gauss S hW hT hUk,
      vectorSpectralNorm_smul_of_entriesMem S hW hT (hγA kk) hbV, snorm_mono_zero_eq_gauss S hW hT (hγ kk)] at h2
    have hmain : S.gauss u * vectorSpectralNorm S N ≤
        S.gauss u * (almostInvariantConst M R (k + 1) * ε * S.gauss d) := by
      refine h2.trans (max_le ?_ ?_)
      · refine ih'.trans ?_
        calc almostInvariantConst M R k * (M * ε) * (S.gauss u * S.gauss d)
            = S.gauss u * ((almostInvariantConst M R k * M) * ε * S.gauss d) := by ring
          _ ≤ S.gauss u * (almostInvariantConst M R (k + 1) * ε * S.gauss d) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hε) hgd.le) hgu.le
      · calc S.gauss (γ kk) * vectorSpectralNorm S b ≤ R * S.gauss u * ε * S.gauss d := htopγ
          _ = S.gauss u * (R * ε * S.gauss d) := by ring
          _ ≤ S.gauss u * (almostInvariantConst M R (k + 1) * ε * S.gauss d) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hε) hgd.le) hgu.le
    exact le_of_mul_le_mul_left hmain hgu

end

end AbsoluteGrothendieck.UniformSenBounds.Core
