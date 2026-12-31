import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomialMean.Differentiability
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTestStrip
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGalois.AutomorphicHeckeAnalysis.Pt
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem lineFull : LineFull := by
  intro A hc R r hr k _ _ k' L K _ _ hS T gc hb
  have hM := (ArtinGalois.MeanValueTheory.mono_holds : ArtinGalois.MeanValueSeriesProperties.Mono) (places k) (A.pl k)
  have hnm : ∀ p : (base T).P, 1 ≤ nm p := fun p => le_trans (by norm_num) (hM.1 p).2.2.2
  have hbar : ∀ p : (base T).P, nm (bar p) = nm p := fun p => (hM.1 p).2.1
  have hsum : ∀ x > (1 : ℝ), Summable fun p : (base T).P => (nm p : ℝ) ^ (-x) := hM.2.2.1
  obtain ⟨Kb, hKb⟩ := (A.b41 k k' L K hS T gc hb).1 R
  have hstar := (A.b41 k k' L K hS T gc hb).2
  obtain ⟨n6, H6⟩ := A.l6 k k' L K hS T gc hb R
  refine ⟨max n6 R, fun n hn Tw hN c x σ θ κ B h0 hθ hσ hκ hB i m' π' hπ s hs => ?_⟩
  obtain ⟨O, H6'⟩ := H6 n (le_trans (le_max_left _ _) hn)
  obtain ⟨K1, H6''⟩ := H6' Tw hN σ
  have hrc : ∀ a, (base T).rank (c.2.1 a) ≤ r + 1 := fun a => by
    have := c.2.2
    calc (base T).rank (c.2.1 a) ≤ ∑ b, (base T).rank (c.2.1 b) :=
          Finset.single_le_sum (f := fun b => (base T).rank (c.2.1 b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      _ = r + 1 := this
  have hρ : ∑ a, (base T).rank (Fin.append (fun a => conjugateDualForm (π' a)) c.2.1 a) ≤ 2 * R := by
    have e : ∑ a, (base T).rank (Fin.append (fun a => conjugateDualForm (π' a)) c.2.1 a) =
        ∑ a, (base T).rank (π' a) + ∑ a, (base T).rank (c.2.1 a) := by
      rw [Fin.sum_univ_add]
      congr 1
      · exact Finset.sum_congr rfl fun a _ =>
          (congrArg (base T).rank (Fin.append_left _ _ a)).trans (hstar (π' a)).2.1
      · exact Finset.sum_congr rfl fun a _ => congrArg (base T).rank (Fin.append_right _ _ a)
    rw [e, c.2.2]; omega
  obtain ⟨g, hgM, hgB⟩ := H6'' i 1 le_rfl 1 (one_mem_lengthFiltration_automorphic T Tw n gc i) m' (m' + c.1) π' _ hπ hρ
  have hth : 0 < th R := by unfold th; positivity
  have hσ0 : 0 ≤ σ := h0.trans hσ
  have hκ0 : 0 ≤ κ := by linarith
  have hRn : R ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : ∀ p : (base T).P, (0 : ℝ) < nm p := fun p => by
    have := hnm p; exact_mod_cast (show 0 < nm p by omega)
  have hd : ∀ a p, ‖(W0 T Tw n gc).dat (c.2.1 a) p‖ ≤ Kb * (nm p : ℝ) ^ (-th R) := fun a p =>
    (off_le _ _ p).trans (hKb _ p ((hrc a).trans (Nat.succ_le_of_lt hr)))
  have hπa : ∀ a, (base T).rank (π' a) ≤ R := fun a =>
    le_trans (Finset.single_le_sum (f := fun b => (base T).rank (π' b)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)) hπ
  have hd' : ∀ a p, ‖(W0 T Tw n gc).dat (π' a) p‖ ≤ Kb * (nm p : ℝ) ^ (-th R) := fun a p =>
    (off_le _ _ p).trans (hKb _ p (hπa a))
  have hds : ∀ a p, ‖(W0 T Tw n gc).dat (conjugateDualForm (π' a)) p‖ ≤ Kb * (nm p : ℝ) ^ (-th R) := fun a p =>
    (off_le _ _ p).trans (hKb _ p (by rw [(hstar (π' a)).2.1]; exact hπa a))
  have hJ : ∀ p, ‖ShiftedDualDifferenceSum T Tw n gc π' s p‖ ≤ (2 * m' * Kb) * (nm p : ℝ) ^ (σ + θ - th R) := by
    intro p
    have hterm : ∀ a, ‖(W0 T Tw n gc).dat (conjugateDualForm (π' a)) p * (nm p : ℂ) ^ (-(-s a)) -
        (W0 T Tw n gc).dat (π' a) p * (nm p : ℂ) ^ (-(s a))‖ ≤ 2 * Kb * (nm p : ℝ) ^ (σ + θ - th R) := by
      intro a
      have hre := abs_le.1 (hs a)
      have e1 : ‖(nm p : ℂ) ^ (-(-s a))‖ ≤ (nm p : ℝ) ^ (σ + θ) := by
        have := norm_primeNorm_cpow_neg_le p (hnm p) (x := -(σ + θ)) (z := -s a) (by simp only [neg_re]; linarith [hre.2])
        rwa [neg_neg (σ + θ)] at this
      have e2 : ‖(nm p : ℂ) ^ (-(s a))‖ ≤ (nm p : ℝ) ^ (σ + θ) := by
        have := norm_primeNorm_cpow_neg_le p (hnm p) (x := -(σ + θ)) (z := s a) (by linarith [hre.1])
        rwa [neg_neg (σ + θ)] at this
      have hc : (nm p : ℝ) ^ (σ + θ - th R) = (nm p : ℝ) ^ (-th R) * (nm p : ℝ) ^ (σ + θ) := by
        rw [← Real.rpow_add (hn0 p)]; ring_nf
      have b1 := hds a p
      have b2 := hd' a p
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, hc]
      calc _ ≤ (Kb * (nm p : ℝ) ^ (-th R)) * (nm p : ℝ) ^ (σ + θ) + (Kb * (nm p : ℝ) ^ (-th R)) * (nm p : ℝ) ^ (σ + θ) :=
            add_le_add (mul_le_mul b1 e1 (norm_nonneg _) ((norm_nonneg _).trans b1))
              (mul_le_mul b2 e2 (norm_nonneg _) ((norm_nonneg _).trans b2))
        _ = _ := by ring
    simp only [ShiftedDualDifferenceSum, Finset.sum_apply, Pi.sub_apply, sh]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => hterm a).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨C0, hC0⟩ := G0_bd (α := Form k) c.2.1 x hκ0 hB
  have hSG := IsSeparatelyHolomorphicOnStrip.of_diff (a := κ) (b := B) (Set.subset_univ _) (G0_diff (α := Form k) c.2.1 x).differentiableOn
  have hrk : ∀ a, (base T).rank (c.2.1 a) < Tw.N := fun a => by
    rw [hN]; have := hrc a; omega
  obtain ⟨hSE, CE, hCE⟩ := eps_part T gc hb A Tw n hN i c.2.1 hrk hκ0 hB
  have hs1 : Summable fun p : (base T).P => (nm p : ℝ) ^ (-th R - κ) :=
    (hsum (th R + κ) (by linarith)).congr fun p => by congr 1; ring
  have hs2 : Summable fun p : (base T).P => (nm p : ℝ) ^ ((-th R - κ) + (-th R - κ)) :=
    (hsum (2 * (th R + κ)) (by linarith)).congr fun p => by congr 1; ring
  have hs3 : Summable fun p : (base T).P => (nm p : ℝ) ^ (-th R - κ + (σ + θ - th R)) :=
    (hsum (2 * th R + κ - σ - θ) (by linarith)).congr fun p => by congr 1; ring
  obtain ⟨hSA, CA, hCA⟩ := Apart (fun a => (W0 T Tw n gc).dat (c.2.1 a)) 1 (Bb := B) hnm hbar hd hs1 hs2
  obtain ⟨hSD, CD, hCD⟩ := pairFactor_shiftSum_holomorphic_bounded (fun a => (W0 T Tw n gc).dat (c.2.1 a)) (ShiftedDualDifferenceSum T Tw n gc π' s) (Bb := B)
    hnm hbar hd hJ hs3
  have hex : ∃ G, IsMean (W0 T Tw n gc) (th R) i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) c.2.1) G := ⟨g, hgM⟩
  have hz2 : ∀ u ∈ strip c.1 κ B, ∀ j, -σ - θ ≤ ((s, (Fin.append (-s) u : Fin (m' + c.1) → ℂ)).2 j).re := by
    intro u hu j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left, Pi.neg_apply, neg_re]; linarith [(abs_le.1 (hs j)).2]
    · simp only [Fin.append_right]; linarith [(hu j).1]
  have hReg : ∀ u ∈ strip c.1 κ B, Reg (th R) σ (s, (Fin.append (-s) u : Fin (m' + c.1) → ℂ)) := fun u hu =>
    ⟨fun j => lt_of_le_of_lt (hs j) (by linarith), fun j => lt_of_lt_of_le (by linarith) (hz2 u hu j)⟩
  have hMGeq : ∀ u ∈ strip c.1 κ B, ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) c.2.1)
      (s, Fin.append (-s) u) = g (s, Fin.append (-s) u) := fun u hu => by
    unfold ContinuedDifferenceMean
    split_ifs with h
    · exact mean_uniq (W0 T Tw n gc) hth i 1 π' _ h.choose_spec hgM _ hσ0 hθ hs (hz2 u hu)
    · exact absurd hex h
  have hSM : IsSeparatelyHolomorphicOnStrip κ B (fun u => ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) c.2.1)
      (s, Fin.append (-s) u)) :=
    IsSeparatelyHolomorphicOnStrip.congr' (Ψ := fun u => g (s, Fin.append (-s) u))
      (IsSeparatelyHolomorphicOnStrip.of_diff (subset_refl _) (hgM.1.comp (app_diff s).differentiableOn fun u hu => ⟨σ, hσ0, hReg u hu⟩))
      fun u hu => (hMGeq u hu).symm
  have hCM : ∀ u ∈ strip c.1 κ B, ‖ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) c.2.1)
      (s, Fin.append (-s) u)‖ ≤ K1 * 1 ^ (σ + O) * (W0 T Tw n gc).integralLpNorm 2 1 := fun u hu => by
    rw [hMGeq u hu]; exact hgB σ _ hσ0 le_rfl (hReg u hu)
  have hSH : IsSeparatelyHolomorphicOnStrip κ B (fun u => TestMeanIntegrand T Tw n gc R i c.2.1 x π' s u) := by
    unfold TestMeanIntegrand wt bd
    exact (((hSG.mul hSE).mul hSA).mul hSD).mul hSM
  have key := moveLine c.1 (fun u => TestMeanIntegrand T Tw n gc R i c.2.1 x π' s u) κ B
    (C0 * CE * CA * CD * (K1 * 1 ^ (σ + O) * (W0 T Tw n gc).integralLpNorm 2 1)) hB hSH.1 hSH.2 (fun u hu => by
      unfold TestMeanIntegrand wt bd
      exact (mle (mle (mle (mle (hC0 u hu) (hCE u hu)) (hCA u hu)) (hCD u hu)) (hCM u hu)).trans_eq (by ring))
  exact key

end ArtinGaloisProofs.MeanTestStrip
