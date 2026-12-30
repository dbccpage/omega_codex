import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PowerSumStatement
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.PowerSumTerms
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.LocalLogarithmBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.InverseFactorHolomorphy
set_option autoImplicit false
open NumberField Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.i3

theorem roots_card {k : DworkFamily.St.Fld} [NumberField k] (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) :
    (ArtinGalois.PW.roots f w).card ≤ f.n := by
  unfold ArtinGalois.PW.roots
  split_ifs with h1 h2
  · exact le_of_eq h1.choose_spec.1
  · refine (Polynomial.card_roots' _).trans ?_
    rw [LinearMap.charpoly_natDegree]
    exact (Submodule.finrank_le _).trans (le_of_eq (by simp))
  · simp

theorem roots_le {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (hMSd : ArtinGalois.PW.MSd) {R : ℕ} (f : RamanujanSelberg.Form k)
    (hf : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f) (hfR : f.n ≤ R) (w : RamanujanSelberg.Pl k) (a : ℂ) (ha : a ∈ ArtinGalois.PW.roots f w) :
    ‖a‖ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ (1 / 2 - 1 / ((R : ℝ) ^ 2 + 1)) := by
  refine (hMSd k f hf w a ha).trans (Real.rpow_le_rpow_of_exponent_le ?_ ?_)
  · exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le
  · have : (f.n : ℝ) ≤ R := by exact_mod_cast hfR
    gcongr

theorem main (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hMSd : ArtinGalois.PW.MSd) : ArtinGalois.EulerProductComparison.I3 := by
  intro k _ _ a ε r hL R
  have hcR : (0 : ℝ) < (R : ℝ) ^ 2 + 1 := by positivity
  set c : ℝ := 1 / ((R : ℝ) ^ 2 + 1) with hc_def
  have hc : 0 < c := by positivity
  have hy1 : (2 : ℝ) ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hy0 : 0 < (2 : ℝ) ^ (-c) := by positivity
  set K : ℝ := -Real.log (1 - (2 : ℝ) ^ (-c)) with hK_def
  have hK : 0 ≤ K := by
    rw [hK_def, neg_nonneg]; exact Real.log_nonpos (by linarith) (by linarith)
  set E : ℝ := Real.exp (((R * R : ℕ) : ℝ) * K) with hE_def
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  refine ⟨E * E, one_le_mul_of_one_le_of_one_le hE1 hE1, ?_⟩
  intro f g η hf hg hfR hgR hη Φ hΦ w b
  set N : ℕ := Ideal.absNorm w.asIdeal with hN_def
  have hN1 : 1 < N := NumberField.HeightOneSpectrum.one_lt_absNorm w
  have hN2 : 2 ≤ N := hN1
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1.le
  set S : Multiset ℂ := (ArtinGalois.PW.roots f w).bind fun a => (ArtinGalois.PW.roots g w).map fun b' => a * conj b' with hS_def
  have hS : ∀ κ ∈ S, ‖κ‖ ≤ (N : ℝ) ^ (1 - 2 * c) := by
    intro κ hκ
    obtain ⟨a', ha', hκ'⟩ := Multiset.mem_bind.1 hκ
    obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.1 hκ'
    rw [norm_mul, Complex.norm_conj]
    have e : (N : ℝ) ^ (1 - 2 * c) = (N : ℝ) ^ (1 / 2 - c) * (N : ℝ) ^ (1 / 2 - c) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    rw [e]
    exact mul_le_mul (roots_le hMSd f hf hfR w a' ha') (roots_le hMSd g hg hgR w b' hb') (norm_nonneg _)
      (by positivity)
  have hScard : S.card ≤ R * R := by
    have hc2 : S.card = (ArtinGalois.PW.roots f w).card * (ArtinGalois.PW.roots g w).card := by
      rw [hS_def, Multiset.card_bind]; simp [Multiset.map_const']
    rw [hc2]
    exact Nat.mul_le_mul (roots_card f w) (roots_card g w) |>.trans (Nat.mul_le_mul hfR hgR)
  obtain ⟨hGd, hηn⟩ := ArtinGaloisProofs.a12_ht.rankinSelberg_gd_and_rank_le hT hL hf.1 hg.1 hfR hgR hη
  have hG := hGd w (Φ w) (hΦ w)
  have hηR : η.n ≤ R * R := hηn ⟨w⟩
  set e : ℂ → ℂ := fun z => if b then Complex.exp (LocalFactorLog S N z) else 1 with he_def
  have he_diff : DifferentiableOn ℂ e {z | -2 * c < z.re} := by
    rw [he_def]; split_ifs
    · exact (differentiableOn_Lg S hN1 hS).cexp
    · exact differentiableOn_const 1
  have he_bd : ∀ z : ℂ, -c ≤ z.re → e z ≠ 0 ∧ ‖e z‖ ≤ E ∧ ‖e z‖⁻¹ ≤ E := by
    intro z hz
    rw [he_def]; split_ifs
    · obtain ⟨h1, h2⟩ := norm_exp_Lg_bounds S hN2 hc hS hz
      have hm : (S.card : ℝ) * K ≤ ((R * R : ℕ) : ℝ) * K := mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hK
      exact ⟨Complex.exp_ne_zero _, h1.trans (Real.exp_le_exp.2 hm), h2.trans (Real.exp_le_exp.2 hm)⟩
    · simp only [norm_one, inv_one]; exact ⟨one_ne_zero, hE1, hE1⟩
  have hL_bd : ∀ z : ℂ, -c ≤ z.re → (η.fin w).WeilDeligneLFactorInv (Φ w) (1 + z) ≠ 0 ∧
      ‖(η.fin w).WeilDeligneLFactorInv (Φ w) (1 + z)‖ ≤ E ∧ ‖(η.fin w).WeilDeligneLFactorInv (Φ w) (1 + z)‖⁻¹ ≤ E := by
    intro z hz
    have hq : ((LocalCorrespondence.lf w).q : ℝ) ^ ((1 - 2 / ((R : ℝ) ^ 2 + 1)) - (1 + z).re) ≤ (2 : ℝ) ^ (-c) := by
      have h2 : (2 : ℝ) ≤ ((LocalCorrespondence.lf w).q : ℝ) := by exact_mod_cast hN2
      have ex : (1 - 2 / ((R : ℝ) ^ 2 + 1)) - (1 + z).re = -2 * c - z.re := by
        rw [Complex.add_re, Complex.one_re, hc_def]; ring
      rw [ex]
      calc ((LocalCorrespondence.lf w).q : ℝ) ^ (-2 * c - z.re) ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (-c) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (-c) := Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
    obtain ⟨l1, l2⟩ := norm_Linv_bounds hG (1 + z) hq hy1
    have hm : (η.n : ℝ) * K ≤ ((R * R : ℕ) : ℝ) * K := mul_le_mul_of_nonneg_right (by exact_mod_cast hηR) hK
    have hpos : 0 < ‖(η.fin w).WeilDeligneLFactorInv (Φ w) (1 + z)‖ := lt_of_lt_of_le (Real.exp_pos _) l1
    refine ⟨norm_pos_iff.1 hpos, l2.trans (Real.exp_le_exp.2 hm), ?_⟩
    rw [inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]
    exact (Real.exp_le_exp.2 (by linarith)).trans l1
  refine ⟨fun z => e z * (η.fin w).WeilDeligneLFactorInv (Φ w) (1 + z), ?_, ?_, ?_⟩
  · have hopen : IsOpen {z : ℂ | -2 * c < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd : DifferentiableOn ℂ (fun z => e z * (η.fin w).WeilDeligneLFactorInv (Φ w) (1 + z)) {z | -2 * c < z.re} :=
      he_diff.mul ((differentiable_Linv₂ _ _).comp ((differentiable_const 1).add differentiable_id)).differentiableOn
    refine (hd.analyticOnNhd hopen).mono fun z hz => ?_
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have : -1 / ((R : ℝ) ^ 2 + 1) = -c := by rw [hc_def]; ring
    linarith
  · intro z hz
    show e z * _ = _
    congr 1
    rw [he_def]
    split_ifs
    · have hsum := hasSum_pow_div_neg_log_multiset (S.map (· * (N : ℂ) ^ (-(1 + z)))) (fun x hx => by
        obtain ⟨κ, hκ, rfl⟩ := Multiset.mem_map.1 hx
        exact x_lt_one hN1 (hS κ hκ) (by linarith))
      have hLg : LocalFactorLog S N z = ((S.map (· * (N : ℂ) ^ (-(1 + z)))).map fun x => -Complex.log (1 - x)).sum := by
        rw [Multiset.map_map]; rfl
      have hfun : (fun m : ℕ+ => ArtinGalois.EulerProductComparison.tm f g z (w, m)) =
          fun m : ℕ+ => ((S.map (· * (N : ℂ) ^ (-(1 + z)))).map fun x => x ^ (m : ℕ) / (((m : ℕ) : ℂ))).sum := by
        funext m
        have := term_eq (ArtinGalois.PW.roots f w) (ArtinGalois.PW.roots g w) N (by omega) z m m.pos
        refine this.trans ?_
        congr 2
        rw [hS_def, Multiset.map_bind]
        congr 1
        funext a'
        rw [Multiset.map_map]
        rfl
      have hls : ArtinGalois.EulerProductComparison.ls f g w z = LocalFactorLog S N z := by
        unfold ArtinGalois.EulerProductComparison.ls
        rw [hfun, hsum.tsum_eq, hLg]
      rw [hls]
    · rfl
  · intro z hz
    have hz' : -c ≤ z.re := by
      have : -1 / ((R : ℝ) ^ 2 + 1) = -c := by rw [hc_def]; ring
      linarith
    obtain ⟨e1, e2, e3⟩ := he_bd z hz'
    obtain ⟨l1, l2, l3⟩ := hL_bd z hz'
    refine ⟨mul_ne_zero e1 l1, ?_, ?_⟩
    · rw [norm_mul]; exact mul_le_mul e2 l2 (norm_nonneg _) (by linarith)
    · rw [norm_mul, mul_inv]; exact mul_le_mul e3 l3 (by positivity) (by linarith)

end ArtinGaloisProofs.i3
