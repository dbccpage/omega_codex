import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.QuotientFormExpansion

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm Finset

theorem triangular_lower_bound_quotient : triangularLowerBoundQuotient := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hN K c hc k
  refine ⟨((max (max K 0) 0 / c + 1) ^ k)⁻¹, by positivity, ?_⟩
  intro L Y n hT q Φ b cc d e γ0 γ hb hcc hao hL hΦmem hd hΦ hccb hD g hg δ hδ hδ0
  have hK := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S hN ⊤ isClosed_univ le_top n hT
  have hedef : S.mono 0 (MvPowerSeries.C γ0) - S.mono 0 (MvPowerSeries.C γ) =
      S.mono 0 (MvPowerSeries.C (γ0 - γ)) := (AbsoluteGrothendieck.SenOperatorRankOne.ConnectionEigenvectors.mono_C_sub γ0 γ).symm
  have hdA : ∀ f ∈ S.A n ⊤, Y.dA n f ∈ S.A n ⊤ := fun f hf => AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.dA_mem_A (Y := Y) n n hf
  have hdm : ∀ x y : S.Ainf, Y.dA n (x * y) = Y.dA n x * y + x * Y.dA n y :=
    fun x y => AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.dA_mul_leibniz (Y := Y) n x y
  have he0 : S.mono 0 (MvPowerSeries.C γ0) ∈ S.A n ⊤ := AbsoluteGrothendieck.SenOperatorRankOne.ConnectionEigenvectors.mono_C_mem n γ0
  have he : S.mono 0 (MvPowerSeries.C γ) ∈ S.A n ⊤ := AbsoluteGrothendieck.SenOperatorRankOne.ConnectionEigenvectors.mono_C_mem n γ
  have he' := sub_mem he0 he
  have he'' : S.mono 0 (MvPowerSeries.C (γ0 - γ)) ∈ S.A n ⊤ :=
    AbsoluteGrothendieck.SenOperatorRankOne.ConnectionEigenvectors.mono_C_mem n (γ0 - γ)
  have hdmem : ∀ j, d j ∈ S.A n ⊤ := fun j => (hd j).1
  have hemem : ∀ j, e j ∈ S.A n ⊤ := fun j => (hd j).2.2.1
  have hpos : ∀ x ∈ S.A n ⊤, x ≠ 0 → 0 < S.snorm x := fun x hx h0 =>
    lt_of_le_of_ne (snorm_nonneg S x) (fun h => h0 (hK.2.2 _ hx h.symm))
  have hDmem : ∀ l, d l * e l ∈ S.A n ⊤ := fun l => mul_mem (hdmem l) (hemem l)
  have hPmem : (∏ l, d l * e l) ∈ S.A n ⊤ := prod_mem fun l _ => hDmem l
  have hPjmem : ∀ j, (∏ l ∈ univ.erase j, d l * e l) ∈ S.A n ⊤ := fun j =>
    prod_mem fun l _ => hDmem l
  have hprod : ∀ s : Finset (Fin k), 0 < S.snorm (∏ l ∈ s, d l * e l) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, snorm_one S L]
      exact one_pos
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, hK.1 _ (hDmem a) _ (prod_mem fun l _ => hDmem l),
        hK.1 _ (hdmem a) _ (hemem a)]
      exact mul_pos (mul_pos (hpos _ (hdmem a) (hd a).2.1) (hpos _ (hemem a) (hd a).2.2.2)) ih
  have hsP : 0 < S.snorm (∏ l, d l * e l) := hprod univ
  have hsδ : 0 < S.snorm δ := hpos δ hδ hδ0
  have hPsplit : ∀ j, S.snorm (∏ l, d l * e l) =
      S.snorm (d j) * S.snorm (e j) * S.snorm (∏ l ∈ univ.erase j, d l * e l) := by
    intro j
    rw [(Finset.mul_prod_erase univ (fun l => d l * e l) (Finset.mem_univ j)).symm,
      hK.1 _ (hDmem j) _ (hPjmem j), hK.1 _ (hdmem j) _ (hemem j)]
  have hu : Φ (∑ j, g j • b j) = ∑ j, (Y.dA n (g j) • b j + g j • Φ (b j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hL (g j) (hg j) j
  have hΦu : ∀ x, Φ (∑ j, g j • b j) x ∈ S.A n ⊤ := by
    intro x
    rw [hu]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_mem fun j _ => add_mem (mul_mem (hdA _ (hg j)) (hb j x))
      (mul_mem (hg j) (hΦmem j x))
  have huu : ∀ x, (∑ j, g j • b j) x ∈ S.A n ⊤ := by
    intro x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_mem fun j _ => mul_mem (hg j) (hb j x)
  have hVmem : ∀ x, (δ • (Φ (∑ j, g j • b j) - S.mono 0 (MvPowerSeries.C γ) • ∑ j, g j • b j) -
      Y.dA n δ • ∑ j, g j • b j) x ∈ S.A n ⊤ := by
    intro x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact sub_mem (mul_mem hδ (sub_mem (hΦu x) (mul_mem he (huu x))))
      (mul_mem (hdA _ hδ) (huu x))
  have hM0 : 0 ≤ vectorSpectralNorm S (δ • (Φ (∑ j, g j • b j) -
      S.mono 0 (MvPowerSeries.C γ) • ∑ j, g j • b j) - Y.dA n δ • ∑ j, g j • b j) :=
    Real.iSup_nonneg fun i => snorm_nonneg S _
  have hnb : ∀ j, 0 ≤ vectorSpectralNorm S (b j) := fun j => Real.iSup_nonneg fun i => snorm_nonneg S _
  have hle : ∀ {m : ℕ} (v : Fin m → S.Ainf) (x : Fin m), S.snorm (v x) ≤ vectorSpectralNorm S v :=
    fun v x => le_ciSup (f := fun i => S.snorm (v i)) (Finite.bddAbove_range _) x
  have hPV : vectorSpectralNorm S ((∏ l, d l * e l) • (δ • (Φ (∑ j, g j • b j) -
        S.mono 0 (MvPowerSeries.C γ) • ∑ j, g j • b j) - Y.dA n δ • ∑ j, g j • b j)) ≤
      S.snorm (∏ l, d l * e l) * vectorSpectralNorm S (δ • (Φ (∑ j, g j • b j) -
        S.mono 0 (MvPowerSeries.C γ) • ∑ j, g j • b j) - Y.dA n δ • ∑ j, g j • b j) := by
    refine Real.iSup_le (fun x => ?_) (mul_nonneg hsP.le hM0)
    rw [Pi.smul_apply, smul_eq_mul, hK.1 _ hPmem _ (hVmem x)]
    exact mul_le_mul_of_nonneg_left (hle _ x) hsP.le
  have hexp := quotient_form_eq_sum_quotientFormCoeff Φ (Y.dA n) hdm b cc d e (S.mono 0 (MvPowerSeries.C γ0))
    (S.mono 0 (MvPowerSeries.C γ)) δ g (fun j => hL (g j) (hg j) j) hΦ
  have hXmem : ∀ i, Y.dA n (g i * d i) * δ - g i * d i * Y.dA n δ +
      (S.mono 0 (MvPowerSeries.C γ0) - S.mono 0 (MvPowerSeries.C γ)) * (g i * d i * δ) ∈
        S.A n ⊤ := fun i =>
    add_mem (sub_mem (mul_mem (hdA _ (mul_mem (hg i) (hdmem i))) hδ)
      (mul_mem (mul_mem (hg i) (hdmem i)) (hdA _ hδ)))
      (mul_mem he' (mul_mem (mul_mem (hg i) (hdmem i)) hδ))
  have hDpmem : ∀ i, (∏ l ∈ univ.erase i, d l * e l) * e i *
      (Y.dA n (g i * d i) * δ - g i * d i * Y.dA n δ +
        (S.mono 0 (MvPowerSeries.C γ0) - S.mono 0 (MvPowerSeries.C γ)) * (g i * d i * δ)) ∈
        S.A n ⊤ := fun i => mul_mem (mul_mem (hPjmem i) (hemem i)) (hXmem i)
  have heemem : ∀ j i, (∏ l ∈ univ.erase j, d l * e l) * (δ * cc j i) ∈ S.A n ⊤ := fun j i =>
    mul_mem (hPjmem j) (mul_mem hδ (hcc j i))
  have hhmem : ∀ i, quotientFormCoeff (Y.dA n) (S.mono 0 (MvPowerSeries.C γ0) -
      S.mono 0 (MvPowerSeries.C γ)) g d e cc δ i ∈ S.A n ⊤ := fun i =>
    add_mem (hDpmem i) (sum_mem fun j _ => mul_mem (hg j) (heemem j i))
  have hh : ∀ i, S.snorm (quotientFormCoeff (Y.dA n) (S.mono 0 (MvPowerSeries.C γ0) -
      S.mono 0 (MvPowerSeries.C γ)) g d e cc δ i) * vectorSpectralNorm S (b i) ≤
      max K 0 * (S.snorm (∏ l, d l * e l) * vectorSpectralNorm S (δ • (Φ (∑ j, g j • b j) -
        S.mono 0 (MvPowerSeries.C γ) • ∑ j, g j • b j) - Y.dA n δ • ∑ j, g j • b j)) := by
    intro i
    have h1 := hao _ hhmem i
    rw [← hexp] at h1
    refine h1.trans ?_
    calc K * _ ≤ max K 0 * _ := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.iSup_nonneg fun i => snorm_nonneg S _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hPV (le_max_right _ _)
  have heeb : ∀ j i, i < j →
      S.snorm ((∏ l ∈ univ.erase j, d l * e l) * (δ * cc j i)) * vectorSpectralNorm S (b i) ≤
        max K 0 * ((S.snorm (∏ l, d l * e l) * S.snorm δ) * vectorSpectralNorm S (b j)) := by
    intro j i hij
    rw [hK.1 _ (hPjmem j) _ (mul_mem hδ (hcc j i)), hK.1 _ hδ _ (hcc j i), hPsplit j]
    have h1 := (hccb j i hij).trans (mul_le_mul_of_nonneg_right (le_max_left K 0)
      (mul_nonneg (mul_nonneg (snorm_nonneg S (e j)) (snorm_nonneg S (d j)))
        (hnb j)))
    have h0 : 0 ≤ S.snorm (∏ l ∈ univ.erase j, d l * e l) * S.snorm δ :=
      mul_nonneg (snorm_nonneg S _) hsδ.le
    calc S.snorm (∏ l ∈ univ.erase j, d l * e l) * (S.snorm δ * S.snorm (cc j i)) *
          vectorSpectralNorm S (b i)
        = (S.snorm (∏ l ∈ univ.erase j, d l * e l) * S.snorm δ) *
            (S.snorm (cc j i) * vectorSpectralNorm S (b i)) := by ring
      _ ≤ (S.snorm (∏ l ∈ univ.erase j, d l * e l) * S.snorm δ) *
            (max K 0 * (S.snorm (e j) * S.snorm (d j) * vectorSpectralNorm S (b j))) :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring
  have hD' : ∀ i, c * (S.snorm (∏ l, d l * e l) * S.snorm δ) * S.snorm (g i) ≤
      S.snorm ((∏ l ∈ univ.erase i, d l * e l) * e i *
        (Y.dA n (g i * d i) * δ - g i * d i * Y.dA n δ +
          (S.mono 0 (MvPowerSeries.C γ0) - S.mono 0 (MvPowerSeries.C γ)) * (g i * d i * δ))) := by
    intro i
    rw [hK.1 _ (mul_mem (hPjmem i) (hemem i)) _ (hXmem i), hK.1 _ (hPjmem i) _ (hemem i),
      hPsplit i, hedef]
    have h := hD _ (mul_mem (hg i) (hdmem i)) δ hδ hδ0
    rw [hK.1 _ (hg i) _ (hdmem i)] at h
    have h0 : 0 ≤ S.snorm (∏ l ∈ univ.erase i, d l * e l) * S.snorm (e i) :=
      mul_nonneg (snorm_nonneg S _) (snorm_nonneg S _)
    calc c * (S.snorm (d i) * S.snorm (e i) * S.snorm (∏ l ∈ univ.erase i, d l * e l) *
          S.snorm δ) * S.snorm (g i)
        = (S.snorm (∏ l ∈ univ.erase i, d l * e l) * S.snorm (e i)) *
            (c * (S.snorm (g i) * S.snorm (d i) * S.snorm δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h h0
  set M := vectorSpectralNorm S (δ • (Φ (∑ j, g j • b j) -
      S.mono 0 (MvPowerSeries.C γ) • ∑ j, g j • b j) - Y.dA n δ • ∑ j, g j • b j) with hMdef
  have hsM : S.snorm (∏ l, d l * e l) * S.snorm δ * (M / S.snorm δ) =
      S.snorm (∏ l, d l * e l) * M := by
    rw [mul_assoc, mul_div_cancel₀ _ hsδ.ne']
  have htri := weighted_downward_induction_bound hN (max K 0) c (M / S.snorm δ)
    (S.snorm (∏ l, d l * e l) * S.snorm δ) hc (div_nonneg hM0 hsδ.le)
    (mul_nonneg hsP.le hsδ.le) (fun j => vectorSpectralNorm S (b j)) hnb g
    (fun i => (∏ l ∈ univ.erase i, d l * e l) * e i *
      (Y.dA n (g i * d i) * δ - g i * d i * Y.dA n δ +
        (S.mono 0 (MvPowerSeries.C γ0) - S.mono 0 (MvPowerSeries.C γ)) * (g i * d i * δ)))
    (fun j i => (∏ l ∈ univ.erase j, d l * e l) * (δ * cc j i)) hg hDpmem heemem
    (fun i => by rw [hsM]; exact hh i) heeb hD'
  set a := max (max K 0) 0 / c + 1 with ha
  have ha1 : 1 ≤ a := by
    have : 0 ≤ max (max K 0) 0 / c := div_nonneg (le_max_right _ _) hc.le
    linarith
  have hBM : 0 ≤ a ^ k * M / S.snorm δ :=
    div_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hM0) hsδ.le
  have hgb : ∀ j, S.snorm (g j) * vectorSpectralNorm S (b j) ≤ a ^ k * M / S.snorm δ := by
    intro j
    have h1 := htri j
    rw [hsM] at h1
    have h3 : S.snorm (∏ l, d l * e l) * (S.snorm δ * (S.snorm (g j) * vectorSpectralNorm S (b j))) ≤
        S.snorm (∏ l, d l * e l) * (a ^ (k - j.val) * M) := by
      calc _ = S.snorm (∏ l, d l * e l) * S.snorm δ * (S.snorm (g j) * vectorSpectralNorm S (b j)) := by
            ring
        _ ≤ _ := h1
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_left h3 hsP
    have h4 : S.snorm δ * (S.snorm (g j) * vectorSpectralNorm S (b j)) ≤ a ^ k * M :=
      h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha1 (Nat.sub_le _ _)) hM0)
    rw [le_div_iff₀ hsδ]
    linarith
  have hu_le : vectorSpectralNorm S (∑ j, g j • b j) ≤ a ^ k * M / S.snorm δ := by
    refine Real.iSup_le (fun x => ?_) hBM
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine AbsoluteGrothendieck.MultivariableSenOperator.Leaf.multiplicativeFormalGroup_lemma7 (S := S) hN _ _ (fun j _ => mul_mem (hg j) (hb j x))
      hBM (fun j _ => ?_)
    calc S.snorm (g j * b j x) ≤ S.snorm (g j) * S.snorm (b j x) :=
          snorm_mul_le S (A_le_R0 S n (hg j)) (A_le_R0 S n (hb j x))
      _ ≤ S.snorm (g j) * vectorSpectralNorm S (b j) :=
          mul_le_mul_of_nonneg_left (hle _ x) (snorm_nonneg S _)
      _ ≤ a ^ k * M / S.snorm δ := hgb j
  rw [inv_mul_le_iff₀ (pow_pos (by linarith) k), ← le_div_iff₀ hsδ]
  exact hu_le

end AbsoluteGrothendieck.UniformSenBounds.Core
