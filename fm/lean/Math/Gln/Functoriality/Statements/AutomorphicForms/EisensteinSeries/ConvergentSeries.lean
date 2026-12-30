import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace EisensteinLargeParameter
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}

omit [NumberField K] in
theorem out_mem_iff (q : Cos K m) : q.out ∈ RationalParabolic₂ K m ↔ q = Quotient.mk _ (1 : GL (Fin (∑ i, m i)) K) := by
  conv_rhs => rw [← Quotient.out_eq q]
  rw [Quotient.eq, QuotientGroup.rightRel_apply]
  simp

theorem sum_hf (hB : Bas) (hLev : Lev) (hm : ∀ i, 0 < m i) (Hf : G K (∑ i, m i) → Fin r → ℝ) (hH : IsIwasawaLogHeight m Hf)
    (h : G K (∑ i, m i)) : ∑ i, Hf h i = LogAbsDet h := by
  obtain ⟨-, -, -, -, -, l6, -, -, l9, -⟩ := hLev hB K r m hm
  obtain ⟨-, b2, -, b4, -⟩ := hB K (∑ i, m i)
  obtain ⟨p, y, k, hk, hp, rfl⟩ := l9 h
  rw [hH.2 p y k hk hp, b2, b4 k hk, (l6 p y hp).2.1, add_zero]

theorem logAbsDet_blockSplitTorusElement (hB : Bas) (hLev : Lev) (hm : ∀ i, 0 < m i) (τ : Fin r → ℝ) :
    LogAbsDet (blockSplitTorusElement m τ : G K (∑ i, m i)) = ∑ i, (dK K : ℝ) * m i * τ i := by
  obtain ⟨l1, -, -, -, -, l6, -, -, -, -, l11, -⟩ := hLev hB K r m hm
  rw [l11, (l6 _ _ (l1 _)).2.1]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨-, -, -, -, b5, b6, -⟩ := hB K (m i)
  rw [b6, b5]
  simp [mul_assoc]

theorem sec_bd (hB : Bas) (hLev : Lev) (hm : ∀ i, 0 < m i) (Hf : G K (∑ i, m i) → Fin r → ℝ) (hH : IsIwasawaLogHeight m Hf)
    {d : ℕ} {sec : ℂ → Vec d →ₗ[ℂ] Fa K (∑ i, m i)} {c : ℂ} {x : Fin r → ℝ} (hS : SecD m sec c x) (t : ℂ) (w : Vec d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, ‖sec t w h‖ ≤ C * Real.exp (∑ i, (x i + t.re * rho m i) * Hf h i) := by
  obtain ⟨-, -, -, -, -, -, -, -, l9, -⟩ := hLev hB K r m hm
  obtain ⟨C, hC⟩ := hS.bd w
  refine ⟨max C 0, le_max_right _ _, fun h => ?_⟩
  obtain ⟨p, y, k, hk, hp, rfl⟩ := l9 h
  rw [hH.2 p y k hk hp]
  exact (hC t p y k hk hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end EisensteinLargeParameter
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace EisensteinLargeParameter
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}

theorem vanish (hB : Bas) (hLev : Lev) (hTl2 : BottomBlockCauchyBinet) (hTl3 : RhoSumGap) (hm : ∀ i, 0 < m i)
    (Hf : G K (∑ i, m i) → Fin r → ℝ) (hH : IsIwasawaLogHeight m Hf)
    {d : ℕ} {sec : ℂ → Vec d →ₗ[ℂ] Fa K (∑ i, m i)} {c : ℂ} {x : Fin r → ℝ} (hS : SecD m sec c x)
    (t : ℂ) (w : Vec d) (a : ℝ) (σ : Fin r → ℝ) (hσ : ∀ i, 1 ≤ σ i)
    (hsplit : ∀ h : Fin r → ℝ, ∑ i, (x i + t.re * rho m i) * h i = a * ∑ i, h i - ∑ i, σ i * tail h i)
    (hsum : Summable fun q : Cos K m => Real.exp (-∑ i, σ i * tail (Hf (rationalToAdelicGL₄ K _ q.out)) i))
    (hw : eis m (sec t w) = 0) (g : G K (∑ i, m i)) : sec t w g = 0 := by
  obtain ⟨C, hC0, hC⟩ := sec_bd hB hLev hm Hf hH hS t w
  obtain ⟨C₂, hC₂⟩ := hTl2 hB hLev K r m hm Hf hH g
  choose χ hχn hχ using fun τ : ℝ => hS.cenP t (fun j => τ * rho m j)
  have hχ0 : ∀ τ, χ τ ≠ 0 := fun τ h => by
    have := hχn τ
    rw [h, norm_zero] at this
    exact (Real.exp_pos _).ne' this.symm
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Cos K m → ℂ,
      F = fun τ q => sec t w (rationalToAdelicGL₄ K _ q.out * (blockSplitTorusElement m (fun j => τ * rho m j) * g)) / χ τ := ⟨_, rfl⟩
  obtain ⟨DD, hDD⟩ : ∃ DD : ℝ → Cos K m → ℝ, DD = fun τ q => ∑ i, σ i *
      (tail (Hf (rationalToAdelicGL₄ K _ q.out * blockSplitTorusElement m (fun j => τ * rho m j) * g)) i -
        tail (fun j => (dK K : ℝ) * m j * (τ * rho m j)) i) := ⟨_, rfl⟩
  have hFb : ∀ τ q, ‖F τ q‖ ≤ C * Real.exp (a * LogAbsDet g) * Real.exp (-DD τ q) := by
    intro τ q
    obtain ⟨-, b2, b3, -⟩ := hB K (∑ i, m i)
    have e1 := hC (rationalToAdelicGL₄ K _ q.out * (blockSplitTorusElement m (fun j => τ * rho m j) * g))
    rw [hsplit, sum_hf hB hLev hm Hf hH, b2, b2, b3, logAbsDet_blockSplitTorusElement hB hLev hm] at e1
    have hn : ‖χ τ‖ = Real.exp (a * ∑ i, (dK K : ℝ) * m i * (τ * rho m i) -
        ∑ i, σ i * tail (fun j => (dK K : ℝ) * m j * (τ * rho m j)) i) := by
      rw [hχn τ, ← hsplit]
    rw [hF, hDD]
    simp only
    rw [norm_div, hn, div_le_iff₀ (Real.exp_pos _)]
    refine e1.trans (le_of_eq ?_)
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← mul_assoc (rationalToAdelicGL₄ K _ q.out)]
    congr 2
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hJacquet_iwahoriAverage_of_dominant : ∀ τ ≥ (0 : ℝ), ∀ q, ∑ i, σ i * tail (Hf (rationalToAdelicGL₄ K _ q.out)) i - C₂ * ∑ i, σ i ≤ DD τ q := by
    intro τ hτ q
    rw [hDD]
    simp only
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hC₂ q.out i τ hτ
    have hs : 0 ≤ σ i := by linarith [hσ i]
    have h2 := mul_le_mul_of_nonneg_left (show tail (Hf (rationalToAdelicGL₄ K _ q.out)) i - C₂ ≤
      tail (Hf (rationalToAdelicGL₄ K _ q.out * blockSplitTorusElement m (fun j => τ * rho m j) * g)) i -
        tail (fun j => (dK K : ℝ) * m j * (τ * rho m j)) i by linarith) hs
    linarith
  have hlim : ∀ q, Tendsto (fun τ => F τ q) atTop
      (𝓝 (if q = Quotient.mk _ (1 : GL (Fin (∑ i, m i)) K) then sec t w g else 0)) := by
    intro q
    by_cases hq : q = Quotient.mk _ (1 : GL (Fin (∑ i, m i)) K)
    · rw [if_pos hq]
      refine tendsto_const_nhds.congr fun τ => ?_
      rw [hF]
      simp only
      rw [hS.ratP t w _ ((out_mem_iff q).2 hq), hχ τ w g, mul_div_cancel_left₀ _ (hχ0 τ)]
    · rw [if_neg hq]
      have hγ : q.out ∉ RationalParabolic₂ K m := fun h => hq ((out_mem_iff q).1 h)
      obtain ⟨i₀, hi₀⟩ := hTl3 hB hLev K r m hm Hf hH g q.out hγ
      have hpos : 0 < σ i₀ := by linarith [hσ i₀]
      have hD : Tendsto (fun τ => DD τ q) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop
          (∑ i ∈ Finset.univ.erase i₀, σ i * (tail (Hf (rationalToAdelicGL₄ K _ q.out)) i - C₂)) (hi₀.const_mul_atTop hpos))
        filter_upwards [eventually_ge_atTop 0] with τ hτ
        rw [hDD]
        simp only
        refine le_of_le_of_eq ?_ (Finset.add_sum_erase _ _ (Finset.mem_univ i₀))
        refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
        have h1 := hC₂ q.out i τ hτ
        have hs : 0 ≤ σ i := by linarith [hσ i]
        exact mul_le_mul_of_nonneg_left (by linarith) hs
      have h3 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hD).const_mul (C * Real.exp (a * LogAbsDet g)))
      rw [mul_zero] at h3
      exact squeeze_zero_norm (fun τ => hFb τ q) h3
  have hbd : ∀ᶠ τ in atTop, ∀ q, ‖F τ q‖ ≤ C * Real.exp (a * LogAbsDet g) * Real.exp (C₂ * ∑ i, σ i) *
      Real.exp (-∑ i, σ i * tail (Hf (rationalToAdelicGL₄ K _ q.out)) i) := by
    filter_upwards [eventually_ge_atTop 0] with τ hτ q
    refine (hFb τ q).trans ?_
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (show -DD τ q ≤
      C₂ * ∑ i, σ i + -∑ i, σ i * tail (Hf (rationalToAdelicGL₄ K _ q.out)) i by linarith [hJacquet_iwahoriAverage_of_dominant τ hτ q]))
      (mul_nonneg hC0 (Real.exp_pos _).le)) ?_
    rw [Real.exp_add]
    ring
  have hT := tendsto_tsum_of_dominated_convergence (hsum.mul_left _) hlim hbd
  have h0 : ∀ τ, ∑' q, F τ q = 0 := fun τ => by
    rw [hF]
    simp only
    rw [tsum_div_const]
    have := congrFun hw (blockSplitTorusElement m (fun j => τ * rho m j) * g)
    simp only [eis, Pi.zero_apply] at this
    rw [this, zero_div]
  simp only [h0, tsum_ite_eq] at hT
  exact (tendsto_nhds_unique tendsto_const_nhds hT).symm

end EisensteinLargeParameter
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)

theorem eis2_main : EisensteinLargeParameterOfInputs := by
  intro hB hLev hHex hTl1 hEsum hTl2 hTl3 hMaj K _ _ r m hm d sec c x hS
  obtain ⟨Hf, hH⟩ := hHex hB hLev K r m hm
  obtain ⟨σ₀, -, hsum⟩ := hEsum hB hLev K r m hm Hf hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, l14⟩ := hLev hB K r m hm
  obtain ⟨t₁, -, hM⟩ := hMaj r (rho m) x (max σ₀ 1) l14
  refine ⟨t₁, fun t ht w hw => ?_⟩
  obtain ⟨B, hBd⟩ := hM (t.re + 1)
  obtain ⟨a, σ, -, hσ, hsplit⟩ := hBd t.re ht (by linarith)
  refine hS.inj t ?_
  rw [map_zero]
  funext g
  exact EisensteinLargeParameter.vanish hB hLev hTl2 hTl3 hm Hf hH hS t w a σ (fun i => (le_max_right _ _).trans (hσ i).1) hsplit
    (hsum σ fun i => (le_max_left _ _).trans (hσ i).1) hw g

end IsobaricSumTheory
end
end
