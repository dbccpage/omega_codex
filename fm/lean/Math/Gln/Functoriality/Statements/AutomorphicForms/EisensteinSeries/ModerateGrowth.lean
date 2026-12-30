import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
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
namespace ModerateGrowthMemWeightedSpace
theorem le_iInf_pow {ι : Type} [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (r : ℕ) (hr : r ≠ 0)
    (A : ℝ) (hA : 0 ≤ A) (h : ∀ i, A ≤ f i ^ r) : A ≤ (⨅ i, f i) ^ r := by
  have h1 : A ^ ((r : ℝ)⁻¹) ≤ ⨅ i, f i := by
    refine le_ciInf fun i => ?_
    have h2 := Real.rpow_le_rpow hA (h i) (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (hf i) hr] at h2
  have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hA _) h1 r
  rwa [Real.rpow_inv_natCast_pow hA hr] at h3
end ModerateGrowthMemWeightedSpace
theorem moderateGrowth_mem_weighted_space : ModerateGrowthMemWeightedSpace := by
  intro hB _ K _ _ n c N
  obtain ⟨_, hmul, hrat, _, hTo, hSc, _, _, _, _, _, _, _, _, _, hH, _, ⟨C1, e, he, hLog⟩, _⟩ := hB K n
  obtain ⟨M, hM⟩ := exists_nat_ge (|c.re| * e)
  refine ⟨N + M + 1, fun φ hφ hinv descentField1 ⟨C, hC⟩ => ?_⟩
  set B : ℝ := (|C| + 1) * Real.exp (|c.re| * |C1|) with hBdef
  have hB0 : 0 < B := by positivity
  refine ⟨B, hφ, fun g => ?_⟩
  have hE : 0 < Real.exp (c.re * LogAbsDet g) := Real.exp_pos _
  have key : ∀ p : GL (Fin n) K × ℝ, ‖φ g‖ ≤ B * Real.exp (c.re * LogAbsDet g) * Hgt (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * g) ^ (N + M + 1) := by
    rintro ⟨γ, τ⟩
    show ‖φ g‖ ≤ B * Real.exp (c.re * LogAbsDet g) * Hgt (aSc τ * rationalToAdelicGL₄ K _ γ * g) ^ (N + M + 1)
    set x : G K n := aSc τ * rationalToAdelicGL₄ K _ γ * g with hx
    set D : ℝ := (dK K : ℝ) * n * τ with hD
    have hφx : φ x = exp (c * (dK K * n * τ)) * φ g := by
      rw [hx, mul_assoc, descentField1, hinv]
    have hre : (c * ((dK K : ℂ) * n * τ)).re = c.re * D := by
      have : ((dK K : ℂ) * n * τ) = ((D : ℝ) : ℂ) := by rw [hD]; push_cast; ring
      rw [this, Complex.re_mul_ofReal]
    have hnorm : ‖φ x‖ = Real.exp (c.re * D) * ‖φ g‖ := by
      rw [hφx, norm_mul, Complex.norm_exp, hre]
    have hLx : LogAbsDet x = D + LogAbsDet g := by
      rw [hx, hmul, hmul, hrat, hSc, hTo, hD]
      simp [Finset.sum_const, Finset.card_univ]
      ring
    have hH1 : 1 ≤ Hgt x := (hH x).1
    have hH0 : 0 < Hgt x := by linarith
    have hlog0 : 0 ≤ Real.log (Hgt x) := Real.log_nonneg hH1
    have hexp : Real.exp (-(c.re * LogAbsDet x)) ≤ Real.exp (|c.re| * |C1|) * Hgt x ^ M := by
      have h1 : -(c.re * LogAbsDet x) ≤ |c.re| * |C1| + M * Real.log (Hgt x) := by
        have a1 : -(c.re * LogAbsDet x) ≤ |c.re| * |LogAbsDet x| := by
          rw [← abs_mul]; exact neg_le_abs _ |>.trans le_rfl
        have a2 : |LogAbsDet x| ≤ |C1| + e * Real.log (Hgt x) :=
          (hLog x).trans (by gcongr; exact le_abs_self _)
        have a3 : |c.re| * |LogAbsDet x| ≤ |c.re| * (|C1| + e * Real.log (Hgt x)) := by gcongr
        have a4 : |c.re| * e * Real.log (Hgt x) ≤ M * Real.log (Hgt x) := by gcongr
        nlinarith
      calc Real.exp (-(c.re * LogAbsDet x)) ≤ Real.exp (|c.re| * |C1| + M * Real.log (Hgt x)) := Real.exp_le_exp.2 h1
        _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hH0]
    have hg : ‖φ g‖ = Real.exp (c.re * LogAbsDet g) * Real.exp (-(c.re * LogAbsDet x)) * ‖φ x‖ := by
      rw [hnorm, hLx, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have : c.re * LogAbsDet g + -(c.re * (D + LogAbsDet g)) + c.re * D = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hφb : ‖φ x‖ ≤ (|C| + 1) * Hgt x ^ N :=
      (hC x).trans (by gcongr; linarith [le_abs_self C])
    have hpow : Hgt x ^ M * Hgt x ^ N ≤ Hgt x ^ (N + M + 1) := by
      rw [← pow_add, add_comm M N]
      exact pow_le_pow_right₀ hH1 (Nat.le_succ _)
    calc ‖φ g‖ = Real.exp (c.re * LogAbsDet g) * Real.exp (-(c.re * LogAbsDet x)) * ‖φ x‖ := hg
      _ ≤ Real.exp (c.re * LogAbsDet g) * (Real.exp (|c.re| * |C1|) * Hgt x ^ M) * ((|C| + 1) * Hgt x ^ N) := by gcongr
      _ = B * Real.exp (c.re * LogAbsDet g) * (Hgt x ^ M * Hgt x ^ N) := by rw [hBdef]; ring
      _ ≤ _ := by gcongr
  have hBE : 0 < B * Real.exp (c.re * LogAbsDet g) := by positivity
  have hfin := ModerateGrowthMemWeightedSpace.le_iInf_pow (fun p : GL (Fin n) K × ℝ => Hgt (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * g))
    (fun p => by have := (hH (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * g)).1; show 0 ≤ Hgt _; linarith) (N + M + 1) (Nat.succ_ne_zero _)
    (‖φ g‖ / (B * Real.exp (c.re * LogAbsDet g))) (by positivity)
    (fun p => (div_le_iff₀' hBE).2 (key p))
  have hfin2 := (div_le_iff₀' hBE).1 hfin
  show ‖φ g‖ ≤ B * (Real.exp (c.re * LogAbsDet g) * omg g ^ (N + M + 1))
  rw [← mul_assoc]
  exact hfin2
end IsobaricSumTheory
end
