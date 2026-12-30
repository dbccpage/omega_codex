import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.GaugeLastFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaLargeDeterminant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant GeneralLinearForms.Proofs₂.TestFunctionGauge

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def AA [AdeleTopologyProperties k] (φ : AdelicBoundedContinuous k n) (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (g : G k n) : ℂ :=
  co 1 0 φ g * (if cut M (lastRow₄ g) then (F (pinf ∘ lastRow₄ g) : ℂ) else 0)

theorem majorant_le_majorant_natCast_mul (hb : AdeleComponentProperties k) (N N₀ : ℕ) (hN₀ : N₀ ≠ 0) (M : (Ad k)ˣ) (a : Ad k) :
    gz N M a ≤ gz N (natCastIdele k N₀ hN₀ * M) a := by
  by_cases h : IsIntegralAdele₂ (M.val * a)
  · have h' : IsIntegralAdele₂ ((natCastIdele k N₀ hN₀ * M).val * a) := by
      rw [Units.val_mul, natCastIdele_val, mul_assoc]; exact isIntegralAdele_mul (integralAdele_natCast₂ hb N₀) h
    unfold gz; rw [if_pos h, if_pos h']
  · have : gz N M a = 0 := by unfold gz; rw [if_neg h]
    rw [this]; exact decayWeight_nonneg₃ _ _ _

theorem prod_split (hn : 0 < n) (f : Fin n → ℝ) :
    ∏ i : Fin n with 0 ≤ i.val ∧ i.val < n, f i =
      (∏ i : Fin n with 0 ≤ i.val ∧ i.val + 1 < n, f i) * f ⟨n - 1, by omega⟩ := by
  have : (Finset.univ.filter fun i : Fin n => 0 ≤ i.val ∧ i.val < n) =
      insert (⟨n - 1, by omega⟩ : Fin n) (Finset.univ.filter fun i : Fin n => 0 ≤ i.val ∧ i.val + 1 < n) := by
    ext i; simp [Fin.ext_iff]; omega
  rw [this, Finset.prod_insert (by simp; omega), mul_comm]

theorem ga [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hn : 0 < n) (φ : AdelicBoundedContinuous k n) (M M' : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (hM : IsIntegralAdele₂ M.val)
    (hM' : IsIntegralAdele₂ M'.val) (hF : IsBumpVanishingAtZero F) (N : ℕ) (K₀ C : ℝ) (hK₀ : 0 ≤ K₀) (hC : 0 ≤ C)
    (h : ∀ (y o : G k n) (t : Fin n → (Ad k)ˣ), Uni y → o ∈ BoundedEntriesSet₂ C →
      ‖co 1 0 φ (y * dg t * o)‖ ≤ K₀ * ∏ i : Fin n with 0 ≤ i.val ∧ i.val + 1 < n, gz N M' (rt t i).val) :
    ∃ K, Gauge 0 n C N M' K (AA φ M F) := by
  obtain ⟨Fm, hFm⟩ := hF.cpt.exists_bound_of_continuous hF.sm.continuous
  obtain ⟨R₀, hR₀⟩ := hF.cpt.isCompact.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
  have hFm0 : 0 ≤ Fm := (norm_nonneg _).trans (hFm 0)
  set R := max R₀ 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  have hP : 0 ≤ (1 + n * (R * C)) ^ N := by positivity
  refine ⟨K₀ * (Fm * (1 + n * (R * C)) ^ N), fun y t o hy ho => ?_⟩
  rw [prod_split hn]
  have hp : 0 ≤ ∏ i : Fin n with 0 ≤ i.val ∧ i.val + 1 < n, gz N M' (rt t i).val :=
    Finset.prod_nonneg fun i _ => decayWeight_nonneg₃ _ _ _
  have hl := decayWeight_nonneg₃ N M' (rt t ⟨n - 1, by omega⟩).val
  by_cases hc : cut M (lastRow₄ (y * dg t * o)) ∧ F (pinf ∘ lastRow₄ (y * dg t * o)) ≠ 0
  · have h1 := last_fac hb hn M' hM' N R C y o t hy ho (fun j => integral_adele_apply_of_cut_of_pos hb hn M hM _ hc.1 j) (fun j => by
      have := hR₀ _ (subset_tsupport F (Function.mem_support.2 hc.2))
      exact ((norm_le_pi_norm (pinf ∘ lastRow₄ (y * dg t * o)) j).trans this).trans (le_max_left _ _))
    unfold AA
    rw [if_pos hc.1, norm_mul, Complex.norm_real]
    calc _ ≤ (K₀ * ∏ i : Fin n with 0 ≤ i.val ∧ i.val + 1 < n, gz N M' (rt t i).val) * Fm :=
          mul_le_mul (h y o t hy ho) (hFm _) (norm_nonneg _) (mul_nonneg hK₀ hp)
      _ = (K₀ * (∏ i : Fin n with 0 ≤ i.val ∧ i.val + 1 < n, gz N M' (rt t i).val) * Fm) * 1 := (mul_one _).symm
      _ ≤ (K₀ * (∏ i : Fin n with 0 ≤ i.val ∧ i.val + 1 < n, gz N M' (rt t i).val) * Fm) *
            ((1 + n * (R * C)) ^ N * gz N M' (rt t ⟨n - 1, by omega⟩).val) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hK₀ hp) hFm0)
      _ = _ := by ring
  · have : AA φ M F (y * dg t * o) = 0 := by
      unfold AA
      by_cases h1 : cut M (lastRow₄ (y * dg t * o))
      · have : F (pinf ∘ lastRow₄ (y * dg t * o)) = 0 := by by_contra h2; exact hc ⟨h1, h2⟩
        rw [if_pos h1, this]; simp
      · rw [if_neg h1, mul_zero]
    rw [this, norm_zero]
    exact mul_nonneg (mul_nonneg hK₀ (mul_nonneg hFm0 hP)) (mul_nonneg hp hl)

theorem enorm_weightedCoefficient [AdeleTopologyProperties k] (φ : AdelicBoundedContinuous k n) (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (hF : IsBumpVanishingAtZero F) (g : G k n) :
    ‖AA φ M F g‖ₑ = ‖co 1 0 φ g‖ₑ * wt M F (lastRow₄ g) := by
  unfold AA wt
  rw [enorm_mul]
  split_ifs
  · congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hF.nn _)]
  · rw [enorm_zero]

theorem lastRow_rational_mul (hmat : St_mat) (hn : 0 < n) (γ : GL (Fin n) k) (g : G k n) (hγ : IsUnipotentFromRow 0 γ) : lastRow₄ (rat γ * g) = lastRow₄ g := by
  have h0 : IsUnipotentFromRow 0 (rat γ : G k n) := ((((hmat k n).map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.1 0 hγ)
  have h1 : lastRow₄ (rat γ : G k n) = lastRow₄ 1 := (((hmat (Ad k) n).z0 _).2.2.2.2.2.1 hn).1 fun a b _ hab => h0 a b (Nat.zero_le _) hab
  rw [(hmat (Ad k) n).lrow, h1, ← (hmat (Ad k) n).lrow, one_mul]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_dif → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_red → ReductionTheory.St_int0 → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → RankinSelbergIntegrals.FourierCoefficientGaugeBound → LargeDeterminantPartBounded := by
  intro hbas _ hdif hmat hom hred hint hco1 hco2 hfmG k _ _ _ n φ M₁ M F hn hQ hSm hM₁ hLev hM hF
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨N, hN⟩ := hint k n ((n : ℝ) + 1) (by linarith)
  obtain ⟨N', B, M₀, hB, hG⟩ := hfmG k n 1 D (cR k n) N one_ne_zero hD
  obtain ⟨N₀, hN₀, hI⟩ := (hbas k).den M₀.val
  have hM' : IsIntegralAdele₂ (natCastIdele k N₀ hN₀ * (M₀ * M₁)).val := by
    rw [Units.val_mul, Units.val_mul, natCastIdele_val, ← mul_assoc]; exact isIntegralAdele_mul hI hM₁
  obtain ⟨K, hK⟩ := ga (hbas k) hn φ M (natCastIdele k N₀ hN₀ * (M₀ * M₁)) F hM.2.1 hM' hF N (B * (‖φ‖ + pN N' φ)) (cR k n)
    (mul_nonneg hB (add_nonneg (norm_nonneg _) (smoothSeminorm_nonneg _ _))) (zero_le_one.trans (hred k n).1) (fun y o t hy ho =>
      (hG φ M₁ 0 y o t hQ hSm hM₁ hLev hy ho).trans (mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun i _ => decayWeight_nonneg₃ _ _ _) fun i _ => majorant_le_majorant_natCast_mul (hbas k) _ _ _ _ _)
        (mul_nonneg hB (add_nonneg (norm_nonneg _) (smoothSeminorm_nonneg _ _)))))
  obtain ⟨B', hB', hint'⟩ := hN (natCastIdele k N₀ hN₀ * (M₀ * M₁))
  have hfin := hint' K (AA φ M F) hK (fun γ g hγ => by
    show ‖AA φ M F (rat γ * g)‖ = ‖AA φ M F g‖
    unfold AA
    rw [(hco2 k n 1 φ hQ 0).1 γ g hγ, lastRow_rational_mul hmat hn γ g hγ])
  obtain ⟨L, hL, hLφ⟩ := (hco1 k n 1).clm 0
  have hW : ∀ g, ‖co 1 0 φ g‖ₑ ≤ ENNReal.ofReal ‖φ‖ := fun g => by
    rw [← ofReal_norm, ← hLφ φ]
    refine ENNReal.ofReal_le_ofReal (((L φ).norm_coe_le_norm g).trans ((L.le_opNorm φ).trans ?_))
    exact mul_le_of_le_one_left (norm_nonneg _) hL
  have hmeas : MeasurableSet {g : G k n | 0 ≤ lnd g} := (isClosed_Ici.preimage (hom k n).lnd.1).measurableSet
  refine ⟨‖φ‖ * (B' * K), fun σ hσ => ?_⟩
  unfold UnfoldedWhittakerSquareIntegral
  calc _ ≤ ∫⁻ g in {g : G k n | 0 ≤ lnd g}, ENNReal.ofReal ‖φ‖ *
          (‖AA φ M F g‖ₑ * ENNReal.ofReal (Real.exp (((n : ℝ) + 1) * lnd g))) ∂qm k n 0 :=
        setLIntegral_mono' hmeas fun g hg => by
          have hg' : 0 ≤ lnd g := hg
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have he : ENNReal.ofReal (Real.exp (σ * lnd g)) ≤ ENNReal.ofReal (Real.exp (((n : ℝ) + 1) * lnd g)) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hg'))
          rw [one_mul, enorm_weightedCoefficient φ M F hF, sq, mul_assoc, mul_assoc, mul_assoc]
          exact mul_le_mul' (hW g) (mul_le_mul' le_rfl (mul_le_mul' le_rfl he))
    _ ≤ ∫⁻ g, ENNReal.ofReal ‖φ‖ * (‖AA φ M F g‖ₑ * ENNReal.ofReal (Real.exp (((n : ℝ) + 1) * lnd g))) ∂qm k n 0 :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ‖φ‖ * ∫⁻ g, ‖AA φ M F g‖ₑ * ENNReal.ofReal (Real.exp (((n : ℝ) + 1) * lnd g)) ∂qm k n 0 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ‖φ‖ * ENNReal.ofReal (B' * K) := mul_le_mul' le_rfl hfin
    _ = _ := (ENNReal.ofReal_mul (norm_nonneg _)).symm

end GeneralLinearForms.Proofs₂.JacquetShalikaLargeDeterminant
