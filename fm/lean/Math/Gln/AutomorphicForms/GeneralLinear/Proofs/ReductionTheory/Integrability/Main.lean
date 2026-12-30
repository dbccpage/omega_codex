import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.EnlargedConstant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem logNormDet_diagonal₂ (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (t : Fin n → (Ad k)ˣ) : lnd (dg t : G k n) = ∑ i, ln (t i) := by
  unfold lnd; rw [hm.dg.2.1, logNorm_prod_eq_sum hl]

theorem logNormDet_of_unipotent (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (y : G k n) (h : Uni y) : lnd y = 0 := by
  unfold lnd; rw [(hm.z0 y).2.2.2.2.2.2 h, logNorm_one_eq_zero hl]

theorem exists_abs_logNormDet_le (ho : OmApi k n) (C : ℝ) : ∃ b, 0 ≤ b ∧ ∀ o ∈ (BoundedEntriesSet₂ C : Set (G k n)), |lnd o| ≤ b := by
  obtain ⟨b, hb⟩ := (ho.cpt C).exists_bound_of_continuousOn ho.lnd.1.continuousOn
  exact ⟨max b 0, le_max_right _ _, fun o h => (by simpa using hb o h : |lnd o| ≤ b).trans (le_max_left _ _)⟩

theorem win (a c x : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∫⁻ y, (Set.Icc (x - c) (x + 1 + c)).indicator (fun _ => (1 : ℝ≥0∞)) y * ENNReal.ofReal (Real.exp (-a * y)) ≤
      ENNReal.ofReal ((1 + 2 * c) * Real.exp (a * c) * Real.exp (-a * x)) := by
  calc _ ≤ ∫⁻ y, (Set.Icc (x - c) (x + 1 + c)).indicator
          (fun _ => ENNReal.ofReal (Real.exp (a * c) * Real.exp (-a * x))) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Set.Icc (x - c) (x + 1 + c)
        · simp only [Set.indicator_of_mem hy, one_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [hy.1]
        · simp [Set.indicator_of_notMem hy]
    _ = ENNReal.ofReal (Real.exp (a * c) * Real.exp (-a * x)) * volume (Set.Icc (x - c) (x + 1 + c)) := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    _ = _ := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → St_mat → ReductionTheoryDef3 → St_red → St_tor → ReductionTheoryDef2 → St_int := by
  intro hb hl hm ho hr ht hj k _ _ _ n p hp hpn
  replace hb := hb k
  replace hl := hl k
  replace hm := hm (Ad k) n
  replace ho := ho k n
  replace hr := hr k n
  obtain ⟨N, hN⟩ := ht k n p (cE n (cR k n)) hp hpn
  refine ⟨N, fun M => ?_⟩
  obtain ⟨B₂, h2, htor⟩ := hN M
  obtain ⟨B₁, h1, hmaj⟩ := hj k n p (cR k n)
  obtain ⟨b₁, hb₁, rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ B₁ = ENNReal.ofReal b := ⟨B₁.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal h1.ne).symm⟩
  obtain ⟨b₂, hb₂, rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ B₂ = ENNReal.ofReal b := ⟨B₂.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal h2.ne).symm⟩
  obtain ⟨d₁, hd₁, hd₁'⟩ := exists_abs_logNormDet_le ho (cR k n)
  obtain ⟨d₂, hd₂, hd₂'⟩ := exists_abs_logNormDet_le ho 2
  set s : Finset (Fin n) := Finset.univ.filter fun i => p ≤ i.val with hs
  have hs' : (Finset.univ.filter fun i : Fin n => p ≤ i.val ∧ i.val < n) = s := by ext i; simp [hs]
  set c₁ : ℝ := (4 ^ N) ^ s.card with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set c₀ : ℝ := d₁ + d₂ with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hnp : (0 : ℝ) ≤ (n : ℝ) - p := by rw [sub_nonneg]; exact_mod_cast hpn
  set w : ℝ := (1 + 2 * c₀) * Real.exp (((n : ℝ) - p) * c₀) with hw
  have hw0 : 0 ≤ w := by positivity
  refine ⟨b₁ * c₁ * b₂ * w, by positivity, fun K x A hA hG => ?_⟩
  set P : (Fin n → (Ad k)ˣ) → ℝ := fun t => ∏ i ∈ s, gz N M (rt t i).val with hP
  have hP0 : ∀ t, 0 ≤ P t := fun t => Finset.prod_nonneg fun i _ => zero_le_decayWeight _ _ _
  have hPm : Measurable P := Finset.measurable_prod s fun i _ => measurable_decayWeight_rootCoordinate hb N M i
  set R : Set (Fin n → (Ad k)ˣ) := {t | Rd k n (cE n (cR k n)) p t} with hR
  have hRm : MeasurableSet R := measurableSet_reduced hb hl _ p
  set ρ : ℝ → ℝ≥0∞ := (Set.Icc (x - c₀) (x + 1 + c₀)).indicator fun _ => 1 with hρ
  have hρm : Measurable ρ := measurable_const.indicator measurableSet_Icc
  set S : Set (G k n) := {g | lnd g ∈ Set.Icc x (x + 1)} with hS
  have hSm : MeasurableSet S := (isClosed_Icc.preimage ho.lnd.1).measurableSet
  set F : (Fin n → (Ad k)ˣ) → ℝ≥0∞ := fun t => ENNReal.ofReal K * (R.indicator (fun t => ENNReal.ofReal (c₁ * P t)) t * ρ (∑ i, ln (t i))) with hF
  have hFm : Measurable F := measurable_const.mul
    (((hPm.const_mul c₁).ennreal_ofReal.indicator hRm).mul (hρm.comp (measurable_sum_logNorm hl)))
  have key := hmaj (S.indicator fun g => ‖A g‖ₑ) F hFm ?_
  · rw [lintegral_indicator hSm] at key
    refine key.trans ?_
    have e : ∀ t, F t * ENNReal.ofReal (Real.exp (-∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i))) =
        ENNReal.ofReal K * (ENNReal.ofReal c₁ * R.indicator (fun t => ENNReal.ofReal (P t *
          Real.exp (-∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i))) * ρ (∑ i, ln (t i))) t) := by
      intro t
      by_cases h : t ∈ R
      · simp only [hF, Set.indicator_of_mem h, ENNReal.ofReal_mul hc₁0, ENNReal.ofReal_mul (hP0 t)]; ring
      · simp only [hF, Set.indicator_of_notMem h]; simp
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hRm]
    have e3 : b₁ * c₁ * b₂ * w * K * Real.exp (-((n : ℝ) - p) * x) =
        b₁ * (K * (c₁ * (b₂ * (w * Real.exp (-((n : ℝ) - p) * x))))) := by ring
    rw [e3, ENNReal.ofReal_mul hb₁, ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_mul hc₁0, ENNReal.ofReal_mul hb₂]
    gcongr
    exact (htor ρ hρm).trans (by gcongr; exact win _ _ _ hnp hc₀0)
  · intro g
    obtain ⟨γ, y, t, o, hγ, hy, ho', e, hrd⟩ := hr.2 p g
    refine ⟨γ, y, o, t, hγ, hy, ho', e, fun c hc => ?_⟩
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg]
      have hsm := isBoundedTorusElement_of_diagonal_mem c hc
      have hR' : t * c ∈ R := reduced_mul_boundedTorusElement hl _ p t c hsm hrd
      have e1 : lnd g = lnd (dg t : G k n) + lnd o := by
        have := congrArg lnd e
        rw [ho.lnd.2.1, ho.lnd.2.2, ho.lnd.2.1, ho.lnd.2.1, logNormDet_of_unipotent hl hm y hy] at this; linarith
      have e2 : ∑ i, ln ((t * c) i) = lnd (dg t : G k n) + lnd (dg c : G k n) := by
        rw [← logNormDet_diagonal₂ hl hm, hm.dg.1, ho.lnd.2.1]
      have a1 := abs_le.1 (hd₁' o ho')
      have a2 := abs_le.1 (hd₂' _ hc)
      have hI : ∑ i, ln ((t * c) i) ∈ Set.Icc (x - c₀) (x + 1 + c₀) := by
        rw [e2]; constructor <;> linarith [hg.1, hg.2]
      simp only [hF, Set.indicator_of_mem hR', hρ, Set.indicator_of_mem hI, mul_one]
      have b : ‖A g‖ ≤ K * P t := by
        rw [← hA γ g hγ, e]
        have := hG y t o hy ho'
        rwa [hs'] at this
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal b).trans ?_
      rw [ENNReal.ofReal_mul' (hP0 t)]
      gcongr
      exact prod_decayWeight_rootCoordinate_le N M s t c hsm
    · rw [Set.indicator_of_notMem hg]; exact zero_le

end GeneralLinearForms.Proofs₂.ReductionIntegrability
