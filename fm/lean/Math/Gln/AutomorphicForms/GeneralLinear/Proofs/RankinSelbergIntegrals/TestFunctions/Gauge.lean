import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.GaugeLastFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {m n : ℕ}
variable [AdeleTopologyProperties k] [AdeleTopologyProperties k']

theorem bound2 (hb : AdeleComponentProperties k) (X : Dat k k') (hco : CoefficientOperatorProperties k' n X.c) (h : m ≤ n) (T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n)
    (v : (Fin m → EE k) → AdelicBoundedContinuous k' n) (t : Fin m → (Ad k)ˣ) (t' : Fin n → (Ad k')ˣ) (P : (Fin m → Ad k) → Prop) (hm : 0 < m) (l : ℕ)
    (Me : (Ad k)ˣ) (hMe : IsIntegralAdele₂ Me.val) (cs : RankCaseCondition m n l Me t P) (C R : ℝ) (hC : 0 ≤ C) (hR0 : 0 ≤ R)
    (hR : ∀ x, v x ≠ 0 → ‖x‖ ≤ R) (N : ℕ) (Mk : (Ad k)ˣ) (hMk : IsIntegralAdele₂ Mk.val) (B' : ℝ) (hB' : 0 ≤ B')
    (H1 : ∀ (p : ℕ) (x : Fin m → EE k) (y o : G k m) (s : Fin m → (Ad k)ˣ), Uni y → o ∈ BoundedEntriesSet₂ C →
      ‖co X.c p (T (v x)) (X.j h (y * dg s * o) * tau m t')‖ ≤
        B' * ∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N Mk (rt s i).val)
    (p : ℕ) (hp : p < m) (y o : G k m) (s : Fin m → (Ad k)ˣ) (hy : Uni y) (ho : o ∈ BoundedEntriesSet₂ C) :
    ‖cutoffFirstFactor X h T v (tau m t') P p (y * dg s * o)‖ ≤
      B' * (1 + m * (R * C)) ^ N * ∏ i : Fin m with p ≤ i.val ∧ i.val < m, gz N Mk (rt s i).val := by
  have h1 : (1 : ℝ) ≤ (1 + m * (R * C)) ^ N := one_le_pow₀ (by
    have : 0 ≤ (m : ℝ) * (R * C) := by positivity
    linarith)
  have nn : 0 ≤ B' * (1 + m * (R * C)) ^ N * ∏ i : Fin m with p ≤ i.val ∧ i.val < m, gz N Mk (rt s i).val :=
    mul_nonneg (mul_nonneg hB' (zero_le_one.trans h1)) (Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _)
  have nn' : 0 ≤ ∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N Mk (rt s i).val := Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _
  unfold cutoffFirstFactor
  split_ifs with hP
  swap
  · rw [norm_zero]; exact nn
  have b := H1 p (pinf ∘ lastRow₄ (y * dg s * o)) y o s hy ho
  rcases cs with ⟨hmn, -, hPc, -⟩ | ⟨hmn, -, -⟩
  · by_cases hv : v (pinf ∘ lastRow₄ (y * dg s * o)) = 0
    · obtain ⟨L, -, hL⟩ := hco.clm p
      rw [hv, map_zero, ← hL 0, map_zero, BoundedContinuousFunction.coe_zero, Pi.zero_apply, norm_zero]
      exact nn
    · have hx := hR _ hv
      rw [hPc] at hP
      have lf := last_fac hb hm Mk hMk N R C y o s hy ho (integral_adele_apply_of_cut_of_pos hb hm Me hMe _ hP)
        (fun j => (norm_le_pi_norm (pinf ∘ lastRow₄ (y * dg s * o)) j).trans hx)
      have hset : (Finset.univ.filter fun i : Fin m => p ≤ i.val ∧ i.val < m) =
          insert ⟨m - 1, by omega⟩ (Finset.univ.filter fun i : Fin m => p ≤ i.val ∧ i.val + 1 < n) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        have := i.2
        omega
      rw [hset, Finset.prod_insert (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega)]
      calc _ ≤ B' * ∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N Mk (rt s i).val := b
        _ = B' * (∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N Mk (rt s i).val) * 1 := (mul_one _).symm
        _ ≤ B' * (∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N Mk (rt s i).val) *
            ((1 + m * (R * C)) ^ N * gz N Mk (rt s ⟨m - 1, by omega⟩).val) := mul_le_mul_of_nonneg_left lf (mul_nonneg hB' nn')
        _ = _ := by ring
  · have hset : (Finset.univ.filter fun i : Fin m => p ≤ i.val ∧ i.val < m) =
        Finset.univ.filter fun i : Fin m => p ≤ i.val ∧ i.val + 1 < n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := i.2
      omega
    rw [hset]
    exact b.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB' h1) nn')

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_red → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → ExtensionEmbeddingPropertiesHold →
    DatumConstantsNeZero → TranslateMeanProperties → FourierCoefficientGaugeBound → St_fUnit → St_fGa := by
  intro _ hbas _ hcmp hmat hom hred hco1 hrt hextA hcne hfmT hfmG hfU k k' _ _ _ _ _ _ _ m n X h η S₁ A M₁ φ V ε v t t' D' st hD'
  have hC : 1 ≤ cR k m := (hred k m).1
  obtain ⟨M₀', HG⟩ := norm_coefficient_le_prod_gauge hfmG n X.c D' (cR k m) (hcne k k' X).1 hD'
  choose N' B hB HB using HG
  obtain ⟨Kv, hKv⟩ := st.ki.diff.continuous.bounded_above_of_compact_support st.ki.cpt
  choose Cp hCp using st.ki.pn
  obtain ⟨R₀, hR₀⟩ := st.ki.cpt.isCompact.isBounded.subset_closedBall 0
  have hR : ∀ x, v x ≠ 0 → ‖x‖ ≤ max R₀ 0 := fun x hx =>
    (mem_closedBall_zero_iff.1 (hR₀ (subset_tsupport v hx))).trans (le_max_left _ _)
  obtain ⟨N₁, hN₁, c1⟩ := (hbas k').den (M₀'⁻¹).val
  obtain ⟨N₂, hN₂, c2⟩ := (hbas k').den (M₀'⁻¹ * (if hm : m < n then t' ⟨m, hm⟩ else 1)).val
  have hN₀ : N₁ * N₂ ≠ 0 := mul_ne_zero hN₁ hN₂
  have hc1 : IsIntegralAdele₂ (((N₁ * N₂ : ℕ) : Ad k') * (M₀'⁻¹).val) := by
    push_cast; rw [mul_comm (N₁ : Ad k'), mul_assoc]; exact isIntegralAdele_mul (integralAdele_natCast₂ (hbas k') N₂) c1
  have hc2 : IsIntegralAdele₂ (((N₁ * N₂ : ℕ) : Ad k') * (M₀'⁻¹ * (if hm : m < n then t' ⟨m, hm⟩ else 1)).val) := by
    push_cast; rw [mul_assoc]; exact isIntegralAdele_mul (integralAdele_natCast₂ (hbas k') N₁) c2
  refine ⟨natCastIdele k (N₁ * N₂) hN₀, fun N => B N * (Kv + Cp (N' N)) * (1 + m * (max R₀ 0 * cR k m)) ^ N,
    fun D S r M e l T P ss => ?_⟩
  have hMe : IsIntegralAdele₂ (M ^ e).val := by rw [Units.val_pow_eq_pow_val]; exact integral_adele_pow ss.compatibleData.md.2.1 e
  have hMk : IsIntegralAdele₂ (natCastIdele k (N₁ * N₂) hN₀ * M ^ e).val := by
    rw [Units.val_mul, natCastIdele_val]; exact isIntegralAdele_mul (integralAdele_natCast₂ (hbas k) _) hMe
  have hB' : ∀ N, 0 ≤ B N * (Kv + Cp (N' N)) := fun N =>
    mul_nonneg (hB N) (add_nonneg ((norm_nonneg _).trans (hKv 0)) ((smoothSeminorm_nonneg _ _).trans (hCp _ 0)))
  have G1 : ∀ p < m, ∀ N, Ga p N (natCastIdele k (N₁ * N₂) hN₀ * M ^ e) (B N * (Kv + Cp (N' N)) * (1 + m * (max R₀ 0 * cR k m)) ^ N)
      (cutoffFirstFactor X h T v (tau m t') P p) := by
    intro p hp N y s o hy ho
    exact bound2 (hbas k) X (hco1 k' n X.c) h T v t t' P st.pos l (M ^ e) hMe ss.cs (cR k m) (max R₀ 0) (zero_le_one.trans hC)
      (le_max_right _ _) hR N _ hMk _ (hB' N)
      (fun p x y o s hy ho => bound1 hmat hfmT (hcmp k' n) (hrt k' n) X h (hextA k k' X.toExt m n h) st ss (cR k m) hC M₀' N (N' N)
        (B N) (hB N) (HB N) Kv (Cp (N' N)) hKv (hCp (N' N)) (N₁ * N₂) hN₀ hc1 hc2 p x y o s hy ho) p hp y o s hy ho
  refine ⟨fun p hp N => ⟨_, _, G1 p hp N⟩, fun N y s o hy ho => ?_⟩
  have b := G1 0 st.pos N y s o hy ho
  have nnK : 0 ≤ B N * (Kv + Cp (N' N)) * (1 + m * (max R₀ 0 * cR k m)) ^ N := by
    have : 0 ≤ (m : ℝ) * (max R₀ 0 * cR k m) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_max_right _ _) (zero_le_one.trans hC))
    exact mul_nonneg (hB' N) (pow_nonneg (by linarith) N)
  beta_reduce
  by_cases hz : cutoffFirstFactor X h T v (tau m t') P 0 (y * dg s * o) = 0
  · rw [hz, norm_zero]; exact mul_nonneg nnK (Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _)
  have hnk := hfU k k' m n X h η S₁ A M₁ φ V ε v t t' D D' S r M e l T P st ss _ hz
  have hun : ∀ u ∈ S, ∀ i, ‖pv u (rt s i).val‖ = 1 := fun u hu =>
    norm_localPart_root_eq_one u s (unit_S hmat (hcmp k m) (hom k m) u y o s _ hy ho (hnk u hu))
  by_cases hall : ∀ i ∈ Finset.univ.filter (fun i : Fin m => 0 ≤ i.val ∧ i.val < m),
      IsIntegralAdele₂ ((natCastIdele k (N₁ * N₂) hN₀ * M ^ e).val * (rt s i).val)
  · refine b.trans (le_of_eq ?_)
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    unfold gz
    rw [if_pos (hall i hi), if_pos (integral_natU_mul_of_integral_natU_mul_modulus_pow (hbas k) (S : Set (Pl k)) M ss.compatibleData.md e _ hN₀ (rt s i)
      (fun u hu => hun u (Finset.mem_coe.1 hu) i) (hall i hi))]
  · push Not at hall
    obtain ⟨i, hi, hn⟩ := hall
    rw [Finset.prod_eq_zero hi (by unfold gz; rw [if_neg hn]), mul_zero] at b
    exact b.trans (mul_nonneg nnK (Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _))

end GeneralLinearForms.Proofs₂.TestFunctionGauge
