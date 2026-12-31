import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.FixedSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CoefficientGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.IwahoriForms

variable {k : Type} [Field k] [NumberField k] {J : ℕ}

theorem sw0 [AdeleTopologyProperties k] (u : Pl k) (c : k) (ϖ : (u.adicCompletion k)ˣ) (F : G k (J + 1) → ℂ) (y : G k (J + 1)) : NormalizedWhittakerSequence u c ϖ F y 0 = co c 0 F y := by
  unfold NormalizedWhittakerSequence
  have : (dg fun j : Fin J => ϖ ^ (0 : Fin J → ℤ) j) = 1 := by
    simp only [Pi.zero_apply, _root_.zpow_zero]
    exact GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors.diagonalGL_fun_one
  rw [this, map_one, map_one, mul_one]
  simp [twoRhoPairing]

theorem mirabolicHecke_add (hcos : St_cos) (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (hϖ : Unif u ϖ) (i : ℕ) (hi : i ≤ J) (a b : G k (J + 1) → ℂ) :
    IwahoriHeckeOperator₇ u ϖ i (a + b) = IwahoriHeckeOperator₇ u ϖ i a + IwahoriHeckeOperator₇ u ϖ i b := by
  obtain ⟨μ, hμ⟩ := GeneralLinearForms.Proofs₂.WhittakerGrowthAction.exists_finsupp_act_eq_Tp hcos u ϖ hϖ i hi
  rw [← hμ, ← hμ, ← hμ, GeneralLinearForms.Proofs₂.ClassAdmissibilityAction.act_add_right₂]

theorem mirabolicHecke_smul (hcos : St_cos) (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (hϖ : Unif u ϖ) (i : ℕ) (hi : i ≤ J) (z : ℂ) (a : G k (J + 1) → ℂ) :
    IwahoriHeckeOperator₇ u ϖ i (z • a) = z • IwahoriHeckeOperator₇ u ϖ i a := by
  obtain ⟨μ, hμ⟩ := GeneralLinearForms.Proofs₂.WhittakerGrowthAction.exists_finsupp_act_eq_Tp hcos u ϖ hϖ i hi
  rw [← hμ, ← hμ, GeneralLinearForms.Proofs₂.ClassAdmissibilityAction.act_smul_right₂]

theorem main : AdelicBasicFactsHold → WhittakerRays.LevelVectorsFiniteDimensional → ClassAdmissibility.ClassFiniteTranslateCombination → MirabolicHeckeKeepsCongruenceFixed → MirabolicHeckeCommute → ShintaniRecursionMirabolic → CommutingOperatorsPieriGrowth → St_gRay → EigenvectorFromZeros.WhittakerGrowthOnFixedVectors := by
  intro K hadm hclA hgK hgC hgW hJT hRay k _ _ _ _ u J c ϖ M' E ρ φ₀ h φ hun hϖ hM hE hRb hT hρ hφ hφK
  have hq := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.q_pos K u
  have hfd : FiniteDimensional ℂ (FixedSpanSubmodule u M' φ) := by
    have := hadm k ⟨J + 1, J.succ_pos, φ₀, h⟩ φ {u} M' hφ
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {ψ | ψ ∈ spn {u} φ ∧ Lev (({u} : Finset (Pl k)) : Set (Pl k)) M' ψ})
      (fun ψ hψ => Submodule.subset_span ⟨hψ.1, ?_⟩)
    rw [Finset.coe_singleton]; exact hψ.2.2
  have hcl : ∀ ψ ∈ FixedSpanSubmodule u M' φ, ψ ≠ 0 → InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ ψ := fun ψ hψ h0 =>
    class_of_mem_span_of_ne_zero hclA ⟨J + 1, J.succ_pos, φ₀, h⟩ u φ ψ hφ hψ.1 h0
  have hcu : ∀ ψ ∈ FixedSpanSubmodule u M' φ, ψ = 0 ∨ IsCuspForm ψ := fun ψ hψ => by
    by_cases h0 : ψ = 0
    · exact Or.inl h0
    · exact Or.inr (hcl ψ hψ h0).choose
  have hB : ∀ ψ ∈ FixedSpanSubmodule u M' φ, IsBoundedContinuous₂ ψ := fun ψ hψ => isBoundedContinuous_of_zero_or_cuspForm (hcu ψ hψ)
  have hreg : ∀ ψ ∈ FixedSpanSubmodule u M' φ, Continuous ψ ∧ IsInvariantRationalUnipotentFromRow (J + 1) ψ := fun ψ hψ => by
    rcases hcu ψ hψ with rfl | hc
    · exact ⟨continuous_const, fun _ _ _ => rfl⟩
    · exact ⟨hc.cont, fun γ g _ => hc.inv γ g⟩
  have hTV : ∀ i ≤ J, ∀ ψ ∈ FixedSpanSubmodule u M' φ, IwahoriHeckeOperator₇ u ϖ i ψ ∈ FixedSpanSubmodule u M' φ := fun i hi ψ hψ =>
    ⟨mem_span_singleton_place_trans u φ ψ _ hψ.1 (hgK k u J ϖ M' i ψ hϖ hi hM hψ.2).2, (hgK k u J ϖ M' i ψ hϖ hi hM hψ.2).1⟩
  let T : ℕ → Module.End ℂ (FixedSpanSubmodule u M' φ) := fun i => if hi : i ≤ J then
    { toFun := fun ψ => ⟨(nt u J i)⁻¹ • IwahoriHeckeOperator₇ u ϖ i ψ.1, Submodule.smul_mem _ _ (hTV i hi ψ.1 ψ.2)⟩
      map_add' := fun a b => Subtype.ext (by
        show (nt u J i)⁻¹ • IwahoriHeckeOperator₇ u ϖ i (a.1 + b.1) = (nt u J i)⁻¹ • IwahoriHeckeOperator₇ u ϖ i a.1 + (nt u J i)⁻¹ • IwahoriHeckeOperator₇ u ϖ i b.1
        rw [mirabolicHecke_add K.cos u ϖ hϖ i hi, smul_add])
      map_smul' := fun z a => Subtype.ext (by
        show (nt u J i)⁻¹ • IwahoriHeckeOperator₇ u ϖ i (z • a.1) = z • (nt u J i)⁻¹ • IwahoriHeckeOperator₇ u ϖ i a.1
        rw [mirabolicHecke_smul K.cos u ϖ hϖ i hi, smul_comm]) } else 0
  have hTa : ∀ i (_ : i ≤ J) (ψ : FixedSpanSubmodule u M' φ), (T i ψ).1 = (nt u J i)⁻¹ • IwahoriHeckeOperator₇ u ϖ i ψ.1 := fun i hi ψ => by
    simp only [T, dif_pos hi]; rfl
  have hT0 : T 0 = 1 := by
    refine LinearMap.ext fun ψ => Subtype.ext ?_
    rw [hTa 0 (Nat.zero_le _), tp0 K u ϖ ψ.1 ψ.2.2.1, smul_smul, inv_mul_cancel₀ (normalisingFactor_ne_zero_span K u J 0), one_smul]
    rfl
  have hcomm : ∀ i j, Commute (T i) (T j) := by
    intro i j
    by_cases hi : i ≤ J
    · by_cases hj : j ≤ J
      · refine LinearMap.ext fun ψ => Subtype.ext ?_
        show (T i (T j ψ)).1 = (T j (T i ψ)).1
        rw [hTa i hi, hTa j hj, hTa j hj, hTa i hi, mirabolicHecke_smul K.cos u ϖ hϖ i hi, mirabolicHecke_smul K.cos u ϖ hϖ j hj,
          hgC k u J ϖ i j ψ.1 hϖ hi hj ψ.2.2.1, smul_comm]
      · have : T j = 0 := by simp only [T, dif_neg hj]
        rw [this]; exact Commute.zero_right _
    · have : T i = 0 := by simp only [T, dif_neg hi]
      rw [this]; exact Commute.zero_left _
  let s : FixedSpanSubmodule u M' φ →ₗ[ℂ] ({y : G k (J + 1) // gv u y = 1} → (Fin J → ℤ) → ℂ) :=
    { toFun := fun ψ y μ => NormalizedWhittakerSequence u c ϖ ψ.1 y.1 μ
      map_add' := fun a b => by
        funext y μ
        show NormalizedWhittakerSequence u c ϖ (a.1 + b.1) y.1 μ = NormalizedWhittakerSequence u c ϖ a.1 y.1 μ + NormalizedWhittakerSequence u c ϖ b.1 y.1 μ
        unfold NormalizedWhittakerSequence
        rw [co_add K c (hB _ a.2) (hB _ b.2), Pi.add_apply, add_mul]
      map_smul' := fun z a => by
        funext y μ
        show NormalizedWhittakerSequence u c ϖ (z • a.1) y.1 μ = z * NormalizedWhittakerSequence u c ϖ a.1 y.1 μ
        unfold NormalizedWhittakerSequence
        rw [co_smul K c z (hB _ a.2), Pi.smul_apply, smul_eq_mul, mul_assoc] }
  have hgw := fun (ψ : FixedSpanSubmodule u M' φ) (y : {y : G k (J + 1) // gv u y = 1}) =>
    hgW k u J c ϖ ψ.1 y.1 hun hϖ (hreg _ ψ.2).1 (hreg _ ψ.2).2 ψ.2.2.1 y.2
  obtain ⟨N, e, he⟩ := hJT J (FixedSpanSubmodule u M' φ) {y : G k (J + 1) // gv u y = 1} T s (q u ^ E) ρ (by positivity) hρ hT0 hcomm
    (fun ψ y μ hμ => (hgw ψ y).1 μ hμ)
    (fun ψ y μ i hμ h0 hi => by
      have e1 : T i ψ = (nt u J i)⁻¹ • (⟨IwahoriHeckeOperator₇ u ϖ i ψ.1, hTV i hi ψ.1 ψ.2⟩ : FixedSpanSubmodule u M' φ) := Subtype.ext (hTa i hi ψ)
      rw [e1, map_smul]
      show (nt u J i)⁻¹ * NormalizedWhittakerSequence u c ϖ (IwahoriHeckeOperator₇ u ϖ i ψ.1) y.1 μ = _
      rw [(hgw ψ y).2 μ hμ h0 i hi, inv_mul_cancel_left₀ (normalisingFactor_ne_zero_span K u J i)]
      rfl)
    (fun ψ hψ τ hτ b hb => by
      by_cases hb0 : b = 0
      · rw [hb0, norm_zero]; positivity
      have hψ0 : ψ.1 ≠ 0 := fun e => hψ (Subtype.ext e)
      have hr := hRay k u J c ϖ M' φ₀ h ψ.1 (fun i => nt u J i * τ i) hun hϖ hM (hcl _ ψ.2 hψ0) ψ.2.2 (fun i hi => by
        have e1 := congrArg Subtype.val (hτ i hi)
        rw [hTa i hi] at e1
        have e2 : (nt u J i)⁻¹ • IwahoriHeckeOperator₇ u ϖ i ψ.1 = τ i • ψ.1 := e1
        rw [mul_smul, ← e2, smul_smul, mul_inv_cancel₀ (normalisingFactor_ne_zero_span K u J i), one_smul]) b hb0 (by
        rw [← hb]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_div_cancel_left₀ _ (normalisingFactor_ne_zero_span K u J i)])
      have h1 : ht u b ≤ E := hRb _ u b hT hr
      have hl : 0 < Real.log (q u) := Real.log_pos (lt_of_lt_of_le one_lt_two ((K.q1 k).1 u))
      rw [Real.le_rpow_iff_log_le (norm_pos_iff.2 hb0) hq]
      unfold ht at h1
      exact (div_le_iff₀ hl).1 h1)
  have hφm : φ ∈ FixedSpanSubmodule u M' φ := ⟨Submodule.subset_span ⟨1, ⟨map_one _, fun v _ => map_one _⟩, by simp⟩, hφK⟩
  obtain ⟨cf, C, hcf, hs⟩ := he ⟨φ, hφm⟩
  refine ⟨N, fun r => if (e r).1 = 0 then φ else (e r).1, fun μ r => if (e r).1 = 0 then 0 else cf μ r, C, fun r => ?_, fun μ r hμ => ?_,
    fun y hy μ hμ h0 => ?_⟩
  · by_cases hr : (e r).1 = 0
    · simp only [if_pos hr]; exact ⟨hφm.1, hφ, hφK⟩
    · simp only [if_neg hr]; exact ⟨(e r).2.1, hcl _ (e r).2 hr, (e r).2.2⟩
  · by_cases hr : (e r).1 = 0
    · simp only [if_pos hr, norm_zero]; exact (norm_nonneg _).trans (hcf μ r hμ)
    · simp only [if_neg hr]; exact hcf μ r hμ
  · have h1 := hs ⟨y, hy⟩ μ hμ h0
    refine Eq.trans h1 (Finset.sum_congr rfl fun r _ => ?_)
    by_cases hr : (e r).1 = 0
    · have : e r = 0 := Subtype.ext hr
      simp only [if_pos hr, this, map_zero, zero_mul]
      simp
    · simp only [if_neg hr]
      congr 1
      exact sw0 u c ϖ _ y

end GeneralLinearForms.Proofs₂.CoefficientGrowth
