import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.SmoothVectors
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.DescentPointStabiliser
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.Statement
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.FreeActionOrbitIntegrals
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
namespace SmoothVectorCosetAverage
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
theorem vec_int {M : Matrix (Fin k) (Fin k) (Fv K v)} (h : SymplecticTransfer.IsIntegralMatrix₃ v M) (z : Fin k → Fv K v) : ‖z ᵥ* M‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  simp only [vecMul, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [norm_mul]
  calc ‖z i‖ * ‖M i j‖ ≤ ‖z‖ * 1 := mul_le_mul (norm_le_pi_norm z i) (h i j) (norm_nonneg _) (norm_nonneg _)
    _ = ‖z‖ := mul_one _
theorem last_le (μ : Fin k → ℤ) {κ : LocalGL₅ v k} (hκ : κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) (i : Fin k) (hi : i.val + 1 = k) :
    SymplecticTransfer.qv v ^ (-μ i) ≤ ‖eL _ k ᵥ* (SymplecticTransfer.tμ k v μ * κ).val‖ := by
  have e : (eL _ k ᵥ* (SymplecticTransfer.tμ k v μ * κ).val) ᵥ* (κ⁻¹).val = eL _ k ᵥ* (SymplecticTransfer.tμ k v μ).val := by
    rw [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_right]
  have a := vec_int (SymplecticTransfer.mem_integralGLSubgroup.1 hκ).2 (eL _ k ᵥ* (SymplecticTransfer.tμ k v μ * κ).val)
  rw [e] at a
  refine le_trans ?_ a
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ i)
  rw [SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, vecMul_diagonal]
  simp only [eL, hi, if_true, one_mul]
  exact (nm _).symm
theorem lower {μ : Fin k → ℤ} {B₁ B₂ : ℕ} (hs : ∀ i j : Fin k, i ⋖ j → μ j - μ i ≤ B₁) (hl : ∀ i : Fin k, i.val + 1 = k → -(B₂ : ℤ) ≤ μ i)
    (i : Fin k) : -((B₂ : ℤ) + k * B₁) ≤ μ i := by
  have key : ∀ (d : ℕ) (i : Fin k), i.val + d + 1 = k → -(B₂ : ℤ) - d * B₁ ≤ μ i := by
    intro d
    induction d with
    | zero => intro i h; simpa using hl i (by omega)
    | succ d ih =>
      intro i h
      have hj : i.val + 1 < k := by omega
      have a := ih ⟨i.val + 1, hj⟩ (by simp only; omega)
      have c : i ⋖ ⟨i.val + 1, hj⟩ := by
        refine ⟨Fin.lt_def.2 (by simp), fun c h1 h2 => ?_⟩
        have := Fin.lt_def.1 h1
        have := Fin.lt_def.1 h2
        simp only at this
        omega
      have b := hs _ _ c
      push_cast
      linarith
  have h := key (k - 1 - i.val) i (by have := i.2; omega)
  have d0 : ((k - 1 - i.val : ℕ) : ℤ) ≤ k := by have := i.2; omega
  have : ((k - 1 - i.val : ℕ) : ℤ) * B₁ ≤ k * B₁ := mul_le_mul_of_nonneg_right d0 (by positivity)
  linarith
variable {b : Bool} {Δ : (LocalGL₅ v k × LocalGL₅ v k → ℂ) →ₗ[ℂ] ℂ}
theorem ne_of_delta {F : YL v k → ℂ} {x y : LocalGL₅ v k} (h : Δ (fun a => F (bp x y a)) ≠ 0) : ∃ a, F (bp x y a) ≠ 0 := by
  by_contra e
  push_neg at e
  have : (fun a => F (bp x y a)) = 0 := funext e
  rw [this, map_zero] at h
  exact h rfl
theorem exists_cocharacter_lower_bound (hΔ : IsFourfoldUnipotentEquivariant b Δ) {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) : ∃ B : ℕ, ∀ μ μ', ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), ∀ κ' ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k),
    Δ (fun a => F (bp (SymplecticTransfer.tμ k v μ * κ) (SymplecticTransfer.tμ k v μ' * κ') a)) ≠ 0 → (∀ i, -(B : ℤ) ≤ μ i) ∧ ∀ i, -(B : ℤ) ≤ μ' i := by
  obtain ⟨B₁, h1⟩ := exists_sub_le_of_ne_zero_bp hΔ hF
  obtain ⟨R, hR⟩ := hF.2.isCompact.exists_bound_of_continuousOn (f := fun y : YL v k => ‖y.2.2.1‖ + ‖y.2.2.2‖) (by fun_prop)
  obtain ⟨B₂, hB⟩ := pow_unbounded_of_one_lt R (SymplecticTransfer.one_lt_residueCard₇ v)
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have conv : ∀ m : ℤ, SymplecticTransfer.qv v ^ (-m) ≤ R → -(B₂ : ℤ) ≤ m := fun m h => by
    have : SymplecticTransfer.qv v ^ (-m) < SymplecticTransfer.qv v ^ (B₂ : ℤ) := by rw [zpow_natCast]; exact h.trans_lt hB
    have := (zpow_lt_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)).1 this
    linarith
  refine ⟨B₂ + k * B₁, fun μ μ' κ hκ κ' hκ' h0 => ?_⟩
  obtain ⟨a, ha⟩ := ne_of_delta h0
  have m : bp (SymplecticTransfer.tμ k v μ * κ) (SymplecticTransfer.tμ k v μ' * κ') a ∈ tsupport F := subset_tsupport _ ha
  have r := hR _ m
  rw [Real.norm_of_nonneg (by positivity)] at r
  have r1 : ‖eL _ k ᵥ* (SymplecticTransfer.tμ k v μ * κ).val‖ ≤ R := le_trans (le_add_of_nonneg_right (norm_nonneg _)) r
  have r2 : ‖eL _ k ᵥ* (SymplecticTransfer.tμ k v μ' * κ').val‖ ≤ R := le_trans (le_add_of_nonneg_left (norm_nonneg _)) r
  constructor
  · intro i
    have := lower (μ := μ) (B₁ := B₁) (B₂ := B₂) (fun i j c => (h1 i j c μ κ hκ).1 _ h0)
      (fun i hi => conv _ ((last_le μ hκ i hi).trans r1)) i
    push_cast; linarith
  · intro i
    have := lower (μ := μ') (B₁ := B₁) (B₂ := B₂) (fun i j c => (h1 i j c μ' κ' hκ').2 _ h0)
      (fun i hi => conv _ ((last_le μ' hκ' i hi).trans r2)) i
    push_cast; linarith
theorem norm_det_torus_mul_integral (μ : Fin k → ℤ) {κ : LocalGL₅ v k} (hκ : κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) : ‖(SymplecticTransfer.tμ k v μ * κ).val.det‖ = SymplecticTransfer.qv v ^ (-∑ i, μ i) := by
  rw [norm_det_mul₂, SymplecticTransfer.norm_det_tμ, SymplecticTransfer.norm_det_integralGLSubgroup hκ, mul_one]
theorem fin_set (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) : ∃ T : Set (Fin k → ℤ), T.Finite ∧
    ∀ μ μ', ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), ∀ κ' ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), DeterminantShellIntegrand C Δ r F (SymplecticTransfer.tμ k v μ * κ) (SymplecticTransfer.tμ k v μ' * κ') ≠ 0 → μ ∈ T ∧ μ' ∈ T := by
  obtain ⟨B, hB⟩ := exists_cocharacter_lower_bound hΔ hF
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have un : ∀ μ μ', ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), ∀ κ' ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), DeterminantShellIntegrand C Δ r F (SymplecticTransfer.tμ k v μ * κ) (SymplecticTransfer.tμ k v μ' * κ') ≠ 0 →
      ‖(SymplecticTransfer.tμ k v μ * κ).val.det‖ * ‖(SymplecticTransfer.tμ k v μ' * κ').val.det‖ = r ∧ Δ (fun a => F (bp (SymplecticTransfer.tμ k v μ * κ) (SymplecticTransfer.tμ k v μ' * κ') a)) ≠ 0 := by
    intro μ μ' κ hκ κ' hκ' h
    unfold DeterminantShellIntegrand at h
    split_ifs at h with c
    · exact ⟨c, right_ne_zero_of_mul h⟩
    · exact absurd rfl h
  by_cases hw : ∃ μ μ', ∃ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), ∃ κ' ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), DeterminantShellIntegrand C Δ r F (SymplecticTransfer.tμ k v μ * κ) (SymplecticTransfer.tμ k v μ' * κ') ≠ 0
  · obtain ⟨μ₀, μ₀', κ₀, h₀, κ₀', h₀', w⟩ := hw
    set m : ℤ := ∑ i, μ₀ i + ∑ i, μ₀' i with hm
    have sum : ∀ μ μ', ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), ∀ κ' ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), DeterminantShellIntegrand C Δ r F (SymplecticTransfer.tμ k v μ * κ) (SymplecticTransfer.tμ k v μ' * κ') ≠ 0 →
        ∑ i, μ i + ∑ i, μ' i = m := by
      intro μ μ' κ hκ κ' hκ' h
      have a := (un _ _ _ hκ _ hκ' h).1
      have a0 := (un _ _ _ h₀ _ h₀' w).1
      rw [norm_det_torus_mul_integral μ hκ, norm_det_torus_mul_integral μ' hκ', ← zpow_add₀ q0.ne'] at a
      rw [norm_det_torus_mul_integral μ₀ h₀, norm_det_torus_mul_integral μ₀' h₀', ← zpow_add₀ q0.ne'] at a0
      have := zpow_right_injective₀ q0 (SymplecticTransfer.one_lt_residueCard₇ v).ne' (a.trans a0.symm)
      rw [hm]; linarith
    refine ⟨Set.Icc (fun _ => -(B : ℤ)) (fun _ => m + 2 * k * B), Set.finite_Icc _ _, fun μ μ' κ hκ κ' hκ' h => ?_⟩
    obtain ⟨l1, l2⟩ := hB μ μ' κ hκ κ' hκ' (un _ _ _ hκ _ hκ' h).2
    have s := sum μ μ' κ hκ κ' hκ' h
    have s1 : ∀ ν : Fin k → ℤ, (∀ i, -(B : ℤ) ≤ ν i) → ∀ i, ν i + B ≤ ∑ l, ν l + k * B ∧ 0 ≤ ∑ l, ν l + k * B := fun ν hν i => by
      have e : ∑ l, (ν l + (B : ℤ)) = ∑ l, ν l + k * B := by simp [Finset.sum_add_distrib]
      rw [← e]
      exact ⟨Finset.single_le_sum (f := fun l => ν l + (B : ℤ)) (fun l _ => by linarith [hν l]) (Finset.mem_univ i),
        Finset.sum_nonneg fun l _ => by linarith [hν l]⟩
    have B0 : (0 : ℤ) ≤ B := by positivity
    have kB : (0 : ℤ) ≤ k * B := by positivity
    refine ⟨⟨fun i => l1 i, fun i => ?_⟩, ⟨fun i => l2 i, fun i => ?_⟩⟩
    · have a := (s1 μ l1 i).1
      by_cases hk : Nonempty (Fin k)
      · have b' := (s1 μ' l2 i).2
        show μ i ≤ m + 2 * k * B
        linarith
      · exact absurd ⟨i⟩ hk
    · have a := (s1 μ' l2 i).1
      have b' := (s1 μ l1 i).2
      show μ' i ≤ m + 2 * k * B
      linarith
  · push_neg at hw
    exact ⟨∅, Set.finite_empty, fun μ μ' κ hκ κ' hκ' h => absurd (hw μ μ' κ hκ κ' hκ') h⟩
theorem good (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) : Good (DeterminantShellIntegrand C Δ r F) := by
  have o : ∀ᶠ u in 𝓝 (1 : LocalGL₅ v k), u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) := SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem _)
  have cA : Continuous fun p : LocalGL₅ v k × YL v k => pairTranslation p.1 1 p.2 :=
    continuous_pairTranslation.comp (f := fun p : LocalGL₅ v k × YL v k => ((p.1, (1 : LocalGL₅ v k)), p.2)) (by fun_prop)
  have cB : Continuous fun p : LocalGL₅ v k × YL v k => pairTranslation 1 p.1 p.2 :=
    continuous_pairTranslation.comp (f := fun p : LocalGL₅ v k × YL v k => (((1 : LocalGL₅ v k), p.1), p.2)) (by fun_prop)
  have eA := @smooth_act (LocalGL₅ v k) _ _ _ (YL v k) instTopologicalSpaceProd (fun u y => pairTranslation u 1 y) cA (pairTranslation_one)
    (fun u y => by rw [pairTranslation_pairTranslation]; simp [pairTranslation_one]) F hF
  have eB := @smooth_act (LocalGL₅ v k) _ _ _ (YL v k) instTopologicalSpaceProd (fun u y => pairTranslation 1 u y) cB (pairTranslation_one)
    (fun u y => by rw [pairTranslation_pairTranslation]; simp [pairTranslation_one]) F hF
  obtain ⟨T, fT, hT⟩ := fin_set hΔ C r hF
  refine ⟨?_, ?_, fun u hu x y => Ig_uniT_mul_left hΔ C r hF hu x y, fun u hu x y => Ig_uniT_mul_right hΔ C r hF hu x y, ⟨T, fT, ?_⟩, ⟨T, fT, ?_⟩⟩
  · filter_upwards [eA, o] with u a m x y
    have := Ig_mul_right_of_invariant C Δ r (u' := 1) (SymplecticTransfer.norm_det_integralGLSubgroup m) (by simp) a x y
    simpa using this
  · filter_upwards [eB, o] with u a m x y
    have := Ig_mul_right_of_invariant C Δ r (u := 1) (by simp) (SymplecticTransfer.norm_det_integralGLSubgroup m) a x y
    simpa using this
  · intro μ m κ hκ y
    obtain ⟨u, μ', κ', hκ', hu, e⟩ := SymplecticTransfer.iwasawa_GL y
    by_contra h
    rw [e, mul_assoc, Ig_uniT_mul_right hΔ C r hF hu] at h
    exact m (hT μ μ' κ hκ κ' hκ' h).1
  · intro μ m κ hκ x
    obtain ⟨u, μ', κ', hκ', hu, e⟩ := SymplecticTransfer.iwasawa_GL x
    by_contra h
    rw [e, mul_assoc, Ig_uniT_mul_left hΔ C r hF hu] at h
    exact m (hT μ' μ κ' hκ' κ hκ h).2
theorem JF_map_add (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {F G : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) (hG : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ G) :
    DeterminantShellIntegral C Δ r (fun y => F y + G y) = DeterminantShellIntegral C Δ r F + DeterminantShellIntegral C Δ r G := by
  rw [determinantShellIntegral_eq_doubleIntegral, determinantShellIntegral_eq_doubleIntegral, determinantShellIntegral_eq_doubleIntegral, ← dbl_add (good hΔ C r hF) (good hΔ C r hG)]
  congr 1; funext x y
  unfold DeterminantShellIntegrand
  split_ifs
  · rw [← mul_add, ← map_add]; rfl
  · simp
theorem JF_const_mul (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) (c : ℂ) :
    DeterminantShellIntegral C Δ r (fun y => c * F y) = c * DeterminantShellIntegral C Δ r F := by
  rw [determinantShellIntegral_eq_doubleIntegral, determinantShellIntegral_eq_doubleIntegral, ← dbl_smul (good hΔ C r hF) c]
  congr 1; funext x y
  unfold DeterminantShellIntegrand
  split_ifs
  · have : (fun a => c * F (bp x y a)) = c • fun a => F (bp x y a) := rfl
    rw [this, map_smul, smul_eq_mul]; ring
  · simp
theorem JF_RT_of_norm_det_mul_eq_one (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {F : YL v k → ℂ} (hF : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F) (x₀ y₀ : LocalGL₅ v k)
    (h : ‖x₀.val.det‖ * ‖y₀.val.det‖ = 1) : DeterminantShellIntegral C Δ r (TwistedTranslate C x₀ y₀ F) = DeterminantShellIntegral C Δ r F := by
  rw [determinantShellIntegral_eq_doubleIntegral, determinantShellIntegral_eq_doubleIntegral, ← doubleIntegral_mul_right (good hΔ C r hF) x₀ y₀]
  congr 1; funext x y
  exact Ig_RT_eq_mul_right C Δ r F x₀ y₀ x y h
theorem locallyConstantCompact_add {A : Type} [TopologicalSpace A] {f g : A → ℂ} (a : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (b : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun x => f x + g x :=
  ⟨a.1.add b.1, a.2.add b.2⟩
theorem locallyConstantCompact_zero {A : Type} [TopologicalSpace A] : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun _ : A => (0 : ℂ) := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
theorem JF_zero_fun (C : UnitaryIdeleCharacterPair K) (r : ℝ) : DeterminantShellIntegral C Δ r (fun _ : YL v k => 0) = 0 := by
  rw [determinantShellIntegral_eq_doubleIntegral]
  have : DeterminantShellIntegrand C Δ r (fun _ : YL v k => (0 : ℂ)) = fun _ _ => 0 := by
    funext x y
    unfold DeterminantShellIntegrand
    split_ifs
    · have : (fun _ : LocalGL₅ v k × LocalGL₅ v k => (0 : ℂ)) = 0 := rfl
      rw [this, map_zero, mul_zero]
    · rfl
  rw [this]
  simp [dbl, intN]
theorem locallyConstantCompact_sum {A ι : Type} [TopologicalSpace A] (s : Finset ι) {f : ι → A → ℂ} (h : ∀ i ∈ s, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f i)) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simpa using locallyConstantCompact_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact locallyConstantCompact_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem JF_finset_sum (hΔ : IsFourfoldUnipotentEquivariant b Δ) (C : UnitaryIdeleCharacterPair K) (r : ℝ) {ι : Type} (s : Finset ι) {F : ι → YL v k → ℂ} (hF : ∀ i ∈ s, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (F i)) :
    DeterminantShellIntegral C Δ r (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, DeterminantShellIntegral C Δ r (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using JF_zero_fun C r
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [JF_map_add hΔ C r (hF a (Finset.mem_insert_self _ _)) (locallyConstantCompact_sum s h'), ih h']
end SmoothVectorCosetAverage
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescendedLocalForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open FreeActionSection RegularOrbitalIntegrals
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
open SmoothVectorCosetAverage (iTv_mul iTv_inv iTv_one cont_iTv e_uni)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}
def upperParabolicElement (a : GLv (Fin j) v) (b : LocalCoordinateSpace v j) (d : (Fv K v)ˣ) : GLv (Fin (j + 1)) v :=
  ⟨BorderedMatrix₄ a.val b 0 d.val, BorderedMatrix₄ (a⁻¹).val (-((d⁻¹).val • (a⁻¹).val *ᵥ b)) 0 (d⁻¹).val,
    by rw [borderedMatrix_mul₂, one_eq_borderedMatrix]; simp [-coe_units_inv, mulVec_neg, mulVec_smul],
    by rw [borderedMatrix_mul₂, one_eq_borderedMatrix]; simp [-coe_units_inv, smul_smul]⟩
theorem parabolicUnit_val (a : GLv (Fin j) v) (b d) : (upperParabolicElement a b d).val = BorderedMatrix₄ a.val b 0 d.val := rfl
theorem parabolicUnit_inv (a : GLv (Fin j) v) (b d) : (upperParabolicElement a b d)⁻¹ = upperParabolicElement a⁻¹ (-((d⁻¹).val • (a⁻¹).val *ᵥ b)) d⁻¹ := Units.ext rfl
theorem pU_mul_pU (a a' : GLv (Fin j) v) (b b' d d') : upperParabolicElement a b d * upperParabolicElement a' b' d' = upperParabolicElement (a * a') (a.val *ᵥ b' + d'.val • b) (d * d') :=
  Units.ext (by rw [Units.val_mul, parabolicUnit_val, parabolicUnit_val, borderedMatrix_mul₂, parabolicUnit_val]; simp)
theorem emb_eq_parabolicUnit (a : GLv (Fin j) v) : LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ a = upperParabolicElement a 0 1 := Units.ext (emb_eq a)
theorem inverseTransposeLocal_parabolicUnit (a : GLv (Fin j) v) (d) : inverseTransposeLocal (upperParabolicElement a 0 d) = upperParabolicElement (inverseTransposeLocal a) 0 d⁻¹ := Units.ext (by
  show ((upperParabolicElement a 0 d)⁻¹).valᵀ = _
  rw [parabolicUnit_inv, parabolicUnit_val, transpose_Bk, parabolicUnit_val]; simp [inverseTransposeLocal])
theorem cBk {T : Type} [TopologicalSpace T] {a : T → LocalSquareMatrix v j} {b c : T → LocalCoordinateSpace v j} {d : T → Fv K v}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) : Continuous fun t => BorderedMatrix₄ (a t) (b t) (c t) (d t) :=
  continuous_matrix fun x y => by
    refine Fin.lastCases ?_ (fun x => ?_) x <;> refine Fin.lastCases ?_ (fun y => ?_) y <;> simp <;> fun_prop
theorem cpU {T : Type} [TopologicalSpace T] {a : T → GLv (Fin j) v} {b : T → LocalCoordinateSpace v j} {d : T → (Fv K v)ˣ}
    (ha : Continuous a) (hb : Continuous b) (hd : Continuous d) : Continuous fun t => upperParabolicElement (a t) (b t) (d t) :=
  Units.continuous_iff.2 ⟨cBk (Units.continuous_val.comp ha) hb continuous_const (Units.continuous_val.comp hd),
    cBk (Units.continuous_val.comp ha.inv) ((Units.continuous_val.comp hd.inv).smul
      ((Units.continuous_val.comp ha.inv).matrix_mulVec hb)).neg continuous_const (Units.continuous_val.comp hd.inv)⟩
theorem integral_blockMatrix_iff₂ {T : LocalSquareMatrix v j} {c r : LocalCoordinateSpace v j} {d} : SymplecticTransfer.IsIntegralMatrix₃ v (BorderedMatrix₄ T c r d) ↔ SymplecticTransfer.IsIntegralMatrix₃ v T ∧ ‖c‖ ≤ 1 ∧ ‖r‖ ≤ 1 ∧ ‖d‖ ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one]
  refine ⟨fun h => ⟨fun x y => by simpa using h x.castSucc y.castSucc, fun x => by simpa using h x.castSucc (Fin.last j),
    fun x => by simpa using h (Fin.last j) x.castSucc, by simpa using h (Fin.last j) (Fin.last j)⟩, fun ⟨a, b, c, d⟩ x y => ?_⟩
  refine Fin.lastCases ?_ (fun x => ?_) x <;> refine Fin.lastCases ?_ (fun y => ?_) y <;> simp [b, c, d, a _ _]
def ub (b : LocalCoordinateSpace v j) : GLv (Fin (j + 1)) v := upperParabolicElement 1 b 1
theorem ub_inv_eq_ub_neg (b : LocalCoordinateSpace v j) : (ub b)⁻¹ = ub (-b) := by simp [ub, parabolicUnit_inv]
theorem ub_mem_integralGL_of_norm_le_one {b : LocalCoordinateSpace v j} (h : ‖b‖ ≤ 1) : ub b ∈ SymplecticTransfer.IntegralGLSubgroup v _ := SymplecticTransfer.mem_integralGLSubgroup.2 (by
  rw [ub_inv_eq_ub_neg]; simp only [ub, parabolicUnit_val, integral_blockMatrix_iff₂]; simp [h, SymplecticTransfer.IsIntegralMatrix₃.one])
theorem pU_zero_mem_integralGL_iff {a : GLv (Fin j) v} {d : (Fv K v)ˣ} (h : ‖d.val‖ = 1) : upperParabolicElement a 0 d ∈ SymplecticTransfer.IntegralGLSubgroup v _ ↔ a ∈ SymplecticTransfer.IntegralGLSubgroup v _ := by
  simp only [SymplecticTransfer.mem_integralGLSubgroup, parabolicUnit_inv, parabolicUnit_val, integral_blockMatrix_iff₂]; simp [h]
theorem iTv_K {k : GLv (Fin n) v} (h : k ∈ SymplecticTransfer.IntegralGLSubgroup v _) : inverseTransposeLocal k ∈ SymplecticTransfer.IntegralGLSubgroup v _ :=
  SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => (SymplecticTransfer.mem_integralGLSubgroup.1 h).2 b a, fun a b => (SymplecticTransfer.mem_integralGLSubgroup.1 h).1 b a⟩
abbrev Q (v : Pl K) (j : ℕ) := GLv (Fin j) v × (Fv K v)ˣ × LocalCoordinateSpace v j × LocalCoordinateSpace v j
def io1 (q : Q v j) : GLv (Fin (j + 1)) v := ub q.2.2.1 * upperParabolicElement q.1 0 q.2.1 * inverseTransposeLocal (ub q.2.2.2)⁻¹
theorem openCellChart_val (q : Q v j) : (io1 q).val =
    BorderedMatrix₄ (q.1.val + q.2.1.val • vecMulVec q.2.2.1 q.2.2.2) (q.2.1.val • q.2.2.1) (q.2.1.val • q.2.2.2) q.2.1.val := by
  rw [io1, ub, pU_mul_pU, Units.val_mul, show (inverseTransposeLocal (ub q.2.2.2)⁻¹).val = (BorderedMatrix₄ 1 q.2.2.2 0 1)ᵀ from rfl, transpose_Bk, parabolicUnit_val, borderedMatrix_mul₂]
  simp [smul_vecMulVec]
theorem continuous_openCellChart : Continuous (io1 : Q v j → _) :=
  ((cpU continuous_const (by fun_prop) continuous_const).mul (cpU (by fun_prop) continuous_const (by fun_prop))).mul
    (cont_iTv.comp (cpU continuous_const (by fun_prop) continuous_const).inv)
theorem pU_inv_mul_ub (x : GLv (Fin j) v) (b ρ β) : (upperParabolicElement x b ρ)⁻¹ * ub β = ub ((x⁻¹).val *ᵥ (ρ.val • β - b)) * (upperParabolicElement x 0 ρ)⁻¹ := by
  simp only [parabolicUnit_inv, ub, pU_mul_pU]; congr 1 <;> simp [-coe_units_inv, mulVec_sub, mulVec_smul, smul_sub, smul_smul, sub_eq_add_neg, mulVec_add, mulVec_neg]
theorem parabolic_translate_openCellChart (x y : GLv (Fin j) v) (b b' ρ ρ') (q : Q v j) : (upperParabolicElement x b ρ)⁻¹ * io1 q * inverseTransposeLocal (upperParabolicElement y b' ρ') =
    io1 (x⁻¹ * q.1 * inverseTransposeLocal y, ρ⁻¹ * q.2.1 * ρ'⁻¹, (x⁻¹).val *ᵥ (ρ.val • q.2.2.1 - b), (y⁻¹).val *ᵥ (ρ'.val • q.2.2.2 - b')) := by
  have e := congrArg (fun z => inverseTransposeLocal z⁻¹) (pU_inv_mul_ub y b' ρ' q.2.2.2)
  simp only [_root_.mul_inv_rev, inv_inv, iTv_mul, inverseTransposeLocal_parabolicUnit] at e
  rw [io1, io1, mul_assoc, mul_assoc, e, ← mul_assoc, ← mul_assoc, ← mul_assoc, pU_inv_mul_ub]
  simp only [mul_assoc]; congr 1; simp only [← mul_assoc]; congr 1
  simp [parabolicUnit_inv, pU_mul_pU]
theorem openCellChart_mem_integralGL_iff {q : Q v j} (h : ‖q.2.1.val‖ = 1) : io1 q ∈ SymplecticTransfer.IntegralGLSubgroup v _ ↔ q.1 ∈ SymplecticTransfer.IntegralGLSubgroup v _ ∧ ‖q.2.2.1‖ ≤ 1 ∧ ‖q.2.2.2‖ ≤ 1 := by
  have e : ‖q.2.2.1‖ ≤ 1 → ‖q.2.2.2‖ ≤ 1 → (io1 q ∈ SymplecticTransfer.IntegralGLSubgroup v _ ↔ q.1 ∈ SymplecticTransfer.IntegralGLSubgroup v _) := fun a b => by
    rw [io1, Subgroup.mul_mem_cancel_right _ (iTv_K (inv_mem (ub_mem_integralGL_of_norm_le_one b))), Subgroup.mul_mem_cancel_left _ (ub_mem_integralGL_of_norm_le_one a), pU_zero_mem_integralGL_iff h]
  refine ⟨fun a => ?_, fun a => (e a.2.1 a.2.2).2 a.1⟩
  have := (SymplecticTransfer.mem_integralGLSubgroup.1 a).1
  rw [openCellChart_val, integral_blockMatrix_iff₂, norm_smul, norm_smul, h, one_mul, one_mul] at this
  exact ⟨(e this.2.1 this.2.2.1).1 a, this.2.1, this.2.2.1⟩
def gl (M : LocalSquareMatrix v n) : GLv (Fin n) v := if h : M.det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero M h else 1
theorem gl_val {M : LocalSquareMatrix v n} (h : M.det ≠ 0) : (gl M).val = M := by rw [gl, dif_pos h]; rfl
theorem gl_c : ContinuousOn (gl : LocalSquareMatrix v n → _) {M | M.det ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Units.continuous_iff.2 ⟨continuous_subtype_val.congr fun p => (gl_val p.2).symm, ?_⟩
  refine ((continuous_subtype_val.matrix_det.inv₀ fun p => p.2).smul continuous_subtype_val.matrix_adjugate).congr fun p => ?_
  rw [Set.domRestrict_apply, Matrix.coe_units_inv, gl_val p.2, Matrix.inv_def, Ring.inverse_eq_inv']; rfl
def un (x : Fv K v) : (Fv K v)ˣ := if h : x ≠ 0 then Units.mk0 x h else 1
theorem unitOfNeZero_val {x : Fv K v} (h : x ≠ 0) : (un x).val = x := by rw [un, dif_pos h]; rfl
theorem continuousOn_unitOfNeZero : ContinuousOn (un : Fv K v → _) {x | x ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Units.continuous_iff.2 ⟨continuous_subtype_val.congr fun p => (unitOfNeZero_val p.2).symm, ?_⟩
  refine (continuous_subtype_val.inv₀ fun p => p.2).congr fun p => ?_
  rw [Set.domRestrict_apply, Units.val_inv_eq_inv_val, unitOfNeZero_val p.2]; rfl
def ll (x : GLv (Fin (j + 1)) v) : Fv K v := x.val (Fin.last j) (Fin.last j)
def kc (x : GLv (Fin (j + 1)) v) : LocalCoordinateSpace v j := fun a => (ll x)⁻¹ * x.val a.castSucc (Fin.last j)
def kr (x : GLv (Fin (j + 1)) v) : LocalCoordinateSpace v j := fun a => (ll x)⁻¹ * x.val (Fin.last j) a.castSucc
def kS (x : GLv (Fin (j + 1)) v) : LocalSquareMatrix v j := (of fun a b => x.val a.castSucc b.castSucc) - ll x • vecMulVec (kc x) (kr x)
def ka (x : GLv (Fin (j + 1)) v) : Q v j := (gl (kS x), un (ll x), kc x, kr x)
theorem ll_io1_eq (q : Q v j) : ll (io1 q) = q.2.1.val := by simp [ll, openCellChart_val]
theorem openCellChart_leftInverse (q : Q v j) : ka (io1 q) = q := by
  have a : kc (io1 q) = q.2.2.1 := funext fun a => by simp [kc, ll_io1_eq, openCellChart_val]
  have b : kr (io1 q) = q.2.2.2 := funext fun a => by simp [kr, ll_io1_eq, openCellChart_val]
  have c : kS (io1 q) = q.1.val := by rw [kS, a, b, ll_io1_eq, openCellChart_val]; ext; simp
  rw [ka, a, b, c, ll_io1_eq, show gl q.1.val = q.1 from Units.ext (gl_val q.1.det_ne_zero),
    show un q.2.1.val = q.2.1 from Units.ext (unitOfNeZero_val q.2.1.ne_zero)]
theorem val_eq_blockMatrix_of_corner_ne_zero {x : GLv (Fin (j + 1)) v} (h : ll x ≠ 0) :
    x.val = BorderedMatrix₄ (kS x + ll x • vecMulVec (kc x) (kr x)) (ll x • kc x) (ll x • kr x) (ll x) :=
  m_ext (by simp [kS]) (by simp [kc, h]) (by simp [kr, h]) (by simp [ll])
theorem det_kS_ne_zero {x : GLv (Fin (j + 1)) v} (h : ll x ≠ 0) : (kS x).det ≠ 0 := fun c => x.det_ne_zero (by
  have : x.val = BorderedMatrix₄ 1 (kc x) 0 1 * BorderedMatrix₄ (kS x) 0 (ll x • kr x) (ll x) := by
    rw [borderedMatrix_mul₂]; refine (val_eq_blockMatrix_of_corner_ne_zero h).trans ?_; simp [vecMulVec_smul]
  rw [this, det_mul, det_Bk_zero_column, c]; simp)
theorem io1_ka_of_ll_ne_zero {x : GLv (Fin (j + 1)) v} (h : ll x ≠ 0) : io1 (ka x) = x := Units.ext (by
  rw [openCellChart_val]; simp only [ka, gl_val (det_kS_ne_zero h), unitOfNeZero_val h]; exact (val_eq_blockMatrix_of_corner_ne_zero h).symm)
theorem continuousOn_ka : ContinuousOn (ka : GLv (Fin (j + 1)) v → _) {x | ll x ≠ 0} := by
  have c : ∀ a b, Continuous fun x : GLv (Fin (j + 1)) v => x.val a b := fun a b => Units.continuous_val.matrix_elem a b
  have l : Continuous (ll : GLv (Fin (j + 1)) v → _) := c _ _
  have i := l.continuousOn.inv₀ (s := {x | ll x ≠ 0}) fun x hx => hx
  have a : ContinuousOn (kc : GLv (Fin (j + 1)) v → _) {x | ll x ≠ 0} := continuousOn_pi.2 fun a => i.mul (c _ _).continuousOn
  have b : ContinuousOn (kr : GLv (Fin (j + 1)) v → _) {x | ll x ≠ 0} := continuousOn_pi.2 fun a => i.mul (c _ _).continuousOn
  have s : ContinuousOn (kS : GLv (Fin (j + 1)) v → _) {x | ll x ≠ 0} := continuousOn_pi.2 fun x => continuousOn_pi.2 fun y =>
    (c _ _).continuousOn.sub (l.continuousOn.mul ((continuousOn_pi.1 a x).mul (continuousOn_pi.1 b y)))
  exact (gl_c.comp s fun x hx => det_kS_ne_zero hx).prodMk ((continuousOn_unitOfNeZero.comp l.continuousOn fun x hx => hx).prodMk (a.prodMk b))
theorem cornerEntry_eq_vecMul_dotProduct (x : GLv (Fin (j + 1)) v) : ll x = (eL _ _ ᵥ* x.val) ⬝ᵥ eL _ _ := by
  rw [eq_Bk_of_blocks x.val, lastBasisVector_eq_appendLast, appendLast_vecMul_borderedMatrix, dot_Vc]; simp [ll]
theorem ll_inv_mul_mul_iTv_of_uniT {n₁ n₂ : GLv (Fin (j + 1)) v} (h₁ : SymplecticTransfer.UniT n₁) (h₂ : SymplecticTransfer.UniT n₂) (x) : ll (n₁⁻¹ * x * inverseTransposeLocal n₂) = ll x := by
  have i : ∀ {u : GLv (Fin (j + 1)) v}, SymplecticTransfer.UniT u → eL _ _ ᵥ* (u⁻¹).val = eL _ _ := fun {u} h => by
    conv_lhs => rw [← e_uni h, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
  rw [cornerEntry_eq_vecMul_dotProduct, cornerEntry_eq_vecMul_dotProduct, Units.val_mul, Units.val_mul, ← vecMul_vecMul, ← vecMul_vecMul, i h₁, ← dotProduct_mulVec,
    show (inverseTransposeLocal n₂).val = (n₂⁻¹).valᵀ from rfl, mulVec_transpose, i h₂]
end CyclicBaseChange.E.DescendedLocalForm
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescendedLocalForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open FreeActionSection RegularOrbitalIntegrals
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
open SmoothVectorCosetAverage (iTv_mul iTv_inv iTv_one cont_iTv e_uni)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}
abbrev G2 (v : Pl K) (n : ℕ) := GLv (Fin n) v × GLv (Fin n) v
def Ext : (Q v j × Q v j → ℂ) →ₗ[ℂ] (G2 v (j + 1) → ℂ) where
  toFun f a := if ll a.1 ≠ 0 ∧ ll a.2 ≠ 0 then f (ka a.1, ka a.2) else 0
  map_add' f g := funext fun a => by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := funext fun a => by simp only [Pi.smul_apply]; split_ifs <;> simp
theorem Ext_app (f : Q v j × Q v j → ℂ) (a) : Ext f a = if ll a.1 ≠ 0 ∧ ll a.2 ≠ 0 then f (ka a.1, ka a.2) else 0 := rfl
theorem extension_openCellChart (f : Q v j × Q v j → ℂ) (q q') : Ext f (io1 q, io1 q') = f (q, q') := by
  rw [Ext_app, if_pos ⟨by simp [ll_io1_eq], by simp [ll_io1_eq]⟩, openCellChart_leftInverse, openCellChart_leftInverse]
theorem continuousOn_openCellInverse_prod : ContinuousOn (fun a : G2 v (j + 1) => (ka a.1, ka a.2)) {a | ll a.1 ≠ 0 ∧ ll a.2 ≠ 0} :=
  (continuousOn_ka.comp continuous_fst.continuousOn fun a h => h.1).prodMk (continuousOn_ka.comp continuous_snd.continuousOn fun a h => h.2)
theorem continuous_openCellChart_prod : Continuous fun q : Q v j × Q v j => (io1 q.1, io1 q.2) := (continuous_openCellChart.comp continuous_fst).prodMk (continuous_openCellChart.comp continuous_snd)
theorem lcc_Ext_of_lcc {f : Q v j × Q v j → ℂ} (h : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (Ext f) := by
  have c := (supp_cpt h).image continuous_openCellChart_prod
  have s : ∀ a, Ext f a ≠ 0 → a ∈ (fun q : Q v j × Q v j => (io1 q.1, io1 q.2)) '' Function.support f := fun a ha => by
    rw [Ext_app] at ha
    split_ifs at ha with e
    · exact ⟨_, ha, Prod.ext (io1_ka_of_ll_ne_zero e.1) (io1_ka_of_ll_ne_zero e.2)⟩
    · exact absurd rfl ha
  refine locConstCompactSupport_of_isCompact ((IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_) c s
  by_cases e : ll a.1 ≠ 0 ∧ ll a.2 ≠ 0
  · have l : Continuous (ll : GLv (Fin (j + 1)) v → _) := Units.continuous_val.matrix_elem _ _
    have o : {a : G2 v (j + 1) | ll a.1 ≠ 0 ∧ ll a.2 ≠ 0} ∈ 𝓝 a :=
      ((isOpen_ne_fun (l.comp continuous_fst) continuous_const).inter (isOpen_ne_fun (l.comp continuous_snd) continuous_const)).mem_nhds e
    filter_upwards [o, (continuousOn_openCellInverse_prod.continuousAt o).eventually (h.1.eventually_eq _)] with y a1 a2
    rw [Ext_app, Ext_app, if_pos a1, if_pos e, a2]
  · have : a ∉ (fun q : Q v j × Q v j => (io1 q.1, io1 q.2)) '' Function.support f := by
      rintro ⟨q, -, rfl⟩; exact e ⟨by simp [ll_io1_eq], by simp [ll_io1_eq]⟩
    filter_upwards [c.isClosed.isOpen_compl.mem_nhds this] with y hy
    rw [Ext_app f a, if_neg e]; exact by_contra fun z => hy (s y z)
theorem Ext_eq {φ : G2 v (j + 1) → ℂ} (h : IsLocallyConstantCompactSupport₂ φ) (s : ∀ a, φ a ≠ 0 → ll a.1 ≠ 0 ∧ ll a.2 ≠ 0) :
    IsLocallyConstantCompactSupport₂ (fun q : Q v j × Q v j => φ (io1 q.1, io1 q.2)) ∧ φ = Ext fun q => φ (io1 q.1, io1 q.2) :=
  ⟨locallyConstantCompact_comp h continuous_openCellChart_prod _ (continuousOn_openCellInverse_prod.mono s) fun q _ => by simp [openCellChart_leftInverse], funext fun a => by
    rw [Ext_app]; split_ifs with e
    · simp only [io1_ka_of_ll_ne_zero e.1, io1_ka_of_ll_ne_zero e.2]
    · exact by_contra fun z => e (s a z)⟩
def tq (x y : GLv (Fin j) v) (b b' : LocalCoordinateSpace v j) (q : Q v j) : Q v j :=
  (x⁻¹ * q.1 * inverseTransposeLocal y, q.2.1, (x⁻¹).val *ᵥ (q.2.2.1 - b), (y⁻¹).val *ᵥ (q.2.2.2 - b'))
theorem pU_inv_mul_io1_mul_iTv (x y : GLv (Fin j) v) (b b') (q : Q v j) : (upperParabolicElement x b 1)⁻¹ * io1 q * inverseTransposeLocal (upperParabolicElement y b' 1) = io1 (tq x y b b' q) := by
  rw [parabolic_translate_openCellChart, tq]; simp
def sg (v : Pl K) (b : Bool) : (Fv K v)ˣ := if b then 1 else -1
theorem signedAddChar_eq (b : Bool) (t : Fv K v) : RankinSelbergTheory.ψb b v t = psi v ((sg v b).val * t) := by
  cases b <;> simp [RankinSelbergTheory.ψb, sg, AddChar.inv_apply]
variable {b : Bool} {Δ : (G2 v (j + 1) → ℂ) →ₗ[ℂ] ℂ}
theorem lam_eq (hΔ : IsFourfoldUnipotentEquivariant b Δ) {f : Q v j × Q v j → ℂ} (h : IsLocallyConstantCompactSupport₂ f) {x₁ x₂ x₃ x₄ : GLv (Fin j) v} {b₁ b₂ b₃ b₄ : LocalCoordinateSpace v j}
    (h₁ : SymplecticTransfer.UniT (upperParabolicElement x₁ b₁ 1)) (h₂ : SymplecticTransfer.UniT (upperParabolicElement x₂ b₂ 1)) (h₃ : SymplecticTransfer.UniT (upperParabolicElement x₃ b₃ 1)) (h₄ : SymplecticTransfer.UniT (upperParabolicElement x₄ b₄ 1)) :
    Δ (Ext fun q => f (tq x₁ x₂ b₁ b₂ q.1, tq x₃ x₄ b₃ b₄ q.2)) = RankinSelbergTheory.ψb b v (SymplecticTransfer.supA (upperParabolicElement x₁ b₁ 1).val + SymplecticTransfer.supA (upperParabolicElement x₂ b₂ 1).val -
      SymplecticTransfer.supA (upperParabolicElement x₃ b₃ 1).val - SymplecticTransfer.supA (upperParabolicElement x₄ b₄ 1).val) * Δ (Ext f) := by
  rw [← hΔ _ (lcc_Ext_of_lcc h) _ _ _ _ h₁ h₂ h₃ h₄]
  congr 1; funext a
  rw [Ext_app]; split_ifs with e
  · conv_rhs => rw [← io1_ka_of_ll_ne_zero e.1, ← io1_ka_of_ll_ne_zero e.2, pU_inv_mul_io1_mul_iTv, pU_inv_mul_io1_mul_iTv, extension_openCellChart]
  · rw [Ext_app, ll_inv_mul_mul_iTv_of_uniT h₁ h₂, ll_inv_mul_mul_iTv_of_uniT h₃ h₄, if_neg e]
theorem pU_one_eq_xk (β : LocalCoordinateSpace v j) : upperParabolicElement 1 β 1 = LocalHarmonicAnalysis.MirabolicRankinSelberg.xk j.lt_succ_self β := Units.ext (by
  rw [parabolicUnit_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.xk_val_eq_xM]
  refine m_ext (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_ <;> rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.xM_apply_eq_dite] <;>
    simp [one_apply, Fin.ext_iff, ne_of_lt, ne_of_gt])
theorem uniT_pU_one (β : LocalCoordinateSpace v j) : SymplecticTransfer.UniT (upperParabolicElement 1 β 1) := pU_one_eq_xk β ▸ LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _
theorem supA_pU_one_eq_dotProduct (β : LocalCoordinateSpace v j) : SymplecticTransfer.supA (upperParabolicElement 1 β 1).val = β ⬝ᵥ eL _ j := pU_one_eq_xk β ▸ LocalHarmonicAnalysis.MirabolicRankinSelberg.supA_xk_eq_dotProduct _ _
def ch (ε : Fv K v) (β : LocalCoordinateSpace v j) : ℂ := psi v (β ⬝ᵥ (ε • eL _ j))
theorem isLocallyConstant_vectorCharacter (ε : Fv K v) : IsLocallyConstant (ch ε : LocalCoordinateSpace v j → ℂ) :=
  let ⟨c, h⟩ := SymplecticTransfer.exists_conductor _ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)
  (LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond.lc (c := c) h).comp_continuous (by fun_prop)
theorem vectorCharacter_add (ε : Fv K v) (x y : LocalCoordinateSpace v j) : ch ε (x + y) = ch ε x * ch ε y := by
  simp [ch, mul_add, AddChar.map_add_eq_mul]
def c1 (ε : Fv K v) : StabiliserCharacterData (Q v j × Q v j) v j := ⟨fun q => q.1.2.2.1, fun q b => ((q.1.1, q.1.2.1, b, q.1.2.2.2), q.2), ch ε,
  by fun_prop, by fun_prop, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, isLocallyConstant_vectorCharacter _, vectorCharacter_add _⟩
def c2 (ε : Fv K v) : StabiliserCharacterData (Q v j × Q v j) v j := ⟨fun q => q.1.2.2.2, fun q b => ((q.1.1, q.1.2.1, q.1.2.2.1, b), q.2), ch ε,
  by fun_prop, by fun_prop, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, isLocallyConstant_vectorCharacter _, vectorCharacter_add _⟩
def c3 (ε : Fv K v) : StabiliserCharacterData (Q v j × Q v j) v j := ⟨fun q => q.2.2.2.1, fun q b => (q.1, q.2.1, q.2.2.1, b, q.2.2.2.2), ch ε,
  by fun_prop, by fun_prop, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, isLocallyConstant_vectorCharacter _, vectorCharacter_add _⟩
def c4 (ε : Fv K v) : StabiliserCharacterData (Q v j × Q v j) v j := ⟨fun q => q.2.2.2.2, fun q b => (q.1, q.2.1, q.2.2.1, q.2.2.2.1, b), ch ε,
  by fun_prop, by fun_prop, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, isLocallyConstant_vectorCharacter _, vectorCharacter_add _⟩
def FourfoldCharacterIntegral (σ : Fv K v) (f : Q v j × Q v j → ℂ) (a : G2 v j) (d : (Fv K v)ˣ × (Fv K v)ˣ) : ℂ :=
  ∫ b₄, ch (-σ) b₄ * ∫ b₃, ch (-σ) b₃ * ∫ b₂, ch σ b₂ * ∫ b₁, ch σ b₁ * f ((a.1, d.1, b₁, b₂), (a.2, d.2, b₃, b₄))
    ∂SymplecticTransfer.integralVectorHaar j v ∂SymplecticTransfer.integralVectorHaar j v ∂SymplecticTransfer.integralVectorHaar j v ∂SymplecticTransfer.integralVectorHaar j v
def et (ε : Fv K v) (β : LocalCoordinateSpace v j) : ℂ := cO β * ch ε (-β)
def TwistedExtensionFunction (σ : Fv K v) (u : G2 v j → (Fv K v)ˣ × (Fv K v)ˣ → ℂ) (q : Q v j × Q v j) : ℂ :=
  et (-σ) q.2.2.2.2 * (et (-σ) q.2.2.2.1 * (et σ q.1.2.2.2 * (et σ q.1.2.2.1 * u (q.1.1, q.2.1) (q.1.2.1, q.2.2.1))))
theorem pull (χ g : LocalCoordinateSpace v j → ℂ) (A : ℂ) : ∫ x, χ x * (A * g x) ∂SymplecticTransfer.integralVectorHaar j v = A * ∫ x, χ x * g x ∂SymplecticTransfer.integralVectorHaar j v := by
  rw [← integral_const_mul]; simp only [mul_left_comm]
theorem form_extension_eq_twistedExtension (hΔ : IsFourfoldUnipotentEquivariant b Δ) {f : Q v j × Q v j → ℂ} (h : IsLocallyConstantCompactSupport₂ f) : Δ (Ext f) = Δ (Ext (TwistedExtensionFunction (sg v b).val (FourfoldCharacterIntegral (sg v b).val f))) := by
  have T : ∀ (f : Q v j × Q v j → ℂ) (h : IsLocallyConstantCompactSupport₂ f) b₁ b₂ b₃ b₄, _ := fun f h b₁ b₂ b₃ b₄ =>
    lam_eq hΔ h (uniT_pU_one b₁) (uniT_pU_one b₂) (uniT_pU_one b₃) (uniT_pU_one b₄)
  simp only [supA_pU_one_eq_dotProduct, signedAddChar_eq, tq, inv_one, iTv_one, one_mul, mul_one, Units.val_one, one_mulVec] at T
  obtain ⟨l1, e1⟩ := (c1 (sg v b).val).fac (Δ ∘ₗ Ext) (fun f h β => by simpa [c1, ch] using T f h β 0 0 0) h
  obtain ⟨l2, e2⟩ := (c2 (sg v b).val).fac (Δ ∘ₗ Ext) (fun f h β => by simpa [c2, ch] using T f h 0 β 0 0) l1
  obtain ⟨l3, e3⟩ := (c3 (-(sg v b).val)).fac (Δ ∘ₗ Ext) (fun f h β => by simpa [c3, ch] using T f h 0 0 β 0) l2
  obtain ⟨l4, e4⟩ := (c4 (-(sg v b).val)).fac (Δ ∘ₗ Ext) (fun f h β => by simpa [c4, ch] using T f h 0 0 0 β) l3
  refine (e1.trans (e2.trans (e3.trans e4))).trans (congrArg (fun z => Δ (Ext z)) (funext fun q => ?_))
  simp only [StabiliserCharacterData.R, c1, c2, c3, c4, pull, TwistedExtensionFunction, FourfoldCharacterIntegral, et]
theorem int_mv (a : GLv (Fin j) v) (f : LocalCoordinateSpace v j → ℂ) :
    ∫ x, f (a.val *ᵥ x) ∂SymplecticTransfer.integralVectorHaar j v = ((‖a.val.det‖⁻¹ : ℝ) : ℂ) * ∫ x, f x ∂SymplecticTransfer.integralVectorHaar j v := by
  have := SymplecticTransfer.vec_integral_vecMul (SymplecticTransfer.integralVectorHaar j v) (inverseTransposeLocal a⁻¹) f
  rw [show (inverseTransposeLocal a⁻¹).val = a.valᵀ by simp [inverseTransposeLocal], det_transpose] at this
  simpa only [vecMul_transpose] using this
theorem et_int (ε : Fv K v) {u : GLv (Fin j) v} (hu : SymplecticTransfer.UniT u) (c : ℂ) :
    ∫ x, ch ε x * (et ε ((u⁻¹).val *ᵥ x) * c) ∂SymplecticTransfer.integralVectorHaar j v = c := by
  have i : eL _ _ ᵥ* (u⁻¹).val = eL _ _ := by
    conv_lhs => rw [← e_uni hu, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
  have : ∀ x, ch ε x * (et ε ((u⁻¹).val *ᵥ x) * c) = cO ((u⁻¹).val *ᵥ x) * c := fun x => by
    have e : ch ε (-((u⁻¹).val *ᵥ x)) = ch ε (-x) := by
      simp only [ch, neg_dotProduct, dotProduct_smul]
      rw [dotProduct_comm, dotProduct_mulVec, i, dotProduct_comm]
    have z : ch ε x * ch ε (-x) = 1 := by rw [← vectorCharacter_add]; simp [ch]
    rw [et, e]; linear_combination (cO ((u⁻¹).val *ᵥ x) * c) * z
  simp only [this]
  rw [integral_mul_const, int_mv, integral_unitBallIndicator, norm_det_inv, SmoothVectorCosetAverage.uni_det hu]; simp
theorem lcc_Ee_of_lcc (σ : Fv K v) {u : G2 v j → (Fv K v)ˣ × (Fv K v)ˣ → ℂ} (h : IsLocallyConstantCompactSupport₂ fun p : G2 v j × (Fv K v)ˣ × (Fv K v)ˣ => u p.1 p.2) :
    IsLocallyConstantCompactSupport₂ (TwistedExtensionFunction σ u) := by
  have l : ∀ ε {g : Q v j × Q v j → LocalCoordinateSpace v j}, Continuous g → IsLocallyConstant fun q => et ε (g q) := fun ε g hg =>
    (isLocallyConstant_unitBallIndicator.comp_continuous hg).mul ((isLocallyConstant_vectorCharacter ε).comp_continuous hg.neg)
  have B := isCompact_closedBall (0 : LocalCoordinateSpace v j) 1
  have m : ∀ {ε} {β : LocalCoordinateSpace v j} {z}, et ε β * z ≠ 0 → β ∈ Metric.closedBall (0 : LocalCoordinateSpace v j) 1 := fun h => by
    simpa using norm_le_one_of_unitBallIndicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  refine locConstCompactSupport_of_isCompact ((l _ (by fun_prop)).mul ((l _ (by fun_prop)).mul ((l _ (by fun_prop)).mul ((l _ (by fun_prop)).mul
    (h.1.comp_continuous (f := fun q : Q v j × Q v j => ((q.1.1, q.2.1), (q.1.2.1, q.2.2.1))) (by fun_prop))))))
    (((supp_cpt h).prod (B.prod (B.prod (B.prod B)))).image
      (f := fun p => ((p.1.1.1, p.1.2.1, p.2.1, p.2.2.1), (p.1.1.2, p.1.2.2, p.2.2.2.1, p.2.2.2.2))) (by fun_prop)) fun q hq => ?_
  have a := right_ne_zero_of_mul hq
  have a' := right_ne_zero_of_mul a
  have a'' := right_ne_zero_of_mul a'
  exact ⟨(((q.1.1, q.2.1), (q.1.2.1, q.2.2.1)), q.1.2.2.1, q.1.2.2.2, q.2.2.2.1, q.2.2.2.2),
    ⟨right_ne_zero_of_mul a'', m a'', m a', m a, m hq⟩, rfl⟩
def DescendedForm₂ (Δ : (G2 v (j + 1) → ℂ) →ₗ[ℂ] ℂ) (σ : Fv K v) (W : (Fv K v)ˣ × (Fv K v)ˣ → ℂ) : (G2 v j → ℂ) →ₗ[ℂ] ℂ :=
  Δ ∘ₗ Ext ∘ₗ
    { toFun := fun φ => TwistedExtensionFunction σ fun a d => W d * ((‖a.2.val.det‖ : ℝ) * φ a)
      map_add' := fun _ _ => funext fun q => by simp only [TwistedExtensionFunction, Pi.add_apply]; ring
      map_smul' := fun _ _ => funext fun q => by simp only [TwistedExtensionFunction, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
theorem Dd_apply₂ (σ W) (φ : G2 v j → ℂ) : DescendedForm₂ Δ σ W φ = Δ (Ext (TwistedExtensionFunction σ fun a d => W d * ((‖a.2.val.det‖ : ℝ) * φ a))) := rfl
end CyclicBaseChange.E.DescendedLocalForm
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescendedLocalForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open FreeActionSection RegularOrbitalIntegrals
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
open SmoothVectorCosetAverage (iTv_mul iTv_inv iTv_one cont_iTv e_uni pairTranslation bp)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}
theorem nrm_lc {T : Type} [TopologicalSpace T] {g : T → Fv K v} (hg : Continuous g) (h : ∀ t, g t ≠ 0) :
    IsLocallyConstant fun t => ‖g t‖ := (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
  filter_upwards [hg.continuousAt.eventually (Metric.ball_mem_nhds (g t) (norm_pos_iff.2 (h t)))] with y hy
  rw [dist_eq_norm] at hy
  rw [show g y = g t + (g y - g t) by ring, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hy.ne', max_eq_left hy.le]
theorem locConstCompactSupport_mul_norm_det {W : (Fv K v)ˣ × (Fv K v)ˣ → ℂ} (hW : IsLocallyConstantCompactSupport₂ W) {φ : G2 v j → ℂ} (h : IsLocallyConstantCompactSupport₂ φ) :
    IsLocallyConstantCompactSupport₂ fun p : G2 v j × (Fv K v)ˣ × (Fv K v)ˣ => W p.2 * ((‖p.1.2.val.det‖ : ℝ) * φ p.1) :=
  locConstCompactSupport_of_isCompact ((hW.1.comp_continuous continuous_snd).mul (((nrm_lc (g := fun p : G2 v j × (Fv K v)ˣ × (Fv K v)ˣ => p.1.2.val.det)
    (Units.continuous_val.comp (continuous_snd.comp continuous_fst)).matrix_det fun p => det_ne p.1.2).comp fun r : ℝ => (r : ℂ)).mul
      (h.1.comp_continuous continuous_fst))) ((supp_cpt h).prod (supp_cpt hW))
    fun p hp => ⟨right_ne_zero_of_mul (right_ne_zero_of_mul hp), left_ne_zero_of_mul hp⟩
variable {b : Bool} {Δ : (G2 v (j + 1) → ℂ) →ₗ[ℂ] ℂ}
theorem continuous_tq (x y : GLv (Fin j) v) : Continuous (tq x y 0 0) := by
  have c : ∀ (M : LocalSquareMatrix v j) {g : Q v j → LocalCoordinateSpace v j}, Continuous g → Continuous fun q => M *ᵥ (g q - 0) := fun M g hg =>
    continuous_const.matrix_mulVec (hg.sub continuous_const)
  exact ((continuous_const.mul continuous_fst).mul continuous_const).prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((c _ (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk (c _ (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
theorem tq_inv_tq_zero (x y : GLv (Fin j) v) (q) : tq x⁻¹ y⁻¹ 0 0 (tq x y 0 0 q) = q := by
  simp [tq, iTv_inv, mul_assoc, -coe_units_inv]
theorem isFourfoldUnipotentEquivariant_descendedForm (hΔ : IsFourfoldUnipotentEquivariant b Δ) {W : (Fv K v)ˣ × (Fv K v)ˣ → ℂ} (hW : IsLocallyConstantCompactSupport₂ W) : IsFourfoldUnipotentEquivariant b (DescendedForm₂ Δ (sg v b).val W) := by
  intro φ h n₁ n₂ n₃ n₄ h₁ h₂ h₃ h₄
  have l := lcc_Ee_of_lcc (sg v b).val (u := fun a d => W d * ((‖a.2.val.det‖ : ℝ) * φ a)) (locConstCompactSupport_mul_norm_det hW h)
  have U : ∀ {u : GLv (Fin j) v}, SymplecticTransfer.UniT u → SymplecticTransfer.UniT (upperParabolicElement u 0 1) := fun {u} hu => by rw [← emb_eq_parabolicUnit]; exact LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hu
  have e := lam_eq hΔ l (U h₁) (U h₂) (U h₃) (U h₄)
  simp only [← emb_eq_parabolicUnit, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup] at e
  have l' := locallyConstantCompact_comp l (e := fun q : Q v j × Q v j => (tq n₁ n₂ 0 0 q.1, tq n₃ n₄ 0 0 q.2))
    (((continuous_tq _ _).comp continuous_fst).prodMk ((continuous_tq _ _).comp continuous_snd))
    (fun q => (tq n₁⁻¹ n₂⁻¹ 0 0 q.1, tq n₃⁻¹ n₄⁻¹ 0 0 q.2))
    (((continuous_tq _ _).comp continuous_fst).prodMk ((continuous_tq _ _).comp continuous_snd)).continuousOn fun q _ => by simp only [tq_inv_tq_zero]
  rw [Dd_apply₂, Dd_apply₂, ← e, form_extension_eq_twistedExtension hΔ l']
  congr 3; funext a d
  have : ‖(n₃⁻¹ * a.2 * inverseTransposeLocal n₄).val.det‖ = ‖a.2.val.det‖ := by
    rw [SmoothVectorCosetAverage.norm_det_mul₂, SmoothVectorCosetAverage.norm_det_mul₂, show (inverseTransposeLocal n₄).val = (n₄⁻¹).valᵀ from rfl, det_transpose, norm_det_inv, norm_det_inv,
      SmoothVectorCosetAverage.uni_det h₃, SmoothVectorCosetAverage.uni_det h₄]; simp
  simp only [FourfoldCharacterIntegral, TwistedExtensionFunction, tq, sub_zero, pull, et_int _ h₁, et_int _ h₂, et_int _ h₃, et_int _ h₄, this]
theorem lift_act (h : X (Fv K v) n → ℂ) (x y a a' : GLv (Fin n) v) (p q) : lift h (pairTranslation x y (a, a', p, q)) =
    if x⁻¹ * a' * inverseTransposeLocal y ∈ SymplecticTransfer.IntegralGLSubgroup v _ then h (act x (mk (a * a'⁻¹).val p (a'.val *ᵥ q))) else 0 := by
  have e1 : (x⁻¹ * a * inverseTransposeLocal y * (x⁻¹ * a' * inverseTransposeLocal y)⁻¹).val = (x⁻¹).val * (a * a'⁻¹).val * x.val := by
    rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
  have e2 : (x⁻¹ * a' * inverseTransposeLocal y).val *ᵥ (q ᵥ* y.val) = (x⁻¹).val *ᵥ a'.val *ᵥ q := by
    rw [Units.val_mul, ← mulVec_mulVec, show (inverseTransposeLocal y).val = (y⁻¹).valᵀ from rfl, mulVec_transpose, vecMul_vecMul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one, Units.val_mul, mulVec_mulVec]
  simp only [lift, pairTranslation, act, matrixPart_mk, rw_mk, cl_mk, e1, e2]
def pt (a : G2 v n) : X (Fv K v) n := mk (a.1 * a.2⁻¹).val (eL _ n) (a.2.val *ᵥ eL _ n)
theorem lift_translate_eq_ite (h : X (Fv K v) n → ℂ) (x y : GLv (Fin n) v) (a) : lift h (bp x y a) =
    if x⁻¹ * a.2 * inverseTransposeLocal y ∈ SymplecticTransfer.IntegralGLSubgroup v _ then h (act x (pt a)) else 0 := lift_act h x y a.1 a.2 _ _
theorem d_pt (a : G2 v (j + 1)) : d1 (pt a) = ll a.1 ∧ d2 (pt a) = ll a.2 := by
  constructor
  · show eL _ _ ⬝ᵥ (a.1 * a.2⁻¹).val *ᵥ a.2.val *ᵥ eL _ _ = _
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, cornerEntry_eq_vecMul_dotProduct, dotProduct_mulVec]
  · show eL _ _ ⬝ᵥ a.2.val *ᵥ eL _ _ = _
    rw [cornerEntry_eq_vecMul_dotProduct, dotProduct_mulVec]
theorem act_point_openCellChart (a a' : GLv (Fin j) v) (d d' b₁ b₂ b₃ b₄) : act (ub b₃) (pt (io1 (a, d, b₁, b₂), io1 (a', d', b₃, b₄))) =
    yd d d' (mk (a * a'⁻¹).val ((d.val • (b₂ - b₄)) ᵥ* (a'⁻¹).val) (d.val • (b₁ - b₃))) := by
  refine x_ext ?_ ?_ ?_
  · have e := pU_inv_mul_io1_mul_iTv 1 1 b₃ b₄ (a, d, b₁, b₂)
    have : (ub b₃)⁻¹ * (io1 (a, d, b₁, b₂) * (io1 (a', d', b₃, b₄))⁻¹) * ub b₃ =
        io1 (tq 1 1 b₃ b₄ (a, d, b₁, b₂)) * (upperParabolicElement a' 0 d')⁻¹ := by
      rw [← e, io1.eq_1 (a', d', b₃, b₄), iTv_inv]; simp only [ub]; group
    refine (congrArg Units.val this).trans ?_
    rw [Units.val_mul, openCellChart_val, parabolicUnit_inv, parabolicUnit_val, borderedMatrix_mul₂, mt_yd_eq_Bk]
    simp only [tq, matrixPart_mk, cl_mk, rw_mk, inv_one, iTv_one, one_mul, mul_one, Units.val_one, one_mulVec]
    congr 1
    · simp [-coe_units_inv, Matrix.add_mul, vecMulVec_mul, smul_vecMulVec, vecMulVec_smul, smul_vecMul, smul_smul]
    all_goals simp [-coe_units_inv]
  · show eL _ _ ᵥ* (ub b₃).val = _
    rw [row_borderedPoint, ← lastBasisVector_eq_appendLast]; exact e_uni (uniT_pU_one b₃)
  · show ((ub b₃)⁻¹).val *ᵥ (io1 _).val *ᵥ eL _ _ = _
    rw [column_borderedPoint, ub_inv_eq_ub_neg, openCellChart_val, lastBasisVector_eq_appendLast, Bk_mulVec_Vc, ub, parabolicUnit_val, Bk_mulVec_Vc]; simp
theorem nVc (t : Fv K v) : ‖AppendLast (0 : LocalCoordinateSpace v j) t‖ = ‖t‖ := le_antisymm
  ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp)
  (by simpa using norm_le_pi_norm (AppendLast (0 : LocalCoordinateSpace v j) t) (Fin.last j))
theorem n_mv {k : GLv (Fin n) v} (h : k ∈ SymplecticTransfer.IntegralGLSubgroup v _) (x) : ‖k.val *ᵥ x‖ = ‖x‖ := by
  rw [← LocalHarmonicAnalysis.MirabolicRankinSelberg.norm_vecMul_K (iTv_K (inv_mem h)) x, show (inverseTransposeLocal k⁻¹).val = k.valᵀ from rfl, vecMul_transpose]
theorem exists_norm_eq_of_invariant_ne_zero {B} {h : X (Fv K v) (j + 1) → ℂ} (H : IsInvariantOnDescentOrbits B h) {p} (e : h p ≠ 0) :
    ∃ d ∈ B, ‖rw p‖ = 1 ∧ ‖cl p‖ = ‖d.2.val‖ ∧ d1 p = d.1.val ∧ d2 p = d.2.val := by
  obtain ⟨k, hk, d, hd, q, rfl⟩ := H.2.2.2 p e
  refine ⟨d, hd, ?_, ?_, by rw [d1_act, d1_borderedPoint], by rw [d2_act, d2_borderedPoint]⟩
  · show ‖rw _ ᵥ* k.val‖ = 1
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.norm_vecMul_K hk, row_borderedPoint, nVc, norm_one]
  · show ‖(k⁻¹).val *ᵥ cl _‖ = _
    rw [n_mv (inv_mem hk), column_borderedPoint, nVc]
theorem lift_translate_openCellChart {B} {h : X (Fv K v) (j + 1) → ℂ} (H : IsInvariantOnDescentOrbits B h) (x y a a' : GLv (Fin j) v) {ρ d d' : (Fv K v)ˣ} (e : ‖d'.val‖ = ‖ρ.val‖)
    (b₁ b₂ b₃ b₄) : lift h (bp (upperParabolicElement x 0 1) (upperParabolicElement y 0 ρ) (io1 (a, d, b₁, b₂), io1 (a', d', b₃, b₄))) =
      cO ((y⁻¹).val *ᵥ (ρ.val • b₄)) * (cO ((x⁻¹).val *ᵥ b₃) * ((if x⁻¹ * a' * inverseTransposeLocal y ∈ SymplecticTransfer.IntegralGLSubgroup v _ then 1 else 0) *
        h (yd d d' (act x (mk (a * a'⁻¹).val ((d.val • (b₂ - b₄)) ᵥ* (a'⁻¹).val) (d.val • (b₁ - b₃))))))) := by
  rw [lift_translate_eq_ite]
  simp only [parabolic_translate_openCellChart]
  have := openCellChart_mem_integralGL_iff (q := (x⁻¹ * a' * inverseTransposeLocal y, 1⁻¹ * d' * ρ⁻¹, (x⁻¹).val *ᵥ ((1 : (Fv K v)ˣ).val • b₃ - 0), (y⁻¹).val *ᵥ (ρ.val • b₄ - 0)))
    (by simp [e])
  simp only [Units.val_one, one_smul, sub_zero] at this ⊢
  simp only [this, cO]
  by_cases c : ‖(x⁻¹).val *ᵥ b₃‖ ≤ 1
  · have z : h (act (upperParabolicElement x 0 1) (pt (io1 (a, d, b₁, b₂), io1 (a', d', b₃, b₄)))) =
        h (yd d d' (act x (mk (a * a'⁻¹).val ((d.val • (b₂ - b₄)) ᵥ* (a'⁻¹).val) (d.val • (b₁ - b₃))))) := by
      rw [← act_embed_borderedPoint, ← act_point_openCellChart, act_act, ← H.2.2.1 _ (ub_mem_integralGL_of_norm_le_one c), act_act, emb_eq_parabolicUnit]
      congr 2; simp [ub, pU_mul_pU, -coe_units_inv]
    rw [z]
    by_cases c' : ‖(y⁻¹).val *ᵥ (ρ.val • b₄)‖ ≤ 1 <;> by_cases c'' : x⁻¹ * a' * inverseTransposeLocal y ∈ SymplecticTransfer.IntegralGLSubgroup v _ <;>
      simp only [c, c', c'', and_true, and_false, if_true, if_false, one_mul, zero_mul, mul_zero]
  · simp only [c, false_and, and_false, if_false, zero_mul, mul_zero]
def sd (v : Pl K) (j : ℕ) : ℂ := (selfDualVolume₂ (psi v) ^ j : ℝ)
theorem hint (σ : Fv K v) (Φ : LocalCoordinateSpace v j → ℂ) : ∫ x, ch σ x * Φ x ∂SymplecticTransfer.integralVectorHaar j v = (sd v j)⁻¹ * hat (psi v) Φ (σ • eL _ j) := by
  rw [hat, ← mul_assoc, sd, inv_mul_cancel₀ (LocalHarmonicAnalysis.Ja.selfDualVolume_pow_ne_zero (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) j), one_mul]
  simp only [ch, mul_comm]
theorem diagonal_const_mulVec₂ (d : (Fv K v)ˣ) (x : LocalCoordinateSpace v j) : (SymplecticTransfer.dg fun _ => d).val *ᵥ x = d.val • x := funext fun i => mulVec_diagonal _ _ _
theorem norm_det_dg_const (d : (Fv K v)ˣ) : ‖(SymplecticTransfer.dg fun _ : Fin j => d).val.det‖ = ‖d.val‖ ^ j := by simp [SymplecticTransfer.dg]
theorem hat_sc (d : (Fv K v)ˣ) (Φ : LocalCoordinateSpace v j → ℂ) (y) :
    hat (psi v) (fun x => Φ (d.val • x)) y = (((‖d.val‖ ^ j)⁻¹ : ℝ) : ℂ) * hat (psi v) Φ ((d⁻¹).val • y) := by
  have := hat_mv (SymplecticTransfer.dg fun _ : Fin j => d) Φ y
  simp only [diagonal_const_mulVec₂, norm_det_dg_const] at this
  rw [this]; congr 2; funext i
  exact (vecMul_diagonal _ _ _).trans (mul_comm _ _)
theorem integral_eq_mul_localPartialFourier (σ d : (Fv K v)ˣ) (G : X (Fv K v) j → ℂ) (γ) (a' : GLv (Fin j) v) (b₃ b₄) :
    ∫ b₂, ch σ.val b₂ * ∫ b₁, ch σ.val b₁ * G (mk γ ((d.val • (b₂ - b₄)) ᵥ* (a'⁻¹).val) (d.val • (b₁ - b₃))) ∂SymplecticTransfer.integralVectorHaar j v ∂SymplecticTransfer.integralVectorHaar j v =
    ch σ.val b₃ * (ch σ.val b₄ * (((sd v j)⁻¹ * ((‖d.val‖ ^ j)⁻¹ : ℝ)) ^ 2 *
      ((‖a'.val.det‖ : ℝ) * LocalPartialFourier (σ * d⁻¹).val G (mk γ (eL _ j) (a'.val *ᵥ eL _ j))))) := by
  have tr : ∀ (Φ : LocalCoordinateSpace v j → ℂ) c, ∫ x, ch σ.val x * Φ (x - c) ∂SymplecticTransfer.integralVectorHaar j v = ch σ.val c * ∫ x, ch σ.val x * Φ x ∂SymplecticTransfer.integralVectorHaar j v := fun Φ c => by
    rw [← integral_add_left_eq_self _ c, ← integral_const_mul]; simp only [vectorCharacter_add, add_sub_cancel_left, mul_assoc]
  have e1 : ∀ z, ∫ b₁, ch σ.val b₁ * G (mk γ z (d.val • (b₁ - b₃))) ∂SymplecticTransfer.integralVectorHaar j v = ch σ.val b₃ * ((sd v j)⁻¹ * ((‖d.val‖ ^ j)⁻¹ : ℝ)) *
      hat (psi v) (fun y' => G (mk γ z y')) ((σ * d⁻¹).val • eL _ j) := fun z => by
    rw [tr fun x => G (mk γ z (d.val • x)), hint, hat_sc d fun y' => G (mk γ z y'), smul_smul, Units.val_mul, mul_comm σ.val]; ring
  simp only [e1, pull]
  let Θ := fun z => hat (psi v) (fun y' => G (mk γ z y')) ((σ * d⁻¹).val • eL _ j)
  rw [tr fun x => Θ ((d.val • x) ᵥ* (a'⁻¹).val), hint, hat_sc d fun x => Θ (x ᵥ* (a'⁻¹).val), hat_vec, norm_det_inv, inv_inv, inv_inv,
    smul_smul, mulVec_smul, ← Units.val_mul, mul_comm d⁻¹]
  simp only [LocalPartialFourier, matrixPart_mk, rw_mk, cl_mk, Θ]; ring
end CyclicBaseChange.E.DescendedLocalForm
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescendedLocalForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open FreeActionSection RegularOrbitalIntegrals
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
open SmoothVectorCosetAverage (iTv_mul iTv_inv iTv_one cont_iTv e_uni pairTranslation bp DeterminantShellIntegrand)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}
variable {b : Bool} {Δ : (G2 v (j + 1) → ℂ) →ₗ[ℂ] ℂ}
def W0 (j : ℕ) (B : Set ((Fv K v)ˣ × (Fv K v)ˣ)) (d : (Fv K v)ˣ × (Fv K v)ˣ) : ℂ :=
  if d ∈ B then ((sd v j)⁻¹ * ((‖d.1.val‖ ^ j)⁻¹ : ℝ)) ^ 2 else 0
theorem lcc_W0_of_isCompact_isOpen {B : Set ((Fv K v)ˣ × (Fv K v)ˣ)} (hc : IsCompact B) (ho : IsOpen B) : IsLocallyConstantCompactSupport₂ (W0 j B) := by
  refine locConstCompactSupport_of_isCompact ((IsLocallyConstant.iff_eventually_eq _).2 fun d => ?_) hc fun d hd => by_contra fun c => hd (if_neg c)
  have l := (nrm_lc (g := fun d : (Fv K v)ˣ × (Fv K v)ˣ => d.1.val) (Units.continuous_val.comp continuous_fst)
    fun d => d.1.ne_zero).eventually_eq d
  by_cases c : d ∈ B
  · filter_upwards [l, ho.mem_nhds c] with y e hy; rw [W0, W0, if_pos hy, if_pos c, e]
  · filter_upwards [hc.isClosed.isOpen_compl.mem_nhds c] with y hy; rw [W0, W0, if_neg hy, if_neg c]
theorem integral_char_neg_mul_char_cancel (σ : Fv K v) (u : LocalCoordinateSpace v j → ℂ) (c : ℂ) :
    ∫ x, ch (-σ) x * (u x * (ch σ x * c)) ∂SymplecticTransfer.integralVectorHaar j v = (∫ x, u x ∂SymplecticTransfer.integralVectorHaar j v) * c := by
  rw [← integral_mul_const]; congr 1; funext x
  have : ch (-σ) x * ch σ x = 1 := by
    simp only [ch, neg_smul, dotProduct_neg]; rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]; simp
  linear_combination (u x * c) * this
variable {B : Set ((Fv K v)ˣ × (Fv K v)ˣ)} {h : X (Fv K v) (j + 1) → ℂ} {H : X (Fv K v) j → ℂ} {ρ : (Fv K v)ˣ}
theorem descendedForm_eq_W0_mul_lift (N : IsInvariantOnDescentOrbits B h) (hB : ∀ x ∈ B, ‖x.2.val‖ = ‖ρ.val‖ ∧ LocalPartialFourier (sg v b * x.1⁻¹).val (fun q => h (yd x.1 x.2 q)) = H)
    (x y : GLv (Fin j) v) (a d) : FourfoldCharacterIntegral (sg v b).val (fun q => lift h (bp (upperParabolicElement x 0 1) (upperParabolicElement y 0 ρ) (io1 q.1, io1 q.2))) a d =
      W0 j B d * ((‖a.2.val.det‖ : ℝ) * (((‖x.val.det‖ * ‖y.val.det‖ * (‖ρ.val‖ ^ j)⁻¹ : ℝ) : ℂ) * lift H (bp x y a))) := by
  by_cases c : d ∈ B
  · have i3 : ∫ b, cO ((x⁻¹).val *ᵥ b) ∂SymplecticTransfer.integralVectorHaar j v = (‖x.val.det‖ : ℝ) := by
      rw [int_mv, integral_unitBallIndicator, norm_det_inv, inv_inv, mul_one]
    have i4 : ∫ b, cO ((y⁻¹).val *ᵥ (ρ.val • b)) ∂SymplecticTransfer.integralVectorHaar j v = (‖y.val.det‖ * (‖ρ.val‖ ^ j)⁻¹ : ℝ) := by
      simp only [← diagonal_const_mulVec₂, mulVec_mulVec, ← Units.val_mul]
      rw [int_mv, integral_unitBallIndicator, SmoothVectorCosetAverage.norm_det_mul₂, norm_det_inv, norm_det_dg_const, mul_inv, inv_inv, mul_one]
    have e := integral_eq_mul_localPartialFourier (sg v b) d.1 (fun p => h (yd d.1 d.2 (act x p))) (a.1 * a.2⁻¹).val a.2
    rw [show LocalPartialFourier _ (fun p => h (yd d.1 d.2 (act x p))) _ = _ from Fl_comp_act _ x (fun q => h (yd d.1 d.2 q)) _, (hB d c).2] at e
    simp only [FourfoldCharacterIntegral, lift_translate_openCellChart N x y _ _ (hB d c).1, pull, e]
    simp only [mul_left_comm (if x⁻¹ * a.2 * inverseTransposeLocal y ∈ SymplecticTransfer.IntegralGLSubgroup v _ then (1 : ℂ) else 0) (ch _ _), integral_char_neg_mul_char_cancel, i3]
    simp only [mul_left_comm ((‖x.val.det‖ : ℝ) : ℂ) (ch _ _), integral_char_neg_mul_char_cancel, i4]
    rw [W0, if_pos c, lift_translate_eq_ite, pt]
    split_ifs
    · push_cast; ring
    · simp
  · have : ∀ b₁ b₂ b₃ b₄, lift h (bp (upperParabolicElement x 0 1) (upperParabolicElement y 0 ρ) (io1 (a.1, d.1, b₁, b₂), io1 (a.2, d.2, b₃, b₄))) = 0 := fun _ _ _ _ => by
      rw [lift_translate_eq_ite]; split_ifs
      · by_contra z
        obtain ⟨d', hd, -, -, e1, e2⟩ := exists_norm_eq_of_invariant_ne_zero N z
        rw [d1_act, (d_pt _).1, ll_io1_eq] at e1
        rw [d2_act, (d_pt _).2, ll_io1_eq] at e2
        exact c ((Prod.ext (Units.ext e1) (Units.ext e2) : d = d') ▸ hd)
      · rfl
    simp [FourfoldCharacterIntegral, this, W0, c]
theorem core (hΔ : IsFourfoldUnipotentEquivariant b Δ) (N : IsInvariantOnDescentOrbits B h) (L : IsLocallyConstantCompactSupport₂ (lift h))
    (hB : ∀ x ∈ B, ‖x.2.val‖ = ‖ρ.val‖ ∧ LocalPartialFourier (sg v b * x.1⁻¹).val (fun q => h (yd x.1 x.2 q)) = H) (x y : GLv (Fin j) v) :
    Δ (fun a => lift h (bp (upperParabolicElement x 0 1) (upperParabolicElement y 0 ρ) a)) = ((‖x.val.det‖ * ‖y.val.det‖ * (‖ρ.val‖ ^ j)⁻¹ : ℝ) : ℂ) *
      DescendedForm₂ Δ (sg v b).val (W0 j B) fun a => lift H (bp x y a) := by
  obtain ⟨l, e⟩ := Ext_eq (SmoothVectorCosetAverage.lcc_comp_bp L (upperParabolicElement x 0 1) (upperParabolicElement y 0 ρ)) fun a ha => by
    rw [lift_translate_eq_ite] at ha
    split_ifs at ha
    · obtain ⟨d', hd, -, -, e1, e2⟩ := exists_norm_eq_of_invariant_ne_zero N ha
      rw [d1_act, (d_pt _).1] at e1
      rw [d2_act, (d_pt _).2] at e2
      exact ⟨e1 ▸ d'.1.ne_zero, e2 ▸ d'.2.ne_zero⟩
    · exact absurd rfl ha
  rw [e, form_extension_eq_twistedExtension hΔ l, ← smul_eq_mul, ← map_smul, Dd_apply₂]
  congr 3; funext a d
  exact descendedForm_eq_W0_mul_lift N hB x y a d
theorem lift_K (N : IsInvariantOnDescentOrbits B h) {k k'} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v _) (hk' : k' ∈ SymplecticTransfer.IntegralGLSubgroup v _) (y) : lift h (pairTranslation k k' y) = lift h y := by
  obtain ⟨a, a', p, q⟩ := y
  rw [lift_act, N.2.2.1 k hk, lift]
  simp only [Subgroup.mul_mem_cancel_right _ (iTv_K hk'), Subgroup.mul_mem_cancel_left _ (inv_mem hk)]
theorem e_t (μ : Fin (j + 1) → ℤ) : ‖eL _ _ ᵥ* (SymplecticTransfer.tμ _ v μ).val‖ = SymplecticTransfer.qv v ^ (-μ (Fin.last j)) := by
  rw [← SymplecticTransfer.norm_unif_zpow, ← nVc (j := j)]; congr 1
  rw [lastBasisVector_eq_appendLast]; refine v_ext (fun i => ?_) ?_ <;> simp [SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, vecMul_diagonal]
theorem torus_single_last_eq_parabolicUnit (m : ℤ) : SymplecticTransfer.tμ _ v (Pi.single (Fin.last j) m) = upperParabolicElement 1 0 (SymplecticTransfer.unif v ^ m) := Units.ext (by
  rw [parabolicUnit_val, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val]
  refine m_ext (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_ <;>
    simp [diagonal_apply, one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm])
end DescendedLocalForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open DescendedLocalForm SmoothVectorCosetAverage in
theorem jrC (hL : JrL) (hE : JrE) : SinglePieceDescent := by
  intro K _ _ v j C b Δ B h H e hΔ hc ho N hB
  obtain ⟨m, u, hu, he⟩ := SymplecticTransfer.exists_unif_zpow e
  have ne : ‖e.val‖ = ‖(SymplecticTransfer.unif v ^ m).val‖ := by rw [he, Units.val_mul, norm_mul, hu, mul_one]
  have L := hL K v _ h N.1 N.2.1
  have inj : ∀ {a b : ℤ}, SymplecticTransfer.qv v ^ (-a) = SymplecticTransfer.qv v ^ (-b) → a = b := fun h =>
    neg_injective (zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne' h)
  refine ⟨(C.χ₂ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v ^ m)) : ℂ) • DescendedForm₂ Δ (sg v b).val (W0 j B), fun φ l n₁ n₂ n₃ n₄ h₁ h₂ h₃ h₄ => by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [isFourfoldUnipotentEquivariant_descendedForm hΔ (lcc_W0_of_isCompact_isOpen hc ho) φ l n₁ n₂ n₃ n₄ h₁ h₂ h₃ h₄, mul_left_comm], fun r => ?_⟩
  refine hE K v j (DeterminantShellIntegrand C Δ r (lift h)) (DeterminantShellIntegrand C _ (r / ‖e.val‖) (lift H)) m (fun k hk x y => ⟨?_, ?_⟩) (fun μ μ' z => ?_) fun x y => ?_
  · simpa using Ig_mul_right_of_invariant C Δ r (SymplecticTransfer.norm_det_integralGLSubgroup hk) (SymplecticTransfer.norm_det_integralGLSubgroup (one_mem _)) (lift_K N hk (one_mem _)) x y
  · simpa using Ig_mul_right_of_invariant C Δ r (SymplecticTransfer.norm_det_integralGLSubgroup (one_mem _)) (SymplecticTransfer.norm_det_integralGLSubgroup hk) (lift_K N (one_mem _) hk) x y
  · rw [DeterminantShellIntegrand] at z
    split_ifs at z
    · obtain ⟨a, ha⟩ := ne_of_delta (right_ne_zero_of_mul z)
      rw [lift] at ha
      split_ifs at ha with k
      · obtain ⟨d, hd, e1, e2, -⟩ := exists_norm_eq_of_invariant_ne_zero N ha
        rw [RegularOrbitalIntegrals.rw_mk] at e1
        rw [RegularOrbitalIntegrals.cl_mk, n_mv k, (hB d hd).1, ne, SymplecticTransfer.norm_unif_zpow] at e2
        exact ⟨inj ((e_t μ).symm.trans (e1.trans (by simp))), inj ((e_t μ').symm.trans e2)⟩
      · exact absurd rfl ha
    · exact absurd rfl z
  · have y1 : LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ y * SymplecticTransfer.tμ _ v (Pi.single (Fin.last j) m) = upperParabolicElement y 0 (SymplecticTransfer.unif v ^ m) := by
      rw [emb_eq_parabolicUnit, torus_single_last_eq_parabolicUnit, pU_mul_pU]; simp
    have dx : GeneralLinearGroup.det (upperParabolicElement x 0 1) = GeneralLinearGroup.det x := Units.ext (by
      simp only [GeneralLinearGroup.val_det_apply, parabolicUnit_val, RegularOrbitalIntegrals.det_Bk_zero_column]; simp)
    have dy : GeneralLinearGroup.det (upperParabolicElement y 0 (SymplecticTransfer.unif v ^ m)) = SymplecticTransfer.unif v ^ m * GeneralLinearGroup.det y := Units.ext (by
      simp only [GeneralLinearGroup.val_det_apply, parabolicUnit_val, RegularOrbitalIntegrals.det_Bk_zero_column, Units.val_mul])
    have p : ‖e.val‖ ≠ 0 := norm_ne_zero_iff.2 e.ne_zero
    rw [y1, emb_eq_parabolicUnit, DeterminantShellIntegrand, DeterminantShellIntegrand, core hΔ N L (fun x hx => ⟨(hB x hx).1.trans ne, (hB x hx).2⟩), dx, dy,
      show localIdeleEmbedding₂ v (SymplecticTransfer.unif v ^ m * GeneralLinearGroup.det y) = localIdeleEmbedding₂ v (SymplecticTransfer.unif v ^ m) * localIdeleEmbedding₂ v (GeneralLinearGroup.det y) from (jIH v).map_mul _ _,
      map_mul, parabolicUnit_val, parabolicUnit_val, RegularOrbitalIntegrals.det_Bk_zero_column, RegularOrbitalIntegrals.det_Bk_zero_column, norm_mul, norm_mul, ← ne, Units.val_one, norm_one, one_mul]
    have q : (‖e.val‖ ^ j)⁻¹ = SymplecticTransfer.qv v ^ (j * m) := by
      rw [ne, SymplecticTransfer.norm_unif_zpow, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_neg]; congr 1; ring
    rw [q, if_congr (eq_div_iff p) rfl rfl, mul_comm ‖e.val‖, ← mul_assoc]
    split_ifs
    · simp only [LinearMap.smul_apply, smul_eq_mul, Units.val_mul]; ring
    · simp
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open FreeActionSection DescentPointSupport
open RegularOrbitalIntegrals (d1_act d2_act d1_borderedPoint d2_borderedPoint)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
theorem jrS : JrS := by
  intro K _ _ v j h σ hN
  have hW := locConstCompactSupport_comp_descentPoint hN
  have key : ∀ x₀ : (Fv K v)ˣ × (Fv K v)ˣ, ∀ᶠ x in 𝓝 x₀, ‖x.2.val‖ = ‖x₀.2.val‖ ∧
      LocalPartialFourier (σ * x.1⁻¹).val (fun q => h (yd x.1 x.2 q)) = LocalPartialFourier (σ * x₀.1⁻¹).val (fun q => h (yd x₀.1 x₀.2 q)) := fun x₀ => by
    have cc : Continuous fun x : (Fv K v)ˣ × (Fv K v)ˣ => σ * x.1⁻¹ := continuous_const.mul (continuous_inv.comp continuous_fst)
    have G : IsLocallyConstantCompactSupport₂ fun q => h (yd x₀.1 x₀.2 q) := sl hW x₀
    filter_upwards [slice hW x₀, (cc.tendsto x₀).eventually (eventually_Fl_eq G (σ * x₀.1⁻¹)),
      (continuous_snd.tendsto x₀).eventually (norm_ev x₀.2)] with x h1 h2 h3
    refine ⟨h3, ?_⟩
    have : (fun q => h (yd x.1 x.2 q)) = fun q => h (yd x₀.1 x₀.2 q) := funext h1
    rw [this]; exact h2
  choose U Uc Uo Um Us using fun x₀ => ex_co (key x₀)
  have D := (spt hN.1).image_of_continuousOn (cPr hN)
  obtain ⟨t, -, ht⟩ := D.elim_nhds_subcover U (fun x _ => (Uo x).mem_nhds (Um x))
  obtain ⟨B, b1, b2, b3⟩ := disj t U Uc Uo
  refine ⟨t, B, fun d p => cB (B d) p * h p, fun p => ?_, fun d hd => ⟨(b1 d).1, (b1 d).2.1, ⟨locallyConstantCompact_locallyConstant_mul (isLocallyConstant_cB (b1 d).1 (b1 d).2.1) hN.1,
    fun p hp => hN.2.1 p (right_ne_zero_of_mul hp), fun k hk p => ?_, fun p hp => ?_⟩, fun x hx => ?_⟩⟩
  · by_cases hp : h p = 0
    · simp [hp]
    · obtain ⟨n1, n2⟩ := nz hN hp
      obtain ⟨a, ha, ha'⟩ := Set.mem_iUnion₂.1 (ht ⟨p, hp, rfl⟩)
      obtain ⟨a, ha, hm⟩ := b3 _ ⟨a, ha, ha'⟩
      rw [Finset.sum_eq_single a (fun b hb n => ?_) (fun c => absurd ha c)]
      · show h p = cB (B a) p * h p
        rw [invariantIndicator_eq_ite _ n1 n2, if_pos hm, one_mul]
      · show cB (B b) p * h p = 0
        rw [invariantIndicator_eq_ite _ n1 n2, if_neg (fun m => Set.disjoint_left.1 (b2 a ha b hb n.symm) hm m), zero_mul]
  · simp only [cB_act_eq]; rw [hN.2.2.1 k hk p]
  · obtain ⟨k, hk, e, -, q, rfl⟩ := hN.2.2.2 p (right_ne_zero_of_mul hp)
    refine ⟨k, hk, e, ?_, q, rfl⟩
    have := left_ne_zero_of_mul hp
    rw [cB_act_eq] at this
    exact mem_of_invariantIndicator_ne_zero this
  · obtain ⟨e1, e2⟩ := Us d ((b1 d).2.2 hx)
    refine ⟨e1, ?_⟩
    have : (fun q => cB (B d) (yd x.1 x.2 q) * h (yd x.1 x.2 q)) = fun q => h (yd x.1 x.2 q) :=
      funext fun q => by rw [cB_yd_eq_one hx, one_mul]
    rw [this]
    exact e2
theorem jRec_of (hE : JEq) (hA : SectionMeasureInvariantModel) (hS : JrS) (hL : JrL) (hC : SinglePieceDescent) : LocalRecursion := by
  intro K _ _ v j
  obtain ⟨ν, hν, hA'⟩ := hA K v j
  refine ⟨ν, hν, fun C g b Δ hg hI hd hΔ => ?_⟩
  obtain ⟨hi, h, hN, hEq, hdes⟩ := hA' C g hg hI hd
  obtain ⟨s, B, H, hs, hp⟩ := hS K v j h (if b then 1 else -1) hN
  have hy : ∀ d : (Fv K v)ˣ × (Fv K v)ˣ, (fun q => h (yd d.1 d.2 q)) = localDescent C ν d.1 d.2 g := fun d => funext (hdes d.1 d.2)
  have hc : ∀ d ∈ s, ∃ Δ', IsFourfoldUnipotentEquivariant b Δ' ∧ ∀ r, DeterminantShellIntegral C Δ r (lift (H d)) =
      DeterminantShellIntegral C Δ' (r / ‖d.2.val‖) (lift (LocalPartialFourier ((if b then 1 else -1 : (Fv K v)ˣ) * d.1⁻¹).val (localDescent C ν d.1 d.2 g))) := fun d hd => by
    obtain ⟨c1, c2, c3, c4⟩ := hp d hd
    exact hC K v j C b Δ (B d) (H d) _ d.2 hΔ c1 c2 c3 fun x hx => ⟨(c4 x hx).1, by rw [← hy d]; exact (c4 x hx).2⟩
  choose! Δ1 h1 h2 using hc
  refine ⟨s, if b then 1 else -1, fun d => if d ∈ s then Δ1 d else 0, by cases b <;> simp, fun d => ?_, hi, fun r => ?_⟩
  · by_cases m : d ∈ s
    · simpa [m] using h1 d m
    · simp only [m, if_false]
      exact fun φ _ n₁ n₂ n₃ n₄ _ _ _ _ => by simp
  · rw [(hE K v (j + 1) C b Δ r hΔ).2 g h hI hN.2.1 hEq]
    have e : lift h = fun y => ∑ d ∈ s, lift (H d) y := funext fun y => by
      by_cases m : y.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1))
      · simp only [lift, m, if_true]; exact hs _
      · simp [lift, m]
    rw [e, SmoothVectorCosetAverage.JF_finset_sum hΔ C r s fun d hd => hL K v (j + 1) (H d) (hp d hd).2.2.1.1 (hp d hd).2.2.1.2.1]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [hd, if_true]
    exact h2 d hd r
end CyclicBaseChange.E
end
end
