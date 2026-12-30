import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplittingStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.PowerBoundedStatement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open Polynomial

noncomputable section

theorem norm_root_le_one_of_monic₂ {K : Type*} [NormedField K] [IsUltrametricDist K] {P : K[X]}
    (hm : P.Monic) (hco : ∀ i, ‖P.coeff i‖ ≤ 1) {a : K} (ha : a ∈ P.roots) : ‖a‖ ≤ 1 := by
  by_contra! h
  have hr : P.eval a = 0 := ((mem_roots hm.ne_zero).mp ha).eq_zero
  rw [hm.as_sum, eval_add, eval_pow, eval_X, eval_finsetSum] at hr
  simp only [eval_mul, eval_C, eval_pow, eval_X] at hr
  have hlt : ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * a ^ i‖ < ‖a‖ ^ P.natDegree := by
    rcases Nat.eq_zero_or_pos P.natDegree with hn | hn
    · rw [hn]
      simp
    · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
        (Finset.nonempty_range_iff.mpr hn.ne') (fun i => P.coeff i * a ^ i)
      refine hle.trans_lt ?_
      rw [norm_mul, norm_pow]
      calc ‖P.coeff i‖ * ‖a‖ ^ i ≤ 1 * ‖a‖ ^ i :=
            mul_le_mul_of_nonneg_right (hco i) (by positivity)
        _ = ‖a‖ ^ i := one_mul _
        _ < ‖a‖ ^ P.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.mp hi)
  have hn : a ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * a ^ i :=
    eq_neg_of_add_eq_zero_left hr
  rw [← norm_pow, hn, norm_neg] at hlt
  exact lt_irrefl _ hlt

section PowerBoundedRenorming

variable {K : Type*} [NontriviallyNormedField K] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace K E]

def isPowerBoundedPair (U V : E →L[K] E) (C : ℝ) : Prop :=
  ∀ (j k : ℕ) (w : E), ‖(U ^ k) ((V ^ j) w)‖ ≤ C * ‖w‖

def powerSupNorm (U V : E →L[K] E) (w : E) : ℝ := ⨆ p : ℕ × ℕ, ‖(U ^ p.1) ((V ^ p.2) w)‖

variable {U V : E →L[K] E} {C : ℝ}

theorem bddAbove_range_of_isPowerBoundedPair (hB : isPowerBoundedPair U V C) (w : E) :
    BddAbove (Set.range fun p : ℕ × ℕ => ‖(U ^ p.1) ((V ^ p.2) w)‖) :=
  ⟨C * ‖w‖, by rintro _ ⟨p, rfl⟩; exact hB p.2 p.1 w⟩

theorem norm_pow_apply_le_powerSupNorm (hB : isPowerBoundedPair U V C) (k j : ℕ) (w : E) :
    ‖(U ^ k) ((V ^ j) w)‖ ≤ powerSupNorm U V w :=
  le_ciSup (bddAbove_range_of_isPowerBoundedPair hB w) (k, j)

theorem norm_le_nrm (hB : isPowerBoundedPair U V C) (w : E) : ‖w‖ ≤ powerSupNorm U V w := by
  simpa using norm_pow_apply_le_powerSupNorm hB 0 0 w

theorem powerSupNorm_le (hB : isPowerBoundedPair U V C) (w : E) : powerSupNorm U V w ≤ C * ‖w‖ :=
  ciSup_le fun p => hB p.2 p.1 w

theorem powerSupNorm_nonneg (hB : isPowerBoundedPair U V C) (w : E) : 0 ≤ powerSupNorm U V w :=
  (norm_nonneg w).trans (norm_le_nrm hB w)

theorem powerSupNorm_smul (a : K) (w : E) : powerSupNorm U V (a • w) = ‖a‖ * powerSupNorm U V w := by
  unfold powerSupNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg a)]
  congr 1
  funext p
  rw [map_smul, map_smul, norm_smul]

theorem powerSupNorm_add [IsUltrametricDist E] (hB : isPowerBoundedPair U V C) (w w' : E) :
    powerSupNorm U V (w + w') ≤ max (powerSupNorm U V w) (powerSupNorm U V w') :=
  ciSup_le fun p => by
    rw [map_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (norm_pow_apply_le_powerSupNorm hB p.1 p.2 w) (norm_pow_apply_le_powerSupNorm hB p.1 p.2 w'))

theorem powerSupNorm_U (hB : isPowerBoundedPair U V C) (hUV : U * V = V * U) (w : E) :
    powerSupNorm U V (U w) ≤ powerSupNorm U V w :=
  ciSup_le fun p => by
    have hc : Commute U (V ^ p.2) := Commute.pow_right hUV p.2
    have h1 : (V ^ p.2) (U w) = U ((V ^ p.2) w) := by
      exact congrArg (fun T => T w) hc.eq.symm
    rw [h1, show (U ^ p.1) (U ((V ^ p.2) w)) = (U ^ (p.1 + 1)) ((V ^ p.2) w) by
      rw [pow_succ]; rfl]
    exact norm_pow_apply_le_powerSupNorm hB _ _ w

theorem powerSupNorm_V (hB : isPowerBoundedPair U V C) (w : E) :
    powerSupNorm U V (V w) ≤ powerSupNorm U V w :=
  ciSup_le fun p => by
    rw [show (V ^ p.2) (V w) = (V ^ (p.2 + 1)) w by rw [pow_succ]; rfl]
    exact norm_pow_apply_le_powerSupNorm hB _ _ w

variable (U V C)

def renormedSpace (_hB : isPowerBoundedPair U V C) : Type _ := E

variable (hB : isPowerBoundedPair U V C)

instance : AddCommGroup (renormedSpace U V C hB) := inferInstanceAs (AddCommGroup E)

instance : Module K (renormedSpace U V C hB) := inferInstanceAs (Module K E)

instance : Norm (renormedSpace U V C hB) := ⟨fun w => powerSupNorm (E := E) U V w⟩

variable [IsUltrametricDist E]

theorem renormedSpace_core : NormedSpace.Core K (renormedSpace U V C hB) where
  norm_nonneg x := powerSupNorm_nonneg hB x
  norm_smul a x := powerSupNorm_smul (E := E) a x
  norm_triangle x y := (powerSupNorm_add hB x y).trans
    (max_le_add_of_nonneg (powerSupNorm_nonneg hB x) (powerSupNorm_nonneg hB y))
  norm_eq_zero_iff x := by
    constructor
    · intro h
      exact norm_eq_zero.mp (le_antisymm ((norm_le_nrm hB (x : E)).trans h.le)
        (norm_nonneg _))
    · rintro rfl
      exact le_antisymm ((powerSupNorm_le hB (0 : E)).trans (by simp))
        (powerSupNorm_nonneg hB (0 : E))

instance : NormedAddCommGroup (renormedSpace U V C hB) :=
  NormedAddCommGroup.ofCore (renormedSpace_core U V C hB)

instance : NormedSpace K (renormedSpace U V C hB) := NormedSpace.ofCore (renormedSpace_core U V C hB)

theorem renormedSpace_norm_eq_powerSupNorm (x : renormedSpace U V C hB) : ‖x‖ = powerSupNorm (E := E) U V x := rfl

instance : IsUltrametricDist (renormedSpace U V C hB) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (fun x y => powerSupNorm_add (E := E) hB x y)

def toRenormedEquiv : E ≃L[K] renormedSpace U V C hB :=
  LinearEquiv.toContinuousLinearEquivOfBounds (LinearEquiv.refl K E) C 1
    (fun x => powerSupNorm_le hB x) (fun x => by
      rw [one_mul]
      exact norm_le_nrm hB (x : E))

theorem toRenormedEquiv_apply (x : E) : toRenormedEquiv U V C hB x = x := rfl

theorem toRenormedEquiv_symm_apply (x : renormedSpace U V C hB) : (toRenormedEquiv U V C hB).symm x = x := rfl

instance [CompleteSpace E] : CompleteSpace (renormedSpace U V C hB) :=
  (completeSpace_congr (e := (toRenormedEquiv U V C hB).toLinearEquiv.toEquiv)
    (toRenormedEquiv U V C hB).isUniformEmbedding).mp inferInstance

end PowerBoundedRenorming

section Main

variable {K : Type*} [NontriviallyNormedField K] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace K E] [IsUltrametricDist E] {U V : E →L[K] E} {C : ℝ} (hB : isPowerBoundedPair U V C)

theorem conj_sub_pow (a : K) (n : ℕ) (v : E) :
    ((subScalarContinuousLinearMap ((toRenormedEquiv U V C hB).conjContinuousAlgEquiv U) a) ^ n) (toRenormedEquiv U V C hB v) =
      toRenormedEquiv U V C hB (((subScalarContinuousLinearMap U a) ^ n) v) := by
  have h : subScalarContinuousLinearMap ((toRenormedEquiv U V C hB).conjContinuousAlgEquiv U) a =
      (toRenormedEquiv U V C hB).conjContinuousAlgEquiv (subScalarContinuousLinearMap U a) := by
    unfold subScalarContinuousLinearMap
    rw [map_sub, AlgHomClass.commutes]
  rw [h, ← map_pow, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

theorem limsupGrowthLeSubspace_toRenormedEquiv (hC : 0 ≤ C) (a : K) (r : ℝ) :
    limsupGrowthLeSubspace U a r = (Submodule.orderIsoMapComap (toRenormedEquiv U V C hB).toLinearEquiv).symm
      (limsupGrowthLeSubspace ((toRenormedEquiv U V C hB).conjContinuousAlgEquiv U) a r) := by
  ext v
  change (∀ s : ℝ, r < s → ∃ C' : ℝ, ∀ n : ℕ, ‖((subScalarContinuousLinearMap U a) ^ n) v‖ ≤ C' * s ^ n) ↔
    (∀ s : ℝ, r < s → ∃ C' : ℝ, ∀ n : ℕ,
      ‖((subScalarContinuousLinearMap ((toRenormedEquiv U V C hB).conjContinuousAlgEquiv U) a) ^ n)
        (toRenormedEquiv U V C hB v)‖ ≤ C' * s ^ n)
  simp only [conj_sub_pow]
  simp only [toRenormedEquiv_apply]
  constructor
  · intro h s hs
    obtain ⟨C', hC'⟩ := h s hs
    refine ⟨C * C', fun n => (powerSupNorm_le hB _).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC' n) hC
  · intro h s hs
    obtain ⟨C', hC'⟩ := h s hs
    exact ⟨C', fun n => (norm_le_nrm hB _).trans (hC' n)⟩

end Main

open Classical in
theorem powerBoundedRenormingStep_thm : PowerBoundedRenormingStep := by
  intro K _ _ _ _ E _ _ _ _ U V P c hUV hB hmon hco hc hPU R hR
  obtain ⟨C0, hC0⟩ := hB
  have hPB : isPowerBoundedPair U V (max C0 1) := fun j k w =>
    (hC0 j k w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hC : (0 : ℝ) ≤ max C0 1 := zero_le_one.trans (le_max_right _ _)
  set e := toRenormedEquiv U V (max C0 1) hPB with he
  have hyp : approxPolynomialRelation (e.conjContinuousAlgEquiv U) (e.conjContinuousAlgEquiv V) P c := by
    refine ⟨?_, ?_, ?_, hmon, fun a ha => norm_root_le_one_of_monic₂ hmon hco ha, hc, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      exact powerSupNorm_U hPB hUV x
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      exact powerSupNorm_V hPB x
    · rw [← map_mul, hUV, map_mul]
    · rw [Polynomial.aeval_algHom_apply, hPU, map_smul]
  obtain ⟨h1, h2⟩ := AbsoluteGrothendieck.rootClusterSplitting_holds K (renormedSpace U V (max C0 1) hPB) _ _ P c hyp R hR
  have hA : (fun b : R => limsupGrowthLeSubspace U (b : K) (normRootRadius c P.natDegree)) =
      fun b : R => (Submodule.orderIsoMapComap e.toLinearEquiv).symm
        (limsupGrowthLeSubspace (e.conjContinuousAlgEquiv U) (b : K) (normRootRadius c P.natDegree)) :=
    funext fun b => limsupGrowthLeSubspace_toRenormedEquiv hPB hC _ _
  refine ⟨?_, fun b _ => ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h1 ⊢
    rw [hA]
    refine ⟨h1.1.map_orderIso _, ?_⟩
    rw [← OrderIso.map_iSup, h1.2, OrderIso.map_top]
  · rw [limsupGrowthLeSubspace_toRenormedEquiv hPB hC]
    exact (h2 b ‹_›).preimage e.continuous

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
