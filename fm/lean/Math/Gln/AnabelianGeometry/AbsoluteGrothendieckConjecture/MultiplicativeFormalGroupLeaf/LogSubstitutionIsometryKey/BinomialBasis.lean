import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.SubstitutionTateAlgebra

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

def binomialBasisSum (a : MvPowerSeries (Fin 1) K) (q : ℕ) (f : Fin q → MvPowerSeries (Fin 1) K) :
    MvPowerSeries (Fin 1) K :=
  ∑ i : Fin q, (1 + X 0) ^ (i : ℕ) * subst (fun _ : Fin 1 => a) (f i)

def binomialBasisChange (π : K) (q : ℕ) (f : Fin q → MvPowerSeries (Fin 1) K) (j : Fin q) :
    MvPowerSeries (Fin 1) K :=
  ∑ i : Fin q, (π ^ (j : ℕ) * ((i : ℕ).choose j : K)) • f i

theorem one_add_X_pow_eq_sum_choose_smul (q : ℕ) (i : Fin q) :
    (1 + X 0 : MvPowerSeries (Fin 1) K) ^ (i : ℕ) =
      ∑ j : Fin q, ((i : ℕ).choose j : K) • (X 0 : MvPowerSeries (Fin 1) K) ^ (j : ℕ) := by
  rw [add_comm, add_pow, Fin.sum_univ_eq_sum_range
    (fun j => ((i : ℕ).choose j : K) • (X 0 : MvPowerSeries (Fin 1) K) ^ j)]
  have hsub : Finset.range ((i : ℕ) + 1) ⊆ Finset.range q := by
    intro x hx; simp only [Finset.mem_range] at hx ⊢; have := i.2; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_comm]
  · intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

theorem binomialBasisSum_eq {a : MvPowerSeries (Fin 1) K} (ha0 : constantCoeff a = 0) {π : K}
    (hπ : π ≠ 0) (q : ℕ) (f : Fin q → MvPowerSeries (Fin 1) K) :
    binomialBasisSum a q f = scaledMonomialSubstSum a π q (binomialBasisChange π q f) := by
  have hs := hasSubst_fin_one_of_constantCoeff_zero ha0
  unfold binomialBasisSum scaledMonomialSubstSum binomialBasisChange
  simp_rw [one_add_X_pow_eq_sum_choose_smul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← substAlgHom_apply hs, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, substAlgHom_apply hs, mul_smul_comm, ← smul_mul_assoc]
  congr 1
  rw [X_pow_eq, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one]
  congr 1
  rw [mul_comm (π ^ (j : ℕ)), mul_assoc, ← mul_pow, mul_inv_cancel₀ hπ, one_pow, mul_one]

theorem oneVarGaussNorm_smul (ρ : ℝ) (c : K) (f : MvPowerSeries (Fin 1) K) :
    polyradiusGaussNorm (fun _ : Fin 1 => ρ) (c • f) = ‖c‖ * polyradiusGaussNorm (fun _ : Fin 1 => ρ) f := by
  unfold polyradiusGaussNorm gaussNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  refine iSup_congr fun t => ?_
  beta_reduce
  rw [coeff_smul, norm_mul, mul_assoc]

theorem smul_tate {ρ : ℝ} (c : K) {f : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 ρ) :
    c • f ∈ tateAlgebraEqualRadius K 1 ρ := by
  rw [smul_eq_C_mul]; exact Subring.mul_mem _ (isRestricted_C _ _) hf

theorem oneVarGaussNorm_sum_le {ρ : ℝ} (hρ : 0 ≤ ρ) {ι : Type*} (s : Finset ι)
    (h : ι → MvPowerSeries (Fin 1) K) (hh : ∀ i ∈ s, h i ∈ tateAlgebraEqualRadius K 1 ρ) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ i ∈ s, polyradiusGaussNorm (fun _ : Fin 1 => ρ) (h i) ≤ C) :
    polyradiusGaussNorm (fun _ : Fin 1 => ρ) (∑ i ∈ s, h i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      unfold polyradiusGaussNorm; rw [gaussNorm_zero _ _ norm_zero]; exact hC
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hs : ∀ i ∈ s, h i ∈ tateAlgebraEqualRadius K 1 ρ := fun i hi => hh i (Finset.mem_insert_of_mem hi)
      refine (oneVarGaussNorm_add_le_max hρ (hh a (Finset.mem_insert_self a s))
        (Subring.sum_mem _ hs)).trans (max_le (hle a (Finset.mem_insert_self a s)) ?_)
      exact ih hs fun i hi => hle i (Finset.mem_insert_of_mem hi)

theorem binomialBasisChange_tate (π : K) (q : ℕ) (f : Fin q → MvPowerSeries (Fin 1) K)
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius K 1 1) (j : Fin q) : binomialBasisChange π q f j ∈ tateAlgebraEqualRadius K 1 1 :=
  Subring.sum_mem _ fun i _ => smul_tate _ (hf i)

theorem binomialBasisSum_bound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (n : ℕ) {π : K} (hπ : ‖π‖ = levelRadius p n) (f : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) K)
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius K 1 1) :
    levelRadius p n ^ (p ^ (n + 1) - 1) * (⨆ i, polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i)) ≤
        polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (binomialBasisSum (scaledLogSeries K p n) (p ^ (n + 1)) f) ∧
      polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (binomialBasisSum (scaledLogSeries K p n) (p ^ (n + 1)) f) ≤
        ⨆ i, polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i) := by
  classical
  have hq1 : 1 ≤ p ^ (n + 1) := Nat.one_le_pow _ _ hp.pos
  have : Nonempty (Fin (p ^ (n + 1))) := ⟨⟨0, hq1⟩⟩
  have hr0 : 0 < levelRadius p n := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hr1 : levelRadius p n < 1 := (levelRadius_bounds hp n).2
  have hπ0 : π ≠ 0 := by intro h; rw [h, norm_zero] at hπ; linarith
  rw [binomialBasisSum_eq (scaledLogSeries_const p n) hπ0, gaussNorm_scaledLog_substSum_eq_iSup hp hp3 hpK n hπ _ (binomialBasisChange_tate π _ f hf)]
  set M := ⨆ i, polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i) with hMdef
  have hbddM : BddAbove (Set.range fun i => polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i)) :=
    (Set.finite_range _).bddAbove
  have hfi : ∀ i, polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i) ≤ M := fun i => le_ciSup hbddM i
  have hM0 : 0 ≤ M := (oneVarGaussNorm_nonneg (r := 1) (f ⟨0, hq1⟩)).trans (hfi _)
  have hcoef : ∀ i j : Fin (p ^ (n + 1)), ‖π ^ (j : ℕ) * ((i : ℕ).choose j : K)‖ ≤ levelRadius p n ^ (j : ℕ) := by
    intro i j
    rw [norm_mul, norm_pow, hπ]
    calc levelRadius p n ^ (j : ℕ) * ‖((i : ℕ).choose j : K)‖ ≤ levelRadius p n ^ (j : ℕ) * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one K _)
            (pow_nonneg hr0.le _)
      _ = _ := mul_one _
  have hbdd2 : BddAbove (Set.range fun j => polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ))
      (binomialBasisChange π (p ^ (n + 1)) f j)) := (Set.finite_range _).bddAbove
  constructor
  ·
    rcases hM0.eq_or_lt with hM | hM
    · rw [← hM, mul_zero]
      exact (oneVarGaussNorm_nonneg (r := 1) (binomialBasisChange π _ f ⟨0, hq1⟩)).trans (le_ciSup hbdd2 _)
    obtain ⟨i1, hi1⟩ := exists_eq_ciSup_of_finite
      (f := fun i => polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i))
    set T := Finset.univ.filter (fun i => polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i) = M) with hT
    have hTne : T.Nonempty := ⟨i1, by rw [hT, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi1⟩⟩
    set i0 := T.max' hTne with hi0
    have hi0T : i0 ∈ T := Finset.max'_mem T hTne
    have hfi0 : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i0) = M := by
      rw [hT, Finset.mem_filter] at hi0T; exact hi0T.2
    have hgt : ∀ i, i0 < i → polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i) < M := by
      intro i hi
      refine lt_of_le_of_ne (hfi i) fun he => ?_
      have hiT : i ∈ T := by rw [hT, Finset.mem_filter]; exact ⟨Finset.mem_univ _, he⟩
      exact absurd (Finset.le_max' T i hiT) (not_le.2 hi)
    set A := (π ^ (i0 : ℕ) * ((i0 : ℕ).choose i0 : K)) • f i0 with hA
    set B := ∑ i ∈ Finset.univ.erase i0, (π ^ (i0 : ℕ) * ((i : ℕ).choose i0 : K)) • f i with hB
    have hsplit : binomialBasisChange π _ f i0 = A + B := by
      rw [hA, hB, binomialBasisChange]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
    have hAeq : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) A = levelRadius p n ^ (i0 : ℕ) * M := by
      rw [hA, oneVarGaussNorm_smul, Nat.choose_self, Nat.cast_one, mul_one, norm_pow, hπ, hfi0]
    have hrpos : 0 < levelRadius p n ^ (i0 : ℕ) * M := mul_pos (pow_pos hr0 _) hM
    have hBlt : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) B < levelRadius p n ^ (i0 : ℕ) * M := by
      have hterm : ∀ i ∈ Finset.univ.erase i0, polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ))
          ((π ^ (i0 : ℕ) * ((i : ℕ).choose i0 : K)) • f i) < levelRadius p n ^ (i0 : ℕ) * M := by
        intro i hi
        rw [oneVarGaussNorm_smul]
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hlt | hlt
        · rw [Nat.choose_eq_zero_of_lt (show (i : ℕ) < i0 from hlt), Nat.cast_zero, mul_zero,
            norm_zero, zero_mul]
          exact hrpos
        · calc ‖π ^ (i0 : ℕ) * ((i : ℕ).choose i0 : K)‖ * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i)
              ≤ levelRadius p n ^ (i0 : ℕ) * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i) :=
                mul_le_mul_of_nonneg_right (hcoef i i0) (oneVarGaussNorm_nonneg _)
            _ < levelRadius p n ^ (i0 : ℕ) * M :=
                mul_lt_mul_of_pos_left (hgt i hlt) (pow_pos hr0 _)
      by_cases hne : (Finset.univ.erase i0).Nonempty
      · set C := (Finset.univ.erase i0).sup' hne (fun i => polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ))
          ((π ^ (i0 : ℕ) * ((i : ℕ).choose i0 : K)) • f i)) with hC
        have hCle : C < levelRadius p n ^ (i0 : ℕ) * M := by
          rw [hC, Finset.sup'_lt_iff]; exact hterm
        have hC0 : 0 ≤ C := by
          obtain ⟨i, hi⟩ := hne
          exact (oneVarGaussNorm_nonneg _).trans (Finset.le_sup' (fun i : Fin (p ^ (n + 1)) => polyradiusGaussNorm
            (fun _ : Fin 1 => (1 : ℝ)) ((π ^ (i0 : ℕ) * ((i : ℕ).choose i0 : K)) • f i)) hi)
        refine lt_of_le_of_lt (oneVarGaussNorm_sum_le zero_le_one _ _
          (fun i _ => smul_tate _ (hf i)) hC0 fun i hi => ?_) hCle
        exact Finset.le_sup' (fun i : Fin (p ^ (n + 1)) => polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ))
          ((π ^ (i0 : ℕ) * ((i : ℕ).choose i0 : K)) • f i)) hi
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hB, hne, Finset.sum_empty]
        unfold polyradiusGaussNorm; rw [gaussNorm_zero _ _ norm_zero]; exact hrpos
    have hAt : A ∈ tateAlgebraEqualRadius K 1 1 := smul_tate _ (hf i0)
    have hBt : B ∈ tateAlgebraEqualRadius K 1 1 := Subring.sum_mem _ fun i _ => smul_tate _ (hf i)
    have hAle : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) A ≤
        max (polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (A + B))
          (polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (-B)) := by
      have := oneVarGaussNorm_add_le_max zero_le_one (add_mem hAt hBt) (neg_mem hBt)
      rwa [add_neg_cancel_right] at this
    have hnB : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (-B) = polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) B :=
      gaussNorm_neg _ _ (fun x => norm_neg x) B
    rw [hnB, hAeq] at hAle
    have hAB : levelRadius p n ^ (i0 : ℕ) * M ≤ polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (A + B) := by
      rcases le_max_iff.1 hAle with h | h
      · exact h
      · exact absurd h (not_le.2 hBlt)
    have hpow : levelRadius p n ^ (p ^ (n + 1) - 1) ≤ levelRadius p n ^ (i0 : ℕ) :=
      pow_le_pow_of_le_one hr0.le hr1.le (by have := i0.2; omega)
    calc levelRadius p n ^ (p ^ (n + 1) - 1) * M ≤ levelRadius p n ^ (i0 : ℕ) * M :=
          mul_le_mul_of_nonneg_right hpow hM0
      _ ≤ polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (binomialBasisChange π _ f i0) := by rw [hsplit]; exact hAB
      _ ≤ _ := le_ciSup hbdd2 i0
  ·
    apply ciSup_le
    intro j
    refine oneVarGaussNorm_sum_le zero_le_one _ _ (fun i _ => smul_tate _ (hf i)) hM0
      fun i _ => ?_
    rw [oneVarGaussNorm_smul]
    calc ‖π ^ (j : ℕ) * ((i : ℕ).choose j : K)‖ * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i)
        ≤ 1 * M := mul_le_mul ((hcoef i j).trans (pow_le_one₀ hr0.le hr1.le)) (hfi i)
          (oneVarGaussNorm_nonneg _) zero_le_one
      _ = M := one_mul M

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
