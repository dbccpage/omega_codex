import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Surjectivity.RootElements

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem qnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → S.Ainf)
    (hf : ∀ i ∈ s, f i ∈ tateRepresentableSubring S) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ i ∈ s, S.qnorm (f i) ≤ M) :
    S.qnorm (∑ i ∈ s, f i) ≤ M ∧ (∑ i ∈ s, f i) ∈ tateRepresentableSubring S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty, qnorm_zero]; exact hM, zero_mem _⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfM i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    exact ⟨(qnorm_add_le S (tateRepresentableSubring_rep S hfa) (tateRepresentableSubring_rep S h2)).trans
      (max_le (hfM a (Finset.mem_insert_self a s)) h1), add_mem hfa h2⟩

theorem qnorm_pow_le {x : S.Ainf} (hx : x ∈ tateRepresentableSubring S) (m : ℕ) :
    S.qnorm (x ^ m) ≤ S.qnorm x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact qnorm_one_le S
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (qnorm_mul_le S (tateRepresentableSubring_rep S (pow_mem hx m)) (tateRepresentableSubring_rep S hx)).trans
      (mul_le_mul_of_nonneg_right ih (zero_le_qnorm S x))

theorem qnorm_geom {x : S.Ainf} (hx : x ∈ tateRepresentableSubring S) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : S.snorm x < ρ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ m, S.qnorm (x ^ m) ≤ D * ρ ^ m := by
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (show (⨅ k : ℕ, S.qnorm (x ^ (k + 1)) ^
    (1 / ((k : ℝ) + 1))) < ρ from hs)
  set K := k + 1 with hK
  have hq0 := zero_le_qnorm S (x ^ K)
  have hK1 : (1 : ℝ) / ((k : ℝ) + 1) = ((K : ℕ) : ℝ)⁻¹ := by rw [hK]; push_cast; ring
  rw [hK1] at hk
  have hxK : S.qnorm (x ^ K) ≤ ρ ^ K := by
    have := pow_le_pow_left₀ (Real.rpow_nonneg hq0 _) hk.le K
    rwa [Real.rpow_inv_natCast_pow hq0 (by omega)] at this
  set D : ℝ := ∑ r ∈ Finset.range K, S.qnorm (x ^ r) / ρ ^ r with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun r _ =>
    div_nonneg (zero_le_qnorm S _) (pow_nonneg hρ.le _)
  refine ⟨D, hD0, fun m => ?_⟩
  have hm : m = K * (m / K) + m % K := (Nat.div_add_mod m K).symm
  have hr : m % K < K := Nat.mod_lt _ (by omega)
  have hterm : S.qnorm (x ^ (m % K)) ≤ D * ρ ^ (m % K) := by
    have h1 : S.qnorm (x ^ (m % K)) / ρ ^ (m % K) ≤ D :=
      Finset.single_le_sum (f := fun r => S.qnorm (x ^ r) / ρ ^ r)
        (fun r _ => div_nonneg (zero_le_qnorm S _) (pow_nonneg hρ.le _))
        (Finset.mem_range.2 hr)
    rwa [div_le_iff₀ (pow_pos hρ _)] at h1
  rw [hm, pow_add, pow_mul]
  calc S.qnorm ((x ^ K) ^ (m / K) * x ^ (m % K))
      ≤ S.qnorm ((x ^ K) ^ (m / K)) * S.qnorm (x ^ (m % K)) :=
        qnorm_mul_le S (tateRepresentableSubring_rep S (pow_mem (pow_mem hx _) _))
          (tateRepresentableSubring_rep S (pow_mem hx _))
    _ ≤ (ρ ^ K) ^ (m / K) * (D * ρ ^ (m % K)) := by
        apply mul_le_mul _ hterm (zero_le_qnorm S _) (pow_nonneg (pow_nonneg hρ.le _) _)
        exact (qnorm_pow_le S (pow_mem hx K) _).trans (pow_le_pow_left₀ hq0 hxK _)
    _ = D * ρ ^ (K * (m / K) + m % K) := by
        rw [← pow_mul, ← mul_assoc, mul_comm (ρ ^ (K * (m / K))) D, mul_assoc, ← pow_add]

theorem snorm_one_le : S.snorm 1 ≤ 1 :=
  (tate_snorm_le_qnorm S 1).trans (qnorm_one_le S)

theorem snorm_prod_le {ι : Type*} (s : Finset ι) (y : ι → S.Ainf) (k : ι → ℕ)
    (hy : ∀ i ∈ s, y i ∈ tateRepresentableSubring S) :
    S.snorm (∏ i ∈ s, y i ^ k i) ≤ ∏ i ∈ s, S.snorm (y i) ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact snorm_one_le S
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hya := hy a (Finset.mem_insert_self a s)
    have hrest : ∏ i ∈ s, y i ^ k i ∈ tateRepresentableSubring S :=
      prod_mem fun i hi => pow_mem (hy i (Finset.mem_insert_of_mem hi)) _
    have hpow : S.snorm (y a ^ k a) ≤ S.snorm (y a) ^ k a := by
      rcases Nat.eq_zero_or_pos (k a) with h0 | h0
      · rw [h0, pow_zero, pow_zero]; exact snorm_one_le S
      · rw [snorm_pow S hya h0]
    calc S.snorm (y a ^ k a * ∏ i ∈ s, y i ^ k i)
        ≤ S.snorm (y a ^ k a) * S.snorm (∏ i ∈ s, y i ^ k i) :=
          snorm_mul_le S (pow_mem hya _) hrest
      _ ≤ S.snorm (y a) ^ k a * ∏ i ∈ s, S.snorm (y i) ^ k i :=
          mul_le_mul hpow (ih fun i hi => hy i (Finset.mem_insert_of_mem hi))
            (snorm_nonneg S _) (pow_nonneg (snorm_nonneg S _) _)

theorem qnorm_prod_le {ι : Type*} (s : Finset ι) (y : ι → S.Ainf) (k : ι → ℕ)
    (hy : ∀ i ∈ s, y i ∈ tateRepresentableSubring S) :
    S.qnorm (∏ i ∈ s, y i ^ k i) ≤ ∏ i ∈ s, S.qnorm (y i ^ k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact qnorm_one_le S
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hya := hy a (Finset.mem_insert_self a s)
    have hrest : ∏ i ∈ s, y i ^ k i ∈ tateRepresentableSubring S :=
      prod_mem fun i hi => pow_mem (hy i (Finset.mem_insert_of_mem hi)) _
    exact (qnorm_mul_le S (tateRepresentableSubring_rep S (pow_mem hya _)) (tateRepresentableSubring_rep S hrest)).trans
      (mul_le_mul_of_nonneg_left (ih fun i hi => hy i (Finset.mem_insert_of_mem hi))
        (zero_le_qnorm S _))

def boundedMultiIndexSet (g m : ℕ) : Finset (Fin g →₀ ℕ) :=
  (Finset.univ : Finset (Fin g)).finsupp fun _ => Finset.range (m + 1)

theorem mem_boundedMultiIndexSet_iff {g m : ℕ} {I : Fin g →₀ ℕ} : I ∈ boundedMultiIndexSet g m ↔ ∀ i, I i ≤ m := by
  rw [boundedMultiIndexSet, Finset.mem_finsupp_iff]
  simp [Nat.lt_succ_iff]

theorem boundedMultiIndexSet_mono {g m m' : ℕ} (h : m ≤ m') : boundedMultiIndexSet g m ⊆ boundedMultiIndexSet g m' := by
  intro I hI
  rw [mem_boundedMultiIndexSet_iff] at hI ⊢
  exact fun i => (hI i).trans h

theorem mem_T_deg {g : ℕ} (I : Fin g →₀ ℕ) : I ∈ boundedMultiIndexSet g (∑ i, I i) := by
  rw [mem_boundedMultiIndexSet_iff]
  intro i
  exact Finset.single_le_sum (f := fun j => I j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

def tailSupOutsideBox {g : ℕ} (w : (Fin g →₀ ℕ) → ℝ) (m : ℕ) : ℝ :=
  ⨆ I : Fin g →₀ ℕ, if I ∈ boundedMultiIndexSet g m then 0 else w I

theorem tailSupOutsideBox_prop {g : ℕ} (w : (Fin g →₀ ℕ) → ℝ) (hw0 : ∀ I, 0 ≤ w I)
    (hw : Tendsto w cofinite (𝓝 0)) :
    (∀ m, 0 ≤ tailSupOutsideBox w m) ∧ (∀ m I, I ∉ boundedMultiIndexSet g m → w I ≤ tailSupOutsideBox w m) ∧
      Tendsto (tailSupOutsideBox w) atTop (𝓝 0) := by
  classical
  have hbdd0 : BddAbove (Set.range w) := hw.bddAbove_range_of_cofinite
  obtain ⟨B, hB⟩ := hbdd0
  have hbdd : ∀ m, BddAbove (Set.range fun I => if I ∈ boundedMultiIndexSet g m then 0 else w I) := by
    intro m
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨I, rfl⟩
    dsimp only
    split_ifs
    · exact le_max_right _ _
    · exact (hB ⟨I, rfl⟩).trans (le_max_left _ _)
  have h0 : ∀ m, 0 ≤ tailSupOutsideBox w m := fun m =>
    Real.iSup_nonneg fun I => by split_ifs; exacts [le_rfl, hw0 I]
  refine ⟨h0, fun m I hI => ?_, ?_⟩
  · have := le_ciSup (hbdd m) I
    simp only [if_neg hI] at this
    exact this
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hfin : Set.Finite {I | ε / 2 ≤ w I} := by
      have := (Metric.tendsto_nhds.1 hw (ε / 2) (by linarith))
      rw [Filter.eventually_cofinite] at this
      refine this.subset fun I hI => ?_
      show ¬ dist (w I) 0 < ε / 2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw0 I), not_lt]
      exact hI
    set Fs : Finset (Fin g →₀ ℕ) := hfin.toFinset with hFs
    set N : ℕ := Fs.sup fun I => ∑ i, I i with hNdef
    have hN : ∀ I ∈ Fs, I ∈ boundedMultiIndexSet g N := by
      intro I hI
      have hle : (∑ i, I i) ≤ N := Finset.le_sup (f := fun I : Fin g →₀ ℕ => ∑ i, I i) hI
      exact boundedMultiIndexSet_mono hle (mem_T_deg I)
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 m)]
    refine lt_of_le_of_lt (Real.iSup_le (fun I => ?_) (by linarith)) (by linarith : ε / 2 < ε)
    split_ifs with hI
    · linarith
    · by_contra hc
      push Not at hc
      have hmem : I ∈ Fs := by rw [hFs, Set.Finite.mem_toFinset]; exact hc.le
      exact hI (boundedMultiIndexSet_mono hm (hN I hmem))

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
