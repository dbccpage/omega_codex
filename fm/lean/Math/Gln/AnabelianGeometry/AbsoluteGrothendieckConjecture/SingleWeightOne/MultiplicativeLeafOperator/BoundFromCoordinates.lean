import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.ActionMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Surjectivity.RootElements

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultivariableSenOperator.Leaf
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
variable {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L)

theorem monomial_mem_tateAlgebraEqualRadius (r : ℝ) (I : Fin S.g →₀ ℕ) (a : Cp) :
    (monomial I a : S.PS) ∈ tateAlgebraEqualRadius Cp S.g r :=
  isRestricted_monomial _ I a

theorem X_mem_tateAlgebraEqualRadius (r : ℝ) (i : Fin S.g) : (X i : S.PS) ∈ tateAlgebraEqualRadius Cp S.g r := by
  have := monomial_mem_tateAlgebraEqualRadius (S := S) r (Finsupp.single i 1) 1
  rwa [← X_def] at this

theorem C_mem_tateAlgebraEqualRadius (r : ℝ) (a : Cp) : (C a : S.PS) ∈ tateAlgebraEqualRadius Cp S.g r :=
  isRestricted_C _ a

theorem leaf_jt_zero {n : ℕ} (hn : L.n0 ≤ n) : Y.jt n 0 = 0 := by
  have := Y.jt_C n hn 0
  rw [map_zero] at this
  rw [this, W4Base.mono, AddMonoidAlgebra.single_zero, map_zero]

theorem leaf_jt_one {n : ℕ} (hn : L.n0 ≤ n) : Y.jt n 1 = 1 := by
  have := Y.jt_C n hn 1
  rw [map_one] at this
  rw [this, mono_zero_one]

theorem leaf_jt_sum {n : ℕ} (hn : L.n0 ≤ n) {ι : Type*} (s : Finset ι) (F : ι → S.PS)
    (hF : ∀ i ∈ s, F i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    Y.jt n (∑ i ∈ s, F i) = ∑ i ∈ s, Y.jt n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, leaf_jt_zero Y hn]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : ∑ i ∈ s, F i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
      Subring.sum_mem _ fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [Y.jt_add n hn _ (hF a (Finset.mem_insert_self a s)) _ hs,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

theorem leaf_jt_prod {n : ℕ} (hn : L.n0 ≤ n) {ι : Type*} (s : Finset ι) (F : ι → S.PS)
    (hF : ∀ i ∈ s, F i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    Y.jt n (∏ i ∈ s, F i) = ∏ i ∈ s, Y.jt n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, leaf_jt_one Y hn]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs : ∏ i ∈ s, F i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
      Subring.prod_mem _ fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [Y.jt_mul n hn _ (hF a (Finset.mem_insert_self a s)) _ hs,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

theorem leaf_jt_pow {n : ℕ} (hn : L.n0 ≤ n) (f : S.PS) (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (k : ℕ) : Y.jt n (f ^ k) = Y.jt n f ^ k := by
  have := leaf_jt_prod Y hn (Finset.range k) (fun _ => f) (fun _ _ => hf)
  simpa using this

theorem monomial_eq_C_mul_prod_X_pow (I : Fin S.g →₀ ℕ) (a : Cp) :
    (monomial I a : S.PS) = C a * ∏ i, (X i : S.PS) ^ I i := by
  rw [← Finsupp.prod_fintype I (fun i k => (X i : S.PS) ^ k) (fun _ => pow_zero _),
    ← MvPowerSeries.monomial_one_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add,
    mul_one]

theorem leaf_jt_monomial {n : ℕ} (hn : L.n0 ≤ n) (I : Fin S.g →₀ ℕ) (a : Cp) :
    Y.jt n (monomial I a) = S.mono 0 (C a) * ∏ i, Y.jt n (X i) ^ I i := by
  have hX : ∀ i, (X i : S.PS) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun i => X_mem_tateAlgebraEqualRadius _ i
  rw [monomial_eq_C_mul_prod_X_pow, Y.jt_mul n hn _ (C_mem_tateAlgebraEqualRadius _ a) _
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hX i) _), Y.jt_C n hn,
    leaf_jt_prod Y hn _ _ (fun i _ => Subring.pow_mem _ (hX i) _)]
  congr 1
  exact Finset.prod_congr rfl fun i _ => leaf_jt_pow Y hn _ (hX i) _

theorem snorm_prod_pow_le_and_mem (y : Fin S.g → S.Ainf) (hy : ∀ i, y i ∈ tateRepresentableSubring S) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hyρ : ∀ i, S.snorm (y i) ≤ ρ) (k : Fin S.g → ℕ) (s : Finset (Fin S.g)) :
    S.snorm (∏ i ∈ s, y i ^ k i) ≤ ∏ i ∈ s, ρ ^ k i ∧ (∏ i ∈ s, y i ^ k i) ∈ tateRepresentableSubring S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ⟨(tate_snorm_le_qnorm S 1).trans (qnorm_one_le S), one_mem _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hpa : y a ^ k a ∈ tateRepresentableSubring S := pow_mem (hy a) _
    have hsa : S.snorm (y a ^ k a) ≤ ρ ^ k a := by
      rcases Nat.eq_zero_or_pos (k a) with hk | hk
      · rw [hk, pow_zero, pow_zero]
        exact (tate_snorm_le_qnorm S 1).trans (qnorm_one_le S)
      · rw [snorm_pow S (hy a) hk]
        exact pow_le_pow_left₀ (snorm_nonneg S _) (hyρ a) _
    refine ⟨(snorm_mul_le S hpa ih.2).trans ?_, mul_mem hpa ih.2⟩
    exact mul_le_mul hsa ih.1 (snorm_nonneg S _) (pow_nonneg hρ _)

theorem finsupp_prod_const_pow_eq_prod₂ (ρ : ℝ) (I : Fin S.g →₀ ℕ) :
    I.prod (fun _ k => ρ ^ k) = ∏ i, ρ ^ I i :=
  Finsupp.prod_fintype I _ (fun _ => pow_zero _)

theorem snorm_jt_le_polyradiusGaussNorm_of_X {n : ℕ} (hn : L.n0 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hX : ∀ i, S.snorm (Y.jt n (X i)) ≤ ρ) (f : S.PS)
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hfρ : f ∈ tateAlgebraEqualRadius Cp S.g ρ) :
    S.snorm (Y.jt n f) ≤ polyradiusGaussNorm (fun _ : Fin S.g => ρ) f := by
  classical
  set A := polyradiusGaussNorm (fun _ : Fin S.g => ρ) f with hA
  have hA0 : 0 ≤ A := MvPowerSeries.gaussNorm_nonneg _ _ _ (fun a => norm_nonneg a)
  have hgA : ∀ I : Fin S.g →₀ ℕ, ‖coeff I f‖ * ∏ i, ρ ^ I i ≤ A := by
    intro I
    rw [← finsupp_prod_const_pow_eq_prod₂]
    exact MvPowerSeries.le_gaussNorm _ _ _ (Filter.Tendsto.bddAbove_range_of_cofinite hfρ) I
  have hXR : ∀ i, Y.jt n (X i) ∈ tateRepresentableSubring S := fun i =>
    A_le_R0 S n (Y.levelRestriction_mem₂ n hn _ (X_mem_tateAlgebraEqualRadius _ i))
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hfin : {I : Fin S.g →₀ ℕ | ¬ (‖coeff I f‖ * I.prod (fun _ k => Y.rho n ^ k) < ε / 2)}.Finite :=
    Filter.eventually_cofinite.1 (hf.eventually (gt_mem_nhds (half_pos hε)))
  set Fs := hfin.toFinset with hFs
  set N := ∑ I ∈ Fs, I.degree with hN
  have hbox : ∀ I ∈ Fs, I ∈ exponentBoxIic (m := S.g) N := by
    intro I hI
    apply mem_exponentBoxIic_of_degree_le
    rw [hN]
    exact Finset.single_le_sum (f := fun J => J.degree) (fun _ _ => Nat.zero_le _) hI
  set P : S.PS := ∑ I ∈ exponentBoxIic (m := S.g) N, monomial I (coeff I f) with hP
  have hPt : ∀ r, P ∈ tateAlgebraEqualRadius Cp S.g r := fun r =>
    Subring.sum_mem _ fun I _ => monomial_mem_tateAlgebraEqualRadius r I _
  have hcoeffP : ∀ J, coeff J P = if J ∈ exponentBoxIic (m := S.g) N then coeff J f else 0 := by
    intro J
    rw [hP, map_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq]
  have hjP : S.snorm (Y.jt n P) ≤ A := by
    rw [hP, leaf_jt_sum Y hn _ _ (fun I _ => monomial_mem_tateAlgebraEqualRadius _ I _)]
    refine (snorm_sum_le S _ _ (fun I _ => A_le_R0 S n
      (Y.levelRestriction_mem₂ n hn _ (monomial_mem_tateAlgebraEqualRadius _ I _))) hA0 (fun I _ => ?_)).1
    rw [leaf_jt_monomial Y hn, snorm_mono_C_mul]
    have hp := snorm_prod_pow_le_and_mem (fun i => Y.jt n (X i)) hXR hρ hX (fun i => I i) Finset.univ
    exact (mul_le_mul_of_nonneg_left hp.1 (norm_nonneg _)).trans (hgA I)
  have htail : S.snorm (Y.jt n (f - P)) ≤ ε / 2 := by
    refine (Y.levelRestriction_norm n hn _ (sub_mem hf (hPt _))).trans ?_
    unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
    refine Real.iSup_le (fun J => ?_) (half_pos hε).le
    simp only [map_sub, hcoeffP]
    split_ifs with hJ
    · simp only [sub_self, norm_zero, zero_mul]; exact (half_pos hε).le
    · simp only [sub_zero]
      have hJF : J ∉ Fs := fun hh => hJ (hbox J hh)
      rw [hFs, Set.Finite.mem_toFinset] at hJF
      simp only [Set.mem_setOf_eq, not_not] at hJF
      exact hJF.le
  have e : Y.jt n f = Y.jt n P + Y.jt n (f - P) := by
    rw [← Y.jt_add n hn _ (hPt _) _ (sub_mem hf (hPt _)), add_sub_cancel]
  rw [e]
  have hR1 := A_le_R0 S n (Y.levelRestriction_mem₂ n hn _ (hPt _))
  have hR2 := A_le_R0 S n (Y.levelRestriction_mem₂ n hn _ (sub_mem hf (hPt _)))
  refine lt_of_le_of_lt ((snorm_add_le S hR1 hR2).trans (max_le_max hjP htail)) ?_
  rcases le_total A (ε / 2) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
