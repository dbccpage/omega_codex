import Gln.ForMathlib.Algebra.ClassicalGroups.LittlewoodRichardson.Proof.Rows
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ForMathlib.NumberTheory.SphericalFunctions.CauchyMatrix

open Finset MvPolynomial

namespace Science.SphericalFunctions

open ClassicalGroups.LR (card_eq_sum colLen_le_iff)

variable {A : Type*} [CommRing A] {n : ℕ}

private theorem antitone_rowLen (μ : YoungDiagram) : Antitone fun i : Fin n => μ.rowLen i :=
  fun _ _ h => μ.rowLen_anti _ _ h

private theorem bijOn_rowLen (n d : ℕ) :
    Set.BijOn (fun (μ : YoungDiagram) (i : Fin n) => μ.rowLen i)
      {μ | μ.card = d ∧ μ.colLen 0 ≤ n} (partitions n d) := by
  refine ⟨fun μ hμ => mem_partitions.2 ⟨(Fin.sum_univ_eq_sum_range ..).trans
    ((card_eq_sum hμ.2).symm.trans hμ.1), antitone_rowLen μ⟩, fun μ hμ ν hν h => ?_, fun l hl => ?_⟩
  · have key (i : ℕ) : μ.rowLen i = ν.rowLen i := by
      by_cases hi : i < n
      · exact congrFun h ⟨i, hi⟩
      · rw [colLen_le_iff.1 (hμ.2.trans (not_lt.1 hi)), colLen_le_iff.1 (hν.2.trans (not_lt.1 hi))]
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, key]
  · obtain ⟨hd, hl⟩ := mem_partitions.1 hl
    have hs : (List.ofFn l).SortedGE := List.sortedGE_ofFn_iff.2 hl
    have h1 : (fun i : Fin n => (YoungDiagram.ofRowLens _ hs).rowLen i) = l := funext fun i => by
      simpa using YoungDiagram.rowLen_ofRowLens (hw := hs) ⟨i, by simp⟩
    have h2 : (YoungDiagram.ofRowLens _ hs).colLen 0 ≤ n := by
      by_contra! h
      simpa [YoungDiagram.mem_ofRowLens] using YoungDiagram.mem_iff_lt_colLen.2 h
    refine ⟨_, ⟨?_, h2⟩, h1⟩
    rw [card_eq_sum h2, ← Fin.sum_univ_eq_sum_range, ← hd]
    exact sum_congr rfl fun i _ => congrFun h1 i

private theorem hallLittlewoodB_eq (t : A) {μ : YoungDiagram} (h : μ.colLen 0 ≤ n) :
    hallLittlewoodB t μ = tupleB t fun i : Fin n => μ.rowLen i := by
  refine prod_congr ?_ fun k hk => ?_
  · ext k
    simp only [YoungDiagram.rowLens, List.mem_toFinset, List.mem_map, List.mem_range, mem_erase,
      mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨mt colLen_le_iff.2 hi.not_ge, ⟨i, hi.trans_le h⟩, rfl⟩
    · rintro ⟨hk, i, rfl⟩
      exact ⟨i, not_le.1 (mt colLen_le_iff.1 hk), rfl⟩
  · congr 2
    have h1 : μ.rowLens.count k = #{i ∈ range (μ.colLen 0) | μ.rowLen i = k} := by
      rw [YoungDiagram.rowLens]
      induction μ.colLen 0 with
      | zero => simp
      | succ c ih =>
        rw [List.range_succ, List.map_append, List.count_append, ih, range_add_one, filter_insert]
        split_ifs with hc <;> simp [hc]
    rw [h1]
    symm
    refine card_bij (fun i _ => i.val) (fun i hi => ?_) (fun _ _ _ _ => Fin.ext) fun i hi => ?_
    · have : μ.rowLen i = k := (mem_filter.1 hi).2
      exact mem_filter.2
        ⟨mem_range.2 (not_le.1 (mt colLen_le_iff.1 (this ▸ (mem_erase.1 hk).1))), this⟩
    · obtain ⟨h2, h3⟩ := mem_filter.1 hi
      exact ⟨⟨i, (mem_range.1 h2).trans_le h⟩, mem_filter.2 ⟨mem_univ _, h3⟩, rfl⟩

private def CauchyAt (t : A) (n m : ℕ) : Prop :=
  ∀ (x : Fin n → A) (y : Fin m → A) (d : ℕ), ∑ᶠ μ ∈ {μ : YoungDiagram | μ.card = d},
    eval x (hallLittlewoodP n t μ) * eval y (hallLittlewoodQ m t μ) =
      PowerSeries.coeff d (∏ i, ∏ j, factorSeries t (x i * y j))

private theorem cauchyAt_self (t : A) (n : ℕ) : CauchyAt t n n := fun x y d => by
  rw [coeff_prod_prod_eq_sum_partitions, ← finsum_mem_coe_finset,
    ← finsum_mem_eq_of_bijOn _ (bijOn_rowLen n d) (f := fun μ =>
      eval x (hallLittlewoodP n t μ) * eval y (hallLittlewoodQ n t μ))]
  · refine finsum_mem_inter_support_eq' _ _ _ fun μ hμ => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    by_contra hc
    exact hμ (by simp [hallLittlewoodP, hc])
  · intro μ hμ
    simp [hallLittlewoodQ, hallLittlewoodP, hμ.2, hallLittlewoodB_eq t hμ.2]

private theorem eval_snoc_zero (t : A) (x : Fin n → A) (μ : YoungDiagram) :
    eval (Fin.snoc x 0) (hallLittlewoodP (n + 1) t μ) = eval x (hallLittlewoodP n t μ) := by
  rw [← aeval_snoc_zero_hallLittlewoodP (n := n), ← coe_aeval_eq_eval x,
    ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f : Fin (n + 1) → A => aeval f (hallLittlewoodP (n + 1) t μ)) (funext fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

private theorem cauchyAt (t : A) (n m : ℕ) : CauchyAt t n m := by
  have h1 (n m : ℕ) (h : CauchyAt t (n + 1) m) : CauchyAt t n m := fun x y d => by
    simpa [eval_snoc_zero, Fin.prod_univ_castSucc, factorSeries_zero] using h (Fin.snoc x 0) y d
  have h2 (n m : ℕ) (h : CauchyAt t n (m + 1)) : CauchyAt t n m := fun x y d => by
    simpa [hallLittlewoodQ, eval_snoc_zero, Fin.prod_univ_castSucc, factorSeries_zero] using
      h x (Fin.snoc y 0) d
  rcases le_total n m with h | h
  · exact Nat.decreasingInduction (motive := fun k _ => CauchyAt t k m) (fun k _ => h1 k m)
      (cauchyAt_self t m) h
  · exact Nat.decreasingInduction (motive := fun k _ => CauchyAt t n k) (fun k _ => h2 n k)
      (cauchyAt_self t n) h

theorem cauchy_powerSeries {m : ℕ} (t : A) (x : Fin n → A) (y : Fin m → A) :
    (PowerSeries.mk fun d => ∑ᶠ μ ∈ {μ : YoungDiagram | μ.card = d},
        eval x (hallLittlewoodP n t μ) * eval y (hallLittlewoodQ m t μ)) =
      ∏ i, ∏ j, (1 - PowerSeries.C (t * x i * y j) * PowerSeries.X) *
        PowerSeries.invOfUnit (1 - PowerSeries.C (x i * y j) * PowerSeries.X) 1 := by
  ext d
  rw [PowerSeries.coeff_mk, cauchyAt t n m x y d]
  simp only [invOfUnit_eq_mk, factorSeries_eq, mul_assoc]

section Collapse

variable {σ : Type*} {w : σ → ℕ}

private noncomputable def collapse (w : σ → ℕ) (F : PowerSeries (MvPolynomial σ A)) :
    MvPowerSeries σ A :=
  fun e => coeff e (PowerSeries.coeff (Finsupp.weight w e) F)

private theorem coeff_collapse (F : PowerSeries (MvPolynomial σ A)) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (collapse w F) = coeff e (PowerSeries.coeff (Finsupp.weight w e) F) :=
  rfl

private theorem collapse_mul {F G : PowerSeries (MvPolynomial σ A)} (hF : IsGradedSeries w F)
    (hG : IsGradedSeries w G) : collapse w (F * G) = collapse w F * collapse w G := by
  classical
  ext e
  simp only [coeff_collapse, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul, coeff_sum, coeff_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_eq_single_of_mem (Finsupp.weight w p.1, Finsupp.weight w p.2)]
  · exact mem_antidiagonal.2 (by rw [← map_add, mem_antidiagonal.1 hp])
  · intro q _ hq
    by_contra h
    exact hq (Prod.ext (hF _ (left_ne_zero_of_mul h)).symm (hG _ (right_ne_zero_of_mul h)).symm)

private theorem collapse_one : collapse w (1 : PowerSeries (MvPolynomial σ A)) = 1 := by
  classical
  ext e
  rw [coeff_collapse, PowerSeries.coeff_one, MvPowerSeries.coeff_one]
  by_cases he : e = 0
  · simp [he]
  · split_ifs <;> simp [coeff_one, Ne.symm he]

private theorem collapse_prod {ι : Type*} (s : Finset ι) {F : ι → PowerSeries (MvPolynomial σ A)}
    (hF : ∀ i, IsGradedSeries w (F i)) :
    IsGradedSeries w (∏ i ∈ s, F i) ∧ collapse w (∏ i ∈ s, F i) = ∏ i ∈ s, collapse w (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨IsGradedSeries.one w, collapse_one⟩
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, collapse_mul (hF a) ih.1, ih.2]
    exact ⟨(hF a).mul ih.1, rfl⟩

private theorem collapse_one_sub {a : MvPolynomial σ A} (ha : IsWeightedHomogeneous w a 1) :
    IsGradedSeries w (1 - PowerSeries.C a * PowerSeries.X) ∧
      collapse w (1 - PowerSeries.C a * PowerSeries.X) = 1 - (a : MvPowerSeries σ A) := by
  refine ⟨fun d => ?_, ?_⟩
  · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    refine (IsGradedSeries.one w d).sub ?_
    split_ifs with h
    · simpa [h] using ha
    · simpa using isWeightedHomogeneous_zero A w d
  · ext e
    rw [← collapse_one (w := w), map_sub, coeff_collapse, coeff_collapse, map_sub, CompatibilityTheory.MvPolynomial.coeff_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, CompatibilityTheory.MvPolynomial.coeff_coe]
    split_ifs with h
    · rw [mul_one]
    · (first | (unfold MvPolynomial.coeff at *; (rw [mul_zero, CompatibilityTheory.MvPolynomial.coeff_zero, ha.coeff_eq_zero e h])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [mul_zero, CompatibilityTheory.MvPolynomial.coeff_zero, ha.coeff_eq_zero e h])) | ((first | rewrite [mul_zero] | (unfold MvPolynomial.coeff; rewrite [mul_zero]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [mul_zero]) | (have hh_ := mul_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @mul_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [mul_zero] | simp only [mul_zero] | skip); (first | rewrite [CompatibilityTheory.MvPolynomial.coeff_zero] | (unfold MvPolynomial.coeff; rewrite [CompatibilityTheory.MvPolynomial.coeff_zero]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [CompatibilityTheory.MvPolynomial.coeff_zero]) | (have hh_ := CompatibilityTheory.MvPolynomial.coeff_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @CompatibilityTheory.MvPolynomial.coeff_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [CompatibilityTheory.MvPolynomial.coeff_zero] | simp only [CompatibilityTheory.MvPolynomial.coeff_zero] | skip); (first | rewrite [ha.coeff_eq_zero e h] | (unfold MvPolynomial.coeff; rewrite [ha.coeff_eq_zero e h]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [ha.coeff_eq_zero e h]) | (have hh_ := ha.coeff_eq_zero e h; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @ha.coeff_eq_zero e h; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [ha.coeff_eq_zero e h] | simp only [ha.coeff_eq_zero e h] | skip); (try with_reducible rfl)))

private theorem collapse_factorSeries (t : A) {a : MvPolynomial σ A}
    (ha : IsWeightedHomogeneous w a 1)
    (h0 : MvPowerSeries.constantCoeff (a : MvPowerSeries σ A) = 0) :
    collapse w (factorSeries (C t) a) = (1 - MvPowerSeries.C t * (a : MvPowerSeries σ A)) *
      MvPowerSeries.invOfUnit (1 - (a : MvPowerSeries σ A)) 1 := by
  have hg : IsGradedSeries w (PowerSeries.mk fun k => a ^ k) := fun d => by
    simpa using ha.pow d
  have h1 := collapse_mul hg (collapse_one_sub ha).1
  rw [mk_pow_mul, collapse_one, (collapse_one_sub ha).2] at h1
  have h2 := MvPowerSeries.mul_invOfUnit (1 - (a : MvPowerSeries σ A)) 1 (by simp [h0])
  rw [factorSeries_eq, collapse_mul (collapse_one_sub (ha.C_mul t)).1 hg,
    (collapse_one_sub (ha.C_mul t)).2, MvPolynomial.coe_mul, coe_C]
  congr 1
  linear_combination -MvPowerSeries.invOfUnit (1 - (a : MvPowerSeries σ A)) 1 * h1 -
    collapse w (PowerSeries.mk fun k => a ^ k) * h2

end Collapse

private theorem eval_X_comp_hallLittlewoodP {σ : Type*} (f : Fin n → σ) (t : A) (μ : YoungDiagram) :
    eval (fun i => X (f i)) (hallLittlewoodP n (C t : MvPolynomial σ A) μ) =
      rename f (hallLittlewoodP n t μ) := by
  unfold hallLittlewoodP
  split_ifs
  · rw [← map_hallLittlewood C, eval_map, rename_eq_aeval]
    rfl
  · simp

private theorem hallLittlewoodP_isHomogeneous (t : A) (μ : YoungDiagram) :
    (hallLittlewoodP n t μ).IsHomogeneous μ.card := by
  unfold hallLittlewoodP
  split_ifs with h
  · rw [card_eq_sum h, ← Fin.sum_univ_eq_sum_range]
    exact hallLittlewood_isHomogeneous t (antitone_rowLen μ)
  · exact isHomogeneous_zero _ _ _

open scoped MvPowerSeries.WithPiTopology in
theorem cauchy_hasSum [TopologicalSpace A] (n m : ℕ) (t : A) :
    HasSum
      (fun μ : YoungDiagram =>
        ((rename Sum.inl (hallLittlewoodP n t μ) * rename Sum.inr (hallLittlewoodQ m t μ) :
          MvPolynomial (Fin n ⊕ Fin m) A) : MvPowerSeries (Fin n ⊕ Fin m) A))
      (∏ i, ∏ j, (1 - MvPowerSeries.C t * MvPowerSeries.X (.inl i) * MvPowerSeries.X (.inr j)) *
        MvPowerSeries.invOfUnit (1 - MvPowerSeries.X (.inl i) * MvPowerSeries.X (.inr j)) 1) := by
  classical
  let w : Fin n ⊕ Fin m → ℕ := Sum.elim 0 1
  have ha (i j) : IsWeightedHomogeneous w
      (X (.inl i) * X (.inr j) : MvPolynomial (Fin n ⊕ Fin m) A) 1 :=
    (isWeightedHomogeneous_X A w _).mul (isWeightedHomogeneous_X A w _)
  have hg (i j) := isGradedSeries_factorSeries t (ha i j)
  have h1 := (collapse_prod univ fun i => (collapse_prod univ (hg i)).1).2
  simp only [(collapse_prod univ (hg _)).2, collapse_factorSeries t (ha _ _) (by simp),
    MvPolynomial.coe_mul, coe_X, ← mul_assoc] at h1
  rw [← h1, MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro e
  set d := Finsupp.weight w e with hd
  have hfin : {μ : YoungDiagram | μ.card = d ∧ μ.colLen 0 ≤ n}.Finite :=
    Set.Finite.of_finite_image ((bijOn_rowLen n d).image_eq ▸ finite_toSet _)
      (bijOn_rowLen n d).injOn
  have h2 := cauchyAt (C t : MvPolynomial (Fin n ⊕ Fin m) A) n m (fun i => X (.inl i))
    (fun j => X (.inr j)) d
  have hB (μ) : hallLittlewoodB (C t : MvPolynomial (Fin n ⊕ Fin m) A) μ =
      C (hallLittlewoodB t μ) := by simp [hallLittlewoodB]
  simp only [hallLittlewoodQ, map_mul, eval_C, eval_X_comp_hallLittlewoodP, hB] at h2
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := hfin.toFinset)] at h2
  · rw [coeff_collapse, ← hd, ← h2, CompatibilityTheory.MvPolynomial.coeff_sum]
    simp only [CompatibilityTheory.MvPolynomial.coeff_coe, hallLittlewoodQ, map_mul, rename_C]
    refine hasSum_sum_of_ne_finset_zero fun μ hμ => ?_
    by_cases hc : μ.colLen 0 ≤ n
    · have h3 : IsWeightedHomogeneous w (rename Sum.inl (hallLittlewoodP n t μ)) 0 := by
        intro e he
        obtain ⟨u, rfl, -⟩ := CompatibilityTheory.MvPolynomial.coeff_rename_ne_zero _ _ _ he
        simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj Sum.inl_injective, w]
      have h4 : IsWeightedHomogeneous w (rename Sum.inr (hallLittlewoodP m t μ)) μ.card := by
        intro e he
        obtain ⟨u, rfl, hu⟩ := CompatibilityTheory.MvPolynomial.coeff_rename_ne_zero _ _ _ he
        simpa [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj Sum.inr_injective, w] using
          hallLittlewoodP_isHomogeneous t μ hu
      refine (h3.mul (h4.C_mul _)).coeff_eq_zero e fun h => hμ ?_
      simpa [hc] using (hd.trans h).symm
    · simp [hallLittlewoodP, hc]
  · ext μ
    simp only [Set.mem_inter_iff, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    refine and_congr_left fun hμ => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    by_contra hc
    exact hμ (by simp [hallLittlewoodP, hc])

end Science.SphericalFunctions
