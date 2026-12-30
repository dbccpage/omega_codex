import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Surjectivity.PartialSums
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness MvPowerSeries Filter
  Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem prod_univ_X_pow_eq_monomial {g : ℕ} (I : Fin g →₀ ℕ) :
    (∏ i, (X i : MvPowerSeries (Fin g) Cp) ^ (I i)) = monomial I 1 := by
  classical
  have h : ∀ s : Finset (Fin g), (∏ i ∈ s, (X i : MvPowerSeries (Fin g) Cp) ^ (I i)) =
      monomial (∑ i ∈ s, Finsupp.single i (I i)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [monomial_zero_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, mul_one]
  rw [h, Finsupp.univ_sum_single]

theorem mono_zero_C_mem_A (S : W4Base p Cp G) (n : ℕ) (c : Cp) : S.mono 0 (C c) ∈ S.A n ⊤ :=
  Subring.subset_closure ⟨0, zero_mem _, C c, ⟨MvPowerSeries.isRestricted_C _ _,
    fun _ => Subfield.mem_top _⟩, rfl⟩

theorem latticeQuotientReps_lat (S : W4Base p Cp G) {n : ℕ} {r : padicRationalSpace p S.h} (hr : r ∈ latticeQuotientReps S n) :
    r ∈ S.lat n := by
  obtain ⟨q, rfl⟩ := (mem_latticeQuotientReps_iff S).1 hr
  exact (q.out : ↥(S.lat n)).2

set_option maxHeartbeats 1600000 in
theorem restrictionBoundedLift_of_spectralBound (S : W4Base p Cp G) (hgh : S.g = S.h) :
    restrictionIdentities S hgh → binomialUnitLaws S hgh → restrictionSpectralBound S hgh → restrictionBoundedLift S hgh := by
  classical
  intro hk hua hkn hd hW hsd c n0 hOK n hn f hf
  obtain ⟨hadd, hmul, hC, -, -, hkua, -, -, -⟩ := hk hd n
  have hue := (hua hd).2.2.2.2.2.2
  set ρ : ℝ := radiusShiftUp (p := p) c n with hρdef
  have hρ0 : 0 < ρ := levelRadius_pos₄ p (n + c)
  have hk0 : ainfExpMapScaled S hgh n 0 = 0 := by
    have h := hadd 0 0; rw [add_zero] at h
    linear_combination -h
  have hk1 : ainfExpMapScaled S hgh n 1 = 1 := by
    have h := hC 1; rwa [map_one, mono_zero_one] at h
  have hksub : ∀ a b, ainfExpMapScaled S hgh n (a - b) = ainfExpMapScaled S hgh n a - ainfExpMapScaled S hgh n b := by
    intro a b; rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
  have hkpow : ∀ a (m : ℕ), ainfExpMapScaled S hgh n (a ^ m) = ainfExpMapScaled S hgh n a ^ m := by
    intro a m; induction m with
    | zero => rw [pow_zero, pow_zero, hk1]
    | succ m ih => rw [pow_succ, pow_succ, hmul, ih]
  have hkprod : ∀ (s : Finset (Fin S.g)) (y : Fin S.g → S.Ainf),
      ainfExpMapScaled S hgh n (∏ i ∈ s, y i) = ∏ i ∈ s, ainfExpMapScaled S hgh n (y i) := by
    intro s y; induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, hk1]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hmul, ih]
  have hksum : ∀ (s : Finset (Fin S.g →₀ ℕ)) (y : (Fin S.g →₀ ℕ) → S.Ainf),
      ainfExpMapScaled S hgh n (∑ I ∈ s, y I) = ∑ I ∈ s, ainfExpMapScaled S hgh n (y I) := by
    intro s y; induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, hk0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  set W : Fin S.g → S.Ainf := fun i => rootBasisMonomial S hgh n i - 1 with hWdef
  have hWA : ∀ i, W i ∈ S.A n ⊤ := fun i => sub_mem (rootBasisMonomial_mem S hgh n i) (one_mem _)
  have hWR : ∀ i, W i ∈ tateRepresentableSubring S := fun i => A_le_R0 S n (hWA i)
  have hWlt : ∀ i, S.snorm (W i) < ρ := fun i => snorm_rootBasisMonomial_sub_one_lt S hgh n c i (hOK.2.1 i)
  have hkW : ∀ i, ainfExpMapScaled S hgh n (W i) = X i := by
    intro i
    rw [hksub, hk1, rootBasisMonomial, hkua _ (e_lat0 S hgh i), hue i, add_sub_cancel_left]
  choose D hD0 hD using fun i => qnorm_geom S (hWR i) hρ0 (hWlt i)
  set DD : ℝ := ∏ i, D i with hDD
  have hDD0 : 0 ≤ DD := Finset.prod_nonneg fun i _ => hD0 i
  set WI : (Fin S.g →₀ ℕ) → S.Ainf := fun I => ∏ i, W i ^ (I i) with hWIdef
  have hWIA : ∀ I, WI I ∈ S.A n ⊤ := fun I => prod_mem fun i _ => pow_mem (hWA i) _
  have hWIR : ∀ I, WI I ∈ tateRepresentableSubring S := fun I => A_le_R0 S n (hWIA I)
  set wρ : (Fin S.g →₀ ℕ) → ℝ := fun I => ∏ i, ρ ^ (I i) with hwρdef
  have hwρ0 : ∀ I, 0 ≤ wρ I := fun I => Finset.prod_nonneg fun i _ => pow_nonneg hρ0.le _
  have hwρ : ∀ I : Fin S.g →₀ ℕ, I.prod ((fun _ : Fin S.g => ρ) · ^ ·) = wρ I := fun I =>
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
  have hqWI : ∀ I, S.qnorm (WI I) ≤ DD * wρ I := by
    intro I
    refine (qnorm_prod_le S Finset.univ W (fun i => I i) (fun i _ => hWR i)).trans ?_
    rw [hDD, hwρdef, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => zero_le_qnorm S _) (fun i _ => hD i (I i))
  have hsWI : ∀ I, S.snorm (WI I) ≤ wρ I := by
    intro I
    refine (snorm_prod_le S Finset.univ W (fun i => I i) (fun i _ => hWR i)).trans ?_
    exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (snorm_nonneg S _) _)
      (fun i _ => pow_le_pow_left₀ (snorm_nonneg S _) (hWlt i).le _)
  have hkWI : ∀ I, ainfExpMapScaled S hgh n (WI I) = monomial I 1 := by
    intro I
    rw [hWIdef, hkprod, ← prod_univ_X_pow_eq_monomial]
    exact Finset.prod_congr rfl fun i _ => by rw [hkpow, hkW]
  set a : (Fin S.g →₀ ℕ) → ℝ := fun I => ‖coeff I f‖ * wρ I with hadef
  have ha0 : ∀ I, 0 ≤ a I := fun I => mul_nonneg (norm_nonneg _) (hwρ0 I)
  have hfr : Tendsto a cofinite (𝓝 0) := by
    have h : MvPowerSeries.IsRestricted (fun _ : Fin S.g => ρ) f := hf
    unfold MvPowerSeries.IsRestricted at h
    simp_rw [hwρ] at h
    exact h
  set Gf : ℝ := polyradiusGaussNorm (fun _ : Fin S.g => ρ) f with hGf
  have hGf0 : 0 ≤ Gf := MvPowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _)
  have haG : ∀ I, a I ≤ Gf := by
    intro I
    have hb : MvPowerSeries.HasGaussNorm (fun x : Cp => ‖x‖) (fun _ : Fin S.g => ρ) f :=
      Filter.Tendsto.bddAbove_range_of_cofinite (show MvPowerSeries.IsRestricted _ f from hf)
    have := MvPowerSeries.le_gaussNorm _ _ _ hb I
    rw [hwρ] at this
    exact this
  obtain ⟨hδ0, hδ, hδt⟩ := tailSupOutsideBox_prop a ha0 hfr
  set δ : ℕ → ℝ := tailSupOutsideBox a with hδdef
  set xs : ℕ → S.Ainf := fun m => ∑ I ∈ boundedMultiIndexSet S.g m, S.mono 0 (C (coeff I f)) * WI I
    with hxsdef
  have hxsA : ∀ m, xs m ∈ S.A n ⊤ := fun m =>
    sum_mem fun I _ => mul_mem (mono_zero_C_mem_A S n _) (hWIA I)
  have hxsR : ∀ m, xs m ∈ tateRepresentableSubring S := fun m => A_le_R0 S n (hxsA m)
  have hterm_q : ∀ I, S.qnorm (S.mono 0 (C (coeff I f)) * WI I) ≤ DD * a I := by
    intro I
    rw [qnorm_mono_C_mul, hadef]
    calc ‖coeff I f‖ * S.qnorm (WI I) ≤ ‖coeff I f‖ * (DD * wρ I) :=
          mul_le_mul_of_nonneg_left (hqWI I) (norm_nonneg _)
      _ = DD * (‖coeff I f‖ * wρ I) := by ring
  have hxdiff : ∀ m m', m ≤ m' → S.qnorm (xs m' - xs m) ≤ DD * δ m := by
    intro m m' hmm
    have e : xs m' - xs m = ∑ I ∈ boundedMultiIndexSet S.g m' \ boundedMultiIndexSet S.g m,
        S.mono 0 (C (coeff I f)) * WI I := by
      simp only [hxsdef]
      rw [← Finset.sum_sdiff (boundedMultiIndexSet_mono hmm), add_sub_cancel_right]
    rw [e]
    refine (qnorm_sum_le S _ _ (fun I _ => A_le_R0 S n
      (mul_mem (mono_zero_C_mem_A S n _) (hWIA I))) (mul_nonneg hDD0 (hδ0 m)) fun I hI => ?_).1
    rw [Finset.mem_sdiff] at hI
    exact (hterm_q I).trans (mul_le_mul_of_nonneg_left (hδ m I hI.2) hDD0)
  set R := latticeQuotientReps S n with hRdef
  have hrec : ∀ m, (∀ r ∈ R, componentOnQuotient S r (xs m) ∈ S.PolydiscTateAlgebra ⊤) ∧
      xs m = ∑ r ∈ R, S.mono r (componentOnQuotient S r (xs m)) := fun m => eq_sum_mono_component S (hxsA m)
  have hDDt : Tendsto (fun m => DD * δ m) atTop (𝓝 0) := by
    simpa using hδt.const_mul DD
  have hlim : ∀ r, ∃ F ∈ S.PolydiscTateAlgebra ⊤, r ∈ R → ∀ m, S.gauss (F - componentOnQuotient S r (xs m)) ≤ DD * δ m := by
    intro r
    by_cases hr : r ∈ R
    · obtain ⟨F, hF, hFb⟩ := OP_lim S (fun m => componentOnQuotient S r (xs m))
        (fun m => (hrec m).1 r hr) (fun m => DD * δ m) hDDt (fun m m' hmm => by
          rw [← componentOnQuotient_sub]
          exact (gauss_psiF_le S r (sub_mem (hxsR m') (hxsR m))).trans (hxdiff m m' hmm))
      exact ⟨F, hF, fun _ => hFb⟩
    · exact ⟨0, zero_mem _, fun h => absurd h hr⟩
  choose F hFOP hFb using hlim
  set x : S.Ainf := ∑ r ∈ R, S.mono r (F r) with hxdef
  have hxA : x ∈ S.A n ⊤ := sum_mem fun r hr =>
    Subring.subset_closure ⟨r, latticeQuotientReps_lat S hr, F r, hFOP r, rfl⟩
  have hxR : x ∈ tateRepresentableSubring S := A_le_R0 S n hxA
  have hxx : ∀ m, S.qnorm (x - xs m) ≤ DD * δ m := by
    intro m
    have e : x - xs m = ∑ r ∈ R, S.mono r (F r - componentOnQuotient S r (xs m)) := by
      conv_lhs => rw [hxdef, (hrec m).2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [W4Base.mono, ← map_sub, AddMonoidAlgebra.single_sub]
    rw [e]
    exact tate_qnorm_sum_mono_le S R _ (fun r hr => sub_mem (hFOP r) ((hrec m).1 r hr))
      (mul_nonneg hDD0 (hδ0 m)) (fun r hr => hFb r hr m)
  refine ⟨x, hxA, ?_, ?_⟩
  ·
    have hkxs : ∀ m, ainfExpMapScaled S hgh n (xs m) =
        ∑ I ∈ boundedMultiIndexSet S.g m, C (coeff I f) * monomial I 1 := by
      intro m
      rw [hxsdef, hksum]
      exact Finset.sum_congr rfl fun I _ => by rw [hmul, hC, hkWI]
    ext J
    set m0 := ∑ i, J i
    set rk : ℝ := radiusShiftDown (p := p) c n
    have hrk : 0 < rk := levelRadius_pos₄ p (n - c)
    have hwJ : 0 < J.prod ((fun _ : Fin S.g => rk) · ^ ·) :=
      Finset.prod_pos fun i _ => pow_pos hrk _
    have hbound : ∀ m, m0 ≤ m →
        ‖coeff J (ainfExpMapScaled S hgh n x) - coeff J f‖ * J.prod ((fun _ : Fin S.g => rk) · ^ ·) ≤
          DD * δ m := by
      intro m hm
      have hy : x - xs m ∈ S.A n ⊤ := sub_mem hxA (hxsA m)
      obtain ⟨hmem, hg⟩ := hkn hd hW hsd c n0 hOK n hn (x - xs m) hy
      have hb : MvPowerSeries.HasGaussNorm (fun z : Cp => ‖z‖) (fun _ : Fin S.g => rk)
          (ainfExpMapScaled S hgh n (x - xs m)) :=
        Filter.Tendsto.bddAbove_range_of_cofinite (show MvPowerSeries.IsRestricted _ _ from hmem)
      have h1 := MvPowerSeries.le_gaussNorm _ _ _ hb J
      have hJm : J ∈ boundedMultiIndexSet S.g m := boundedMultiIndexSet_mono hm (mem_T_deg J)
      have hc : coeff J (ainfExpMapScaled S hgh n (x - xs m)) = coeff J (ainfExpMapScaled S hgh n x) - coeff J f := by
        rw [hksub, map_sub, hkxs, map_sum]
        congr 1
        rw [Finset.sum_eq_single J]
        · rw [coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
        · intro I _ hIJ
          rw [coeff_C_mul, coeff_monomial, if_neg (Ne.symm hIJ), mul_zero]
        · intro h; exact absurd hJm h
      rw [hc] at h1
      exact h1.trans (hg.trans ((tate_snorm_le_qnorm S _).trans (hxx m)))
    have hle : ‖coeff J (ainfExpMapScaled S hgh n x) - coeff J f‖ * J.prod ((fun _ : Fin S.g => rk) · ^ ·) ≤ 0 :=
      ge_of_tendsto hDDt (eventually_atTop.2 ⟨m0, hbound⟩)
    have h0 : ‖coeff J (ainfExpMapScaled S hgh n x) - coeff J f‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (coeff J (ainfExpMapScaled S hgh n x) - coeff J f)])
        (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  ·
    have hsxs : ∀ m, S.snorm (xs m) ≤ Gf := by
      intro m
      refine (snorm_sum_le S _ _ (fun I _ => A_le_R0 S n
        (mul_mem (mono_zero_C_mem_A S n _) (hWIA I))) hGf0 fun I _ => ?_).1
      rw [snorm_mono_C_mul]
      exact (mul_le_mul_of_nonneg_left (hsWI I) (norm_nonneg _)).trans (haG I)
    have hstep : ∀ m, S.snorm x ≤ max Gf (DD * δ m) := by
      intro m
      have e : x = xs m + (x - xs m) := by ring
      calc S.snorm x = S.snorm (xs m + (x - xs m)) := by rw [← e]
        _ ≤ max (S.snorm (xs m)) (S.snorm (x - xs m)) :=
            snorm_add_le S (hxsR m) (sub_mem hxR (hxsR m))
        _ ≤ max Gf (DD * δ m) :=
            max_le_max (hsxs m) ((tate_snorm_le_qnorm S _).trans (hxx m))
    have ht : Tendsto (fun m => max Gf (DD * δ m)) atTop (𝓝 (max Gf 0)) :=
      tendsto_const_nhds.max hDDt
    rw [max_eq_left hGf0] at ht
    exact ge_of_tendsto' ht hstep

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
