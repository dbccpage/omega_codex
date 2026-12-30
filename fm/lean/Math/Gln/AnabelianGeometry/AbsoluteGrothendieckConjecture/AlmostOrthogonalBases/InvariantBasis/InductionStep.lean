import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.InvariantBasis.ClassDecomposition

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

theorem induction_step_of_uniform_coboundary_bound (hC1 : uniformCoboundaryBound) : almostOrthogonalInductionStep := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hB hp3 hTB hDec H hH m Ci
  classical
  obtain ⟨cR, hcR⟩ := hC1 p Cp G S hB hp3 hTB H hH
  have hRBd : ∀ a, a ∉ S.T → coboundaryBound S H a cR := fun a ha => hcR a ha
  obtain ⟨CF, hCF0, hCF⟩ := gauss_classComponent_le S hB.hnorm hB.tmono hDec
  obtain ⟨n0, hn0⟩ := hB.hnorm.T_sub
  have hpc : 0 < (p : ℝ) ^ cR :=
    Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) cR
  set C := max Ci 1 with hCdef
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
  set Kc := componentBoundConst C CF m with hKcdef
  set Kp := almostInvariantConst (max 1 ((p : ℝ) ^ cR * C)) ((p : ℝ) ^ cR * C) m with hKpdef
  have hKc0 : 0 ≤ Kc := componentBoundConst_nonneg hC0 hCF0 m
  have hR0 : 0 ≤ (p : ℝ) ^ cR * C := mul_nonneg hpc.le hC0
  have hKp0 : 0 ≤ Kp := almostInvariantConst_nonneg hR0 m
  set KB := max 2 (2 * (Kp * Kc)) with hKB
  have hKB2 : 2 ≤ KB := le_max_left _ _
  refine ⟨max KB (C * max 1 KB), lt_of_lt_of_le (by norm_num) (hKB2.trans (le_max_left _ _)),
    n0, ?_⟩
  intro n hn Q Ut e hUt hiso he hind hfix i hi U hAO
  have hW := hB.hnorm
  have hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun t ht => S.lat_mono hn (hn0 ht)
  have hAO' : almostOrthogonalUpTo S n U e i C := almostOrthogonalUpTo_mono hAO (le_max_left _ _)
  have hU := hAO'.1
  have hUd := hAO'.2.1
  let kk : Fin m := ⟨i, hi⟩
  have hkkv : kk.val = i := rfl
  have hiso' : ∀ σ ∈ H, ∀ v : Fin Q → S.Ainf, entriesMem S n v →
      vectorSpectralNorm S (matrixTwistedVectorAction S Ut σ v) = vectorSpectralNorm S v := fun σ hσ v hv => hiso σ hσ v hv
  have hfix' : ∀ σ ∈ H, ∀ k, matrixTwistedVectorAction S Ut σ (e k) = e k := hfix
  have hstV : ∀ σ ∈ H, ∀ v : Fin Q → S.Ainf, entriesMem S n v → entriesMem S n (matrixTwistedVectorAction S Ut σ v) := by
    intro σ hσ v hv r
    simp only [matrixTwistedVectorAction, Matrix.mulVec, dotProduct, entrywiseAction]
    exact Subring.sum_mem _ fun q _ => mul_mem (hUt σ hσ r q) (ainfAction_mem_A S σ (hv q))
  have htriV : ∀ k : Fin m, k.val < i → entriesMem S n (triangularCombination S U e k) := fun k hk =>
    entriesMem_triangularCombination e he (fun j => hU j k hk)
  have hcoefA : ∀ la : Fin m → S.Ainf, (∀ k, la k ∈ S.A n S.F') → ∀ j,
      (∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i),
        if j ≤ k then la k * S.mono 0 (U j k) else 0) ∈ S.A n S.F' := by
    intro la hla j
    refine Subring.sum_mem _ fun k hk => ?_
    split_ifs
    · exact mul_mem (hla k) (mono0_mem S (hU j k (Finset.mem_filter.1 hk).2))
    · exact zero_mem _
  let good : Set (S.PS × (Fin m → S.Ainf)) :=
    {x | x.1 ∈ S.PolydiscTateAlgebra S.F' ∧ x.1 ≠ 0 ∧ ∀ k, x.2 k ∈ S.A n S.F'}
  let ratio : good → ℝ := fun x =>
    vectorSpectralNorm S (S.mono 0 x.1.1 • e kk -
      ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i), x.1.2 k • triangularCombination S U e k) /
      S.gauss x.1.1
  obtain ⟨c0, hc0, hpos⟩ := exists_pos_le_vectorSpectralNorm_smul_sub S hW hT e he hind kk
  have hratio : ∀ x : good, c0 ≤ ratio x := by
    intro x
    obtain ⟨hx1, hx2, hx3⟩ := x.2
    show c0 ≤ vectorSpectralNorm S (S.mono 0 x.1.1 • e kk -
      ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i), x.1.2 k • triangularCombination S U e k) /
      S.gauss x.1.1
    rw [le_div_iff₀ (gauss_pos_of_mem_OP S hx1 hx2), sum_triangularCombination_eq e U i x.1.2]
    have := hpos (S.mono 0 x.1.1) (mono0_mem S hx1) _ (hcoefA x.1.2 hx3)
    rw [snorm_mono_zero_eq_gauss S hW hT hx1] at this
    exact this
  have hne : Nonempty good := ⟨⟨(1, 0), one_mem _, one_ne_zero, fun _ => zero_mem _⟩⟩
  set δ := ⨅ x : good, ratio x with hδdef
  have hδ : c0 ≤ δ := le_ciInf hratio
  have hδ0 : 0 < δ := lt_of_lt_of_le hc0 hδ
  have hbdd : BddBelow (Set.range ratio) := ⟨c0, by rintro _ ⟨x, rfl⟩; exact hratio x⟩
  have hδle : ∀ x : good, δ ≤ ratio x := fun x => ciInf_le hbdd x
  obtain ⟨⟨⟨d, la⟩, hd, hd0, hla⟩, hlt⟩ := exists_lt_of_ciInf_lt (show δ < 2 * δ by linarith)
  have hgd := gauss_pos_of_mem_OP S hd hd0
  set z := ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i), la k • triangularCombination S U e k
    with hzdef
  set v := S.mono 0 d • e kk - z with hvdef
  have hzV : entriesMem S n z := entriesMem_sum _ fun k hk =>
    entriesMem_smul (hla k) (htriV k (Finset.mem_filter.1 hk).2)
  have hvV : entriesMem S n v := entriesMem_sub (entriesMem_smul (mono0_mem S hd) (he kk)) hzV
  have hv : vectorSpectralNorm S v ≤ 2 * δ * S.gauss d := by
    have h1 : vectorSpectralNorm S v / S.gauss d < 2 * δ := hlt
    rw [div_lt_iff₀ hgd] at h1
    exact h1.le
  choose y hy hmk using fun k => exists_isRepresentative_of_mem_A S (hla k)
  obtain ⟨s, hs0, hsl, hsd, hdec⟩ := decomp_fam hT y hy
  let γb : padicRationalSpace p S.h → Fin m → S.PS := fun β j =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i),
      if j ≤ k then classComponent S β (y k) * U j k else 0
  have hγb : ∀ β j, γb β j ∈ S.PolydiscTateAlgebra S.F' := by
    intro β j
    refine Subring.sum_mem _ fun k hk => ?_
    split_ifs
    · exact mul_mem (classComponent_mem (hy k) β) (hU j k (Finset.mem_filter.1 hk).2)
    · exact zero_mem _
  let zb : padicRationalSpace p S.h → Fin Q → S.Ainf := fun β => initialCombination S e i (fun j => S.mono 0 (γb β j))
  have hzbV : ∀ β, entriesMem S n (zb β) := fun β =>
    entriesMem_initialCombination e he fun j => mono0_mem S (hγb β j)
  have hzb_eq : ∀ β, zb β = ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i),
      S.mono 0 (classComponent S β (y k)) • triangularCombination S U e k := by
    intro β
    rw [sum_triangularCombination_eq e U i]
    unfold zb initialCombination
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [γb, ainf_mono_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [mono0_mul]
    · rw [ainf_mono_zero]
  have hz_dec : z = ∑ β ∈ s, S.mono β 1 • zb β := by
    have h1 : ∀ k, la k = ∑ β ∈ s, S.mono β 1 * S.mono 0 (classComponent S β (y k)) := by
      intro k
      rw [show la k = groupRingQuotMk S (y k) from (hmk k).symm, hdec k]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.mono_mul_mono_eq, add_zero, one_mul]
    simp only [hzb_eq, Finset.smul_sum, smul_smul]
    rw [hzdef, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1 k, Finset.sum_smul]
  have hzz0 : z - zb 0 = ∑ β ∈ s.erase 0, S.mono β 1 • zb β := by
    rw [hz_dec, ← Finset.add_sum_erase s _ hs0, mono0_one, one_smul, add_sub_cancel_left]
  have hpeel : ∀ β ∈ s.erase 0, vectorSpectralNorm S (zb β) ≤ Kp * (Kc * (2 * δ)) * S.gauss d := by
    intro β hβ
    have hβs := Finset.mem_of_mem_erase hβ
    have hβ0 := Finset.ne_of_mem_erase hβ
    have hβT : β ∉ S.T := fun h => hβ0 (hsd β hβs 0 hs0 (by rwa [sub_zero]))
    have hKci : componentBoundConst C CF i ≤ Kc := componentBoundConst_mono hC0 hCF0 hi.le
    have hKci0 := componentBoundConst_nonneg hC0 hCF0 i
    have hKpi : almostInvariantConst (max 1 ((p : ℝ) ^ cR * C)) ((p : ℝ) ^ cR * C) i ≤ Kp :=
      almostInvariantConst_mono (le_max_left _ _) hR0 hi.le
    have hKpi0 := almostInvariantConst_nonneg (M := max 1 ((p : ℝ) ^ cR * C)) hR0 i
    have hp := almost_invariant_vector_norm_le hW hT he hAO' hC0 Ut hiso' hfix' (hRBd β hβT) i le_rfl hi.le
      (γb β) (hγb β) d hd hd0 (componentBoundConst C CF i * (2 * δ))
      (mul_nonneg hKci0 (by linarith)) (fun σ hσ hσβ => ?_)
    · calc vectorSpectralNorm S (zb β)
          ≤ almostInvariantConst (max 1 ((p : ℝ) ^ cR * C)) ((p : ℝ) ^ cR * C) i *
              (componentBoundConst C CF i * (2 * δ)) * S.gauss d := hp
        _ ≤ Kp * (Kc * (2 * δ)) * S.gauss d := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul hKpi (mul_le_mul_of_nonneg_right hKci
              (by linarith)) (mul_nonneg hKci0 (by linarith)) hKp0) hgd.le
    ·
      let Yz : Fin m → powerSeriesGroupRing S := fun j =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i),
          if j ≤ k then y k * AddMonoidAlgebra.single 0 (U j k) else 0
      have hYz : ∀ j, isRepresentative S n (Yz j) := fun j => isRepresentative_sum _ fun k hk => by
        split_ifs
        · exact isRepresentative_mul0' (hU j k (Finset.mem_filter.1 hk).2) (hy k)
        · exact isRepresentative_zero
      have hmkYz : ∀ j, groupRingQuotMk S (Yz j) = ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i),
          if j ≤ k then la k * S.mono 0 (U j k) else 0 := by
        intro j
        rw [groupRingQuotMk_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · rw [groupRingQuotMk_mul, hmk k, groupRingQuotMk_single]
        · exact groupRingQuotMk_zero S
      have hpYz : ∀ j, classComponent S β (Yz j) = γb β j := by
        intro j
        rw [classComponent_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · rw [classComponent_mul0]
        · exact classComponent_zero S β
      let Wr : Fin m → powerSeriesGroupRing S := fun j =>
        AddMonoidAlgebra.single 0 (S.semilinearActPowerSeries σ d) * Yz j -
          AddMonoidAlgebra.single 0 d * groupRingActionHom S σ (Yz j)
      have hWr : ∀ j, isRepresentative S n (Wr j) := fun j =>
        isRepresentative_sub (isRepresentative_mul0 (semilinearActPowerSeries_mem_OP S σ hd) (hYz j))
          (isRepresentative_mul0 hd (isRepresentative_Phi σ (hYz j)))
      have hcomp := vectorSpectralNorm_component_le hW hT he hAO' hC0 hCF0 (hCF n hT) β i le_rfl hi.le Wr hWr
      have hpart : initialCombination S e i (fun j => S.mono 0 (classComponent S β (Wr j))) =
          -coboundaryVector S e i β σ d (γb β) := by
        unfold initialCombination coboundaryVector initialCombination
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← neg_smul, ← ainf_mono_neg]
        congr 2
        simp only [Wr, classComponent_sub, classComponent_mul0', classComponent_Phi S σ hσβ, hpYz, expCoboundary]
        ring
      have hmkW : initialCombination S e i (fun j => groupRingQuotMk S (Wr j)) =
          S.mono 0 d • matrixTwistedVectorAction S Ut σ v - S.mono 0 (S.semilinearActPowerSeries σ d) • v := by
        have hz' : z = initialCombination S e i (fun j => groupRingQuotMk S (Yz j)) := by
          rw [hzdef, sum_triangularCombination_eq e U i]
          unfold initialCombination
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hmkYz]
        have hsz : matrixTwistedVectorAction S Ut σ z =
            initialCombination S e i (fun j => ainfAction S σ (groupRingQuotMk S (Yz j))) := by
          rw [hz']
          exact matrixTwistedVectorAction_comb S Ut σ e (hfix' σ hσ) _ _
        have hsv : matrixTwistedVectorAction S Ut σ v = S.mono 0 (S.semilinearActPowerSeries σ d) • e kk - matrixTwistedVectorAction S Ut σ z := by
          rw [hvdef, matrixTwistedVectorAction_sub, matrixTwistedVectorAction_smul, actA_mono0, hfix' σ hσ]
        have hW1 : initialCombination S e i (fun j => groupRingQuotMk S (Wr j)) =
            S.mono 0 (S.semilinearActPowerSeries σ d) • z - S.mono 0 d • matrixTwistedVectorAction S Ut σ z := by
          rw [hsz, hz', initialCombination_smul, initialCombination_smul, initialCombination_sub]
          unfold initialCombination
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Wr, groupRingQuotMk_sub, groupRingQuotMk_mul, groupRingQuotMk_single, groupRingQuotMk_Phi]
        rw [hW1, hsv, hvdef, smul_sub, smul_sub, smul_smul, smul_smul, mul_comm (S.mono 0 d)]
        abel
      have hWb : vectorSpectralNorm S (S.mono 0 d • matrixTwistedVectorAction S Ut σ v - S.mono 0 (S.semilinearActPowerSeries σ d) • v) ≤
          S.gauss d * (2 * δ * S.gauss d) := by
        have hd0A := mono0_mem (n := n) S hd
        have hσdA := mono0_mem (n := n) S (semilinearActPowerSeries_mem_OP S σ hd)
        refine (vectorSpectralNorm_sub_le_max S (entriesMem_smul hd0A (hstV σ hσ v hvV))
          (entriesMem_smul hσdA hvV)).trans (max_le ?_ ?_)
        · rw [vectorSpectralNorm_smul_of_entriesMem S hW hT hd0A (hstV σ hσ v hvV), hiso' σ hσ v hvV,
            snorm_mono_zero_eq_gauss S hW hT hd]
          exact mul_le_mul_of_nonneg_left hv hgd.le
        · rw [vectorSpectralNorm_smul_of_entriesMem S hW hT hσdA hvV, snorm_mono_zero_eq_gauss S hW hT (semilinearActPowerSeries_mem_OP S σ hd),
            gauss_act]
          exact mul_le_mul_of_nonneg_left hv hgd.le
      rw [hpart, vectorSpectralNorm_neg, hmkW] at hcomp
      calc vectorSpectralNorm S (coboundaryVector S e i β σ d (γb β))
          ≤ componentBoundConst C CF i * (S.gauss d * (2 * δ * S.gauss d)) :=
            hcomp.trans (mul_le_mul_of_nonneg_left hWb hKci0)
        _ = componentBoundConst C CF i * (2 * δ) * S.gauss d ^ 2 := by ring
  set bi := S.mono 0 d • e kk - zb 0 with hbidef
  have hbiV : entriesMem S n bi := entriesMem_sub (entriesMem_smul (mono0_mem S hd) (he kk))
    (hzbV 0)
  have hbi : vectorSpectralNorm S bi ≤ KB * δ * S.gauss d := by
    have e1 : bi = v + (z - zb 0) := by rw [hbidef, hvdef]; abel
    have hzzV : entriesMem S n (z - zb 0) := entriesMem_sub hzV (hzbV 0)
    rw [e1]
    refine (vectorSpectralNorm_add_le_max S hvV hzzV).trans (max_le ?_ ?_)
    · refine hv.trans ?_
      have := mul_le_mul_of_nonneg_right hKB2 (mul_nonneg hδ0.le hgd.le)
      nlinarith
    · rw [hzz0]
      refine vectorSpectralNorm_sum_le_of_entriesMem S _ (fun β hβ => entriesMem_smul (mono_mem_A_of_mem_lat₂ S
          (hsl β (Finset.mem_of_mem_erase hβ)) (one_mem _)) (hzbV β))
        (by positivity) fun β hβ => ?_
      rw [vectorSpectralNorm_smul_of_entriesMem S hW hT (mono_mem_A_of_mem_lat₂ S (hsl β (Finset.mem_of_mem_erase hβ))
        (one_mem _)) (hzbV β)]
      have h1 : S.snorm (S.mono β 1) ≤ 1 := by
        rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_mono S hW β (one_mem _)]
        exact AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_one_le S
      calc S.snorm (S.mono β 1) * vectorSpectralNorm S (zb β) ≤ 1 * vectorSpectralNorm S (zb β) :=
            mul_le_mul_of_nonneg_right h1 (vectorSpectralNorm_nonneg S _)
        _ ≤ Kp * (Kc * (2 * δ)) * S.gauss d := by rw [one_mul]; exact hpeel β hβ
        _ = (2 * (Kp * Kc)) * δ * S.gauss d := by ring
        _ ≤ KB * δ * S.gauss d := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
              hδ0.le) hgd.le
  let U' : Fin m → Fin m → S.PS := fun j k =>
    if k = kk then (if j = kk then d else if j.val < i then -γb 0 j else 0) else U j k
  have hU'k : ∀ j k, k ≠ kk → U' j k = U j k := fun j k hk => by simp only [U', if_neg hk]
  have htri' : ∀ k, k ≠ kk → triangularCombination S U' e k = triangularCombination S U e k := by
    intro k hk
    unfold triangularCombination
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hU'k j k hk]
  have htrik : triangularCombination S U' e kk = bi := by
    rw [triangularCombination_eq, hbidef, sub_eq_add_neg]
    congr 1
    · simp [U']
    · show initialCombination S e i (fun j => S.mono 0 (U' j kk)) = -zb 0
      unfold initialCombination zb initialCombination
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j.val < i := (Finset.mem_filter.1 hj).2
      have hjk : j ≠ kk := fun h => by rw [h] at hj'; exact lt_irrefl _ hj'
      simp only [U', if_pos rfl, if_neg hjk, if_pos hj', ainf_mono_neg, neg_smul]
  refine ⟨U', fun j k hk => hU'k j k (fun h => by rw [h] at hk; exact lt_irrefl _ hk), ?_, ?_, ?_⟩
  · intro j k hk
    by_cases hkk : k = kk
    · simp only [U', if_pos hkk]
      split_ifs
      · exact hd
      · exact neg_mem (hγb 0 j)
      · exact zero_mem _
    · rw [hU'k j k hkk]
      refine hU j k ?_
      have : k.val ≠ i := fun h => hkk (Fin.ext h)
      omega
  · intro k hk
    by_cases hkk : k = kk
    · rw [hkk]; simp only [U', if_pos rfl]; exact hd0
    · rw [hU'k k k hkk]
      refine hUd k ?_
      have : k.val ≠ i := fun h => hkk (Fin.ext h)
      omega
  · intro la' hla' k hk
    have hw : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i + 1), la' j • triangularCombination S U' e j =
        la' kk • bi + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i),
          la' j • triangularCombination S U e j := by
      have hsum := sum_filter_val_lt_succ kk (fun j => la' j • triangularCombination S U' e j)
      refine hsum.trans ?_
      rw [htrik]
      refine congrArg (fun t => la' kk • bi + t) ?_
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j.val < i := (Finset.mem_filter.1 hj).2
      rw [htri' j (fun h => by rw [h] at hj'; exact lt_irrefl _ hj')]
    have h1x := fun hki => hAO'.2.2 la' hla' k hki
    generalize hx' : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i),
      la' j • triangularCombination S U e j) = x' at hw h1x
    have hx'V : entriesMem S n x' := by
      rw [← hx']
      exact entriesMem_sum _ fun j hj =>
        entriesMem_smul (hla' j) (htriV j (Finset.mem_filter.1 hj).2)
    rw [hw]
    have hwV : entriesMem S n (la' kk • bi + x') := entriesMem_add (entriesMem_smul (hla' kk) hbiV) hx'V
    generalize hwdef : la' kk • bi + x' = w at hwV ⊢
    have hCi'1 : KB ≤ max KB (C * max 1 KB) := le_max_left _ _
    have hB1 : S.snorm (la' kk) * vectorSpectralNorm S bi ≤ KB * vectorSpectralNorm S w := by
      by_cases hl0 : la' kk = 0
      · rw [hl0, spectral_snorm_zero, zero_mul]
        exact mul_nonneg (by linarith) (vectorSpectralNorm_nonneg S w)
      · obtain ⟨y', hy', f, hf, hf0, hyf⟩ :=
          AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.Kum_thm S hW S.F' S.F'_closed le_rfl n hT (la' kk) (hla' kk) hl0
        have hgf := gauss_pos_of_mem_OP S hf hf0
        have hsnf : S.snorm (la' kk) * S.snorm y' = S.gauss f := by
          rw [← snorm_mul_of_mem S hW hT (hla' kk) hy', hyf, snorm_mono_zero_eq_gauss S hW hT hf]
        have hy'0 : 0 < S.snorm y' := by
          rcases eq_or_lt_of_le (spectral_snorm_nonneg S y') with h | h
          · rw [← h, mul_zero] at hsnf; linarith
          · exact h
        let la'' : Fin m → S.Ainf := fun k =>
          S.mono 0 f * S.mono 0 (classComponent S 0 (y k)) - y' * la' k
        have hla'' : ∀ k, la'' k ∈ S.A n S.F' := fun k =>
          sub_mem (mul_mem (mono0_mem S hf) (mono0_mem S (classComponent_mem (hy k) 0)))
            (mul_mem hy' (hla' k))
        have hxg : ((f * d, la'') : S.PS × (Fin m → S.Ainf)) ∈ good :=
          ⟨mul_mem hf hd, mul_ne_zero hf0 hd0, hla''⟩
        have hr := hδle ⟨_, hxg⟩
        have hid : S.mono 0 (f * d) • e kk -
            ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i), la'' k • triangularCombination S U e k =
            y' • w := by
          rw [← hwdef, ← hx', hbidef, hzb_eq 0]
          simp only [la'', sub_smul, Finset.sum_sub_distrib, smul_add, smul_sub, Finset.smul_sum,
            smul_smul, mono0_mul, ← hyf]
          have hA : la' kk * y' * S.mono 0 d = y' * (la' kk * S.mono 0 d) := by ring
          have hX : ∀ x, la' kk * y' * S.mono 0 (classComponent S 0 (y x)) =
              y' * (la' kk * S.mono 0 (classComponent S 0 (y x))) := fun x => by ring
          simp only [hA, hX]
          abel
        have hr' : δ ≤ vectorSpectralNorm S (y' • w) / S.gauss (f * d) := by
          have := hr
          simp only [ratio] at this
          rwa [hid] at this
        rw [vectorSpectralNorm_smul_of_entriesMem S hW hT hy' hwV, gauss_mul_of_mem_OP S hf hd,
          le_div_iff₀ (mul_pos hgf hgd)] at hr'
        have h2 : S.snorm y' * (S.snorm (la' kk) * (δ * S.gauss d)) ≤ S.snorm y' * vectorSpectralNorm S w := by
          calc S.snorm y' * (S.snorm (la' kk) * (δ * S.gauss d))
              = δ * ((S.snorm (la' kk) * S.snorm y') * S.gauss d) := by ring
            _ = δ * (S.gauss f * S.gauss d) := by rw [hsnf]
            _ ≤ S.snorm y' * vectorSpectralNorm S w := by linarith
        have h3 := le_of_mul_le_mul_left h2 hy'0
        calc S.snorm (la' kk) * vectorSpectralNorm S bi
            ≤ S.snorm (la' kk) * (KB * δ * S.gauss d) :=
              mul_le_mul_of_nonneg_left hbi (spectral_snorm_nonneg S _)
          _ = KB * (S.snorm (la' kk) * (δ * S.gauss d)) := by ring
          _ ≤ KB * vectorSpectralNorm S w := mul_le_mul_of_nonneg_left h3 (by linarith)
    by_cases hkk : k = kk
    · rw [hkk, htrik]
      exact hB1.trans (mul_le_mul_of_nonneg_right hCi'1 (vectorSpectralNorm_nonneg S w))
    · have hki : k.val < i := by
        have : k.val ≠ i := fun h => hkk (Fin.ext h)
        omega
      rw [htri' k hkk]
      have h1 := h1x hki
      have h2 : vectorSpectralNorm S x' ≤ max 1 KB * vectorSpectralNorm S w := by
        have e1 : x' = w - la' kk • bi := by rw [← hwdef]; abel
        rw [e1]
        refine (vectorSpectralNorm_sub_le_max S hwV (entriesMem_smul (hla' kk) hbiV)).trans (max_le ?_ ?_)
        · have := mul_le_mul_of_nonneg_right (le_max_left 1 KB) (vectorSpectralNorm_nonneg S w)
          linarith
        · rw [vectorSpectralNorm_smul_of_entriesMem S hW hT (hla' kk) hbiV]
          refine hB1.trans ?_
          exact mul_le_mul_of_nonneg_right (le_max_right 1 KB) (vectorSpectralNorm_nonneg S w)
      calc S.snorm (la' k) * vectorSpectralNorm S (triangularCombination S U e k) ≤ C * vectorSpectralNorm S x' := h1
        _ ≤ C * (max 1 KB * vectorSpectralNorm S w) := mul_le_mul_of_nonneg_left h2 hC0
        _ = (C * max 1 KB) * vectorSpectralNorm S w := by ring
        _ ≤ max KB (C * max 1 KB) * vectorSpectralNorm S w :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (vectorSpectralNorm_nonneg S w)

end

end AbsoluteGrothendieck.UniformSenBounds.Core
