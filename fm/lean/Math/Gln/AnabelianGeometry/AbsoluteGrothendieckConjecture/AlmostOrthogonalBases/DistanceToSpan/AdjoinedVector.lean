import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.DistanceToSpan.CombinationNorms

namespace AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def adjoinedVectorBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (n : ℕ), S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (q k : ℕ) (W : Set (Fin q → S.Ainf)) (naA : (Fin q → S.Ainf) →+ (Fin q → S.Ainf))
      (XX : Finset Cp) (P : Cp → (Fin q → S.Ainf) →+ (Fin q → S.Ainf))
      (b : Fin k → Fin q → S.Ainf) (cls : Fin k → Cp) (x : Cp) (v : Fin q → S.Ainf)
      (K la C0 c' t δ : ℝ) (d : S.Ainf) (g : Fin k → S.Ainf),
      (∀ u ∈ W, ∀ i, u i ∈ S.A n ⊤) → (∀ u ∈ W, ∀ u' ∈ W, u + u' ∈ W) →
      (∀ f ∈ S.A n ⊤, ∀ u ∈ W, f • u ∈ W) → (∀ u ∈ W, naA u ∈ W) →
      (∀ f ∈ S.A n ⊤, ∀ u ∈ W, naA (f • u) = Y.dA n f • u + f • naA u) →
      0 ≤ la → (∀ u ∈ W, vectorSpectralNorm S (naA u) ≤ la * vectorSpectralNorm S u) →
      0 ≤ C0 → (∀ f ∈ S.A n ⊤, S.snorm (Y.dA n f) ≤ C0 * S.snorm f) →
      (∀ x' ∈ XX, ∀ u ∈ W, P x' u ∈ W ∧ P x' (naA u) = naA (P x' u)) →
      (∀ x' ∈ XX, ∀ f ∈ S.A n ⊤, ∀ u ∈ W, P x' (f • u) = f • P x' u) →
      (∀ u ∈ W, ∑ x' ∈ XX, P x' u = u) →
      (∀ j, b j ∈ W ∧ cls j ∈ XX) →
      (∀ j, ∀ x' ∈ XX, (cls j = x' → P x' (b j) = b j) ∧ (cls j ≠ x' → P x' (b j) = 0)) →
      0 ≤ K → (∀ h : Fin k → S.Ainf, (∀ j, h j ∈ S.A n ⊤) → ∀ j,
        S.snorm (h j) * vectorSpectralNorm S (b j) ≤ K * vectorSpectralNorm S (∑ i, h i • b i)) →
      (∀ j, ∃ e ∈ S.A n ⊤, e ≠ 0 ∧ ∃ h : Fin k → S.Ainf, (∀ i, h i ∈ S.A n ⊤) ∧
        e • naA (b j) = ∑ i, h i • b i) →
      0 < c' → (∀ x' ∈ XX, x' ≠ x → ∀ h : Fin k → S.Ainf, (∀ j, h j ∈ S.A n ⊤) →
        (∀ j, cls j ≠ x' → h j = 0) → ∀ D ∈ S.A n ⊤,
        c' * (vectorSpectralNorm S (∑ j, h j • b j) * S.snorm D) ≤
          vectorSpectralNorm S (D • (naA (∑ j, h j • b j) - S.mono 0 (MvPowerSeries.C x) • ∑ j, h j • b j) -
            Y.dA n D • ∑ j, h j • b j)) →
      x ∈ XX → v ∈ W → P x v = v → (∀ x' ∈ XX, x' ≠ x → P x' v = 0) →
      naA v = S.mono 0 (MvPowerSeries.C x) • v →
      1 ≤ t → d ∈ S.A n ⊤ → d ≠ 0 → (∀ j, g j ∈ S.A n ⊤) →
      vectorSpectralNorm S (d • v - ∑ j, g j • b j) ≤ t * δ * S.snorm d →
      vectorSpectralNorm S (d • v - P x (∑ j, g j • b j)) ≤
        t * max 1 (K * max (max la ‖x‖) C0 / c') * δ * S.snorm d

theorem adjoinedVectorBound_holds : adjoinedVectorBound := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW L Y n hT q k W naA XX P b cls x v K la C0 c' t δ d g
    hA hadd hsm hnaW hLeib hla hnab hC0 hdAb hP hPlin hPsum hbW hbP hK hao hspan hc' hlow
    hx hv hPv hPv0 hnav ht hd hd0 hg hw
  classical
  have apply_eq_root_pow_mul := (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S) hW ⊤ isClosed_univ le_top n hT
  have hmul := apply_eq_root_pow_mul.1
  have hspos : ∀ f ∈ S.A n ⊤, f ≠ 0 → 0 < S.snorm f := fun f hf hf0 =>
    lt_of_le_of_ne (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S f) fun h => hf0 (apply_eq_root_pow_mul.2.2 f hf h.symm)
  have hdpos := hspos d hd hd0
  have h0W : (0 : Fin q → S.Ainf) ∈ W := by
    have := hsm 0 (zero_mem _) v hv; rwa [zero_smul] at this
  have hnegW : ∀ u ∈ W, -u ∈ W := fun u hu => by
    have := hsm (-1) (neg_mem (one_mem _)) u hu; rwa [neg_one_smul] at this
  have hsubW : ∀ u ∈ W, ∀ u' ∈ W, u - u' ∈ W := fun u hu u' hu' => by
    rw [sub_eq_add_neg]; exact hadd _ hu _ (hnegW _ hu')
  have hsumW : ∀ (s : Finset (Fin k)) (f : Fin k → Fin q → S.Ainf), (∀ j ∈ s, f j ∈ W) →
      ∑ j ∈ s, f j ∈ W := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact h0W
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact hadd _ (hf j (Finset.mem_insert_self _ _)) _
        (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))
  have hsumWC : ∀ (s : Finset Cp) (f : Cp → Fin q → S.Ainf), (∀ j ∈ s, f j ∈ W) →
      ∑ j ∈ s, f j ∈ W := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact h0W
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact hadd _ (hf j (Finset.mem_insert_self _ _)) _
        (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))
  set m := S.mono 0 (MvPowerSeries.C x) with hmdef
  have hm : m ∈ S.A n ⊤ := mono_zero_C_mem_level S n x
  have hdd : Y.dA n d ∈ S.A n ⊤ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.dA_mem_A n n hd
  set y := ∑ j, g j • b j with hydef
  have hyW : y ∈ W := hsumW _ _ fun j _ => hsm _ (hg j) _ (hbW j).1
  set w := d • v - y with hwdef
  have hwW : w ∈ W := hsubW _ (hsm _ hd _ hv) _ hyW
  have hZdv : d • (naA (d • v) - m • (d • v)) - Y.dA n d • (d • v) = 0 := by
    rw [hLeib d hd v hv, hnav, smul_comm m d v, add_sub_cancel_right, smul_comm d (Y.dA n d) v,
      sub_self]
  have hZlin : ∀ u u' : Fin q → S.Ainf,
      d • (naA (u - u') - m • (u - u')) - Y.dA n d • (u - u') =
        (d • (naA u - m • u) - Y.dA n d • u) - (d • (naA u' - m • u') - Y.dA n d • u') := by
    intro u u'; rw [map_sub]; simp only [smul_sub]; abel
  set z := d • (naA y - m • y) - Y.dA n d • y with hzdef
  have hzW : z ∈ W :=
    hsubW _ (hsm _ hd _ (hsubW _ (hnaW _ hyW) _ (hsm _ hm _ hyW))) _ (hsm _ hdd _ hyW)
  have hzw : z = -(d • (naA w - m • w) - Y.dA n d • w) := by
    have hy' : y = d • v - w := by rw [hwdef]; abel
    rw [hzdef, hy', hZlin, hZdv, zero_sub]
  set M0 := max (max la ‖x‖) C0 with hM0
  have hlaLeM0 : la ≤ M0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM0x : ‖x‖ ≤ M0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM0C : C0 ≤ M0 := le_max_right _ _
  have hM00 : 0 ≤ M0 := le_trans hla hlaLeM0
  have hwn := vectorSpectralNorm_nonneg₂ S w
  have hnw : naA w - m • w ∈ W := hsubW _ (hnaW _ hwW) _ (hsm _ hm _ hwW)
  have hZb : vectorSpectralNorm S z ≤ M0 * S.snorm d * vectorSpectralNorm S w := by
    rw [hzw, anorm_neg]
    have h1 : vectorSpectralNorm S (naA w - m • w) ≤ M0 * vectorSpectralNorm S w := by
      refine (anorm_sub S (hA _ (hnaW _ hwW)) (hA _ (hsm _ hm _ hwW))).trans
        (max_le ?_ ?_)
      · exact (hnab w hwW).trans (mul_le_mul_of_nonneg_right hlaLeM0 hwn)
      · rw [hmdef, anorm_C_smul]; exact mul_le_mul_of_nonneg_right hM0x hwn
    refine (anorm_sub S (hA _ (hsm _ hd _ hnw)) (hA _ (hsm _ hdd _ hwW))).trans
      (max_le ?_ ?_)
    · calc vectorSpectralNorm S (d • (naA w - m • w)) ≤ S.snorm d * vectorSpectralNorm S (naA w - m • w) :=
          anorm_smul S hd (hA _ hnw)
        _ ≤ S.snorm d * (M0 * vectorSpectralNorm S w) := mul_le_mul_of_nonneg_left h1 hdpos.le
        _ = M0 * S.snorm d * vectorSpectralNorm S w := by ring
    · calc vectorSpectralNorm S (Y.dA n d • w) ≤ S.snorm (Y.dA n d) * vectorSpectralNorm S w :=
          anorm_smul S hdd (hA _ hwW)
        _ ≤ C0 * S.snorm d * vectorSpectralNorm S w := mul_le_mul_of_nonneg_right (hdAb d hd) hwn
        _ ≤ M0 * S.snorm d * vectorSpectralNorm S w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM0C hdpos.le) hwn
  choose e he he0 hh hhm hheq using hspan
  obtain ⟨hEm, hEs⟩ := snorm_prod S L hmul Finset.univ e fun j _ => he j
  have hEpos : 0 < S.snorm (∏ j, e j) := by
    rw [hEs]; exact Finset.prod_pos fun j _ => hspos _ (he j) (he0 j)
  have hEnab : ∀ j, memLevelSpan S n b ((∏ i, e i) • naA (b j)) := by
    intro j
    have hE : (∏ i, e i) = (∏ i ∈ Finset.univ.erase j, e i) * e j :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
    rw [hE, mul_smul, hheq j]
    exact span_span_smul S (Subring.prod_mem _ fun i _ => he i) ⟨hh j, hhm j, rfl⟩
  have hyS : memLevelSpan S n b y := ⟨g, hg, rfl⟩
  have hnay : naA y = ∑ j, (Y.dA n (g j) • b j + g j • naA (b j)) := by
    rw [hydef, map_sum]; exact Finset.sum_congr rfl fun j _ => hLeib _ (hg j) _ (hbW j).1
  have hEz : memLevelSpan S n b ((∏ j, e j) • z) := by
    have hre : (∏ j, e j) • z = d • ((∏ j, e j) • naA y - m • ((∏ j, e j) • y)) -
        Y.dA n d • ((∏ j, e j) • y) := by
      rw [hzdef]; simp only [smul_sub]
      rw [smul_comm (∏ j, e j) d, smul_comm (∏ j, e j) d, smul_comm (∏ j, e j) m,
        smul_comm (∏ j, e j) (Y.dA n d)]
    rw [hre]
    have hEy := span_span_smul S hEm hyS
    refine span_span_sub S (span_span_smul S hd
      (span_span_sub S ?_ (span_span_smul S hm hEy))) (span_span_smul S hdd hEy)
    rw [hnay, Finset.smul_sum]
    refine span_span_sum S _ _ fun j _ => ?_
    rw [smul_add, smul_comm (∏ j, e j) (g j)]
    exact span_span_add S (span_span_smul S hEm (span_span_smul S
      (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.dA_mem_A n n (hg j)) (span_span_mem S b j)))
      (span_span_smul S (hg j) (hEnab j))
  have hPspan : ∀ x' ∈ XX, ∀ h : Fin k → S.Ainf, (∀ j, h j ∈ S.A n ⊤) →
      P x' (∑ j, h j • b j) = ∑ j, (if cls j = x' then h j else 0) • b j := by
    intro x' hx' h hh'
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hPlin x' hx' _ (hh' j) _ (hbW j).1]
    by_cases hc : cls j = x'
    · rw [(hbP j x' hx').1 hc, if_pos hc]
    · rw [(hbP j x' hx').2 hc, if_neg hc, smul_zero, zero_smul]
  have hPz : ∀ x' ∈ XX, vectorSpectralNorm S (P x' z) ≤ K * vectorSpectralNorm S z := by
    intro x' hx'
    obtain ⟨H, hH, hHeq⟩ := hEz
    have h1 : (∏ j, e j) • P x' z = ∑ j ∈ Finset.univ.filter (fun j => cls j = x'), H j • b j := by
      rw [← hPlin x' hx' _ hEm z hzW, hHeq, hPspan x' hx' H hH, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have h2 := AbsoluteGrothendieck.UniformSenBounds.Core.PartialSumBound.partialSumsBounded_holds p Cp G S n q k K b hK (fun j i => hA _ (hbW j).1 i)
      hao H hH (Finset.univ.filter (fun j => cls j = x'))
    rw [← h1, ← hHeq, anorm_smul_eq S hmul hEm (hA _ (hP x' hx' z hzW).1),
      anorm_smul_eq S hmul hEm (hA _ hzW)] at h2
    have h3 : S.snorm (∏ j, e j) * vectorSpectralNorm S (P x' z) ≤
        S.snorm (∏ j, e j) * (K * vectorSpectralNorm S z) :=
      calc _ ≤ K * (S.snorm (∏ j, e j) * vectorSpectralNorm S z) := h2
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hEpos
  have hX : 0 ≤ t * δ * S.snorm d := hwn.trans hw
  have hu : ∀ x' ∈ XX.erase x, vectorSpectralNorm S (P x' y) ≤ K * M0 / c' * (t * δ * S.snorm d) := by
    intro x' hx'e
    have hx' := Finset.mem_of_mem_erase hx'e
    have hne := Finset.ne_of_mem_erase hx'e
    have hhm' : ∀ j, (if cls j = x' then g j else 0) ∈ S.A n ⊤ := fun j => by
      split_ifs
      · exact hg j
      · exact zero_mem _
    have hh0 : ∀ j, cls j ≠ x' → (if cls j = x' then g j else 0) = 0 := fun j hj => if_neg hj
    have hPy : P x' y = ∑ j, (if cls j = x' then g j else 0) • b j := hPspan x' hx' g hg
    have hPzeq : P x' z = d • (naA (P x' y) - m • P x' y) - Y.dA n d • P x' y := by
      rw [hzdef, map_sub, hPlin x' hx' d hd _ (hsubW _ (hnaW _ hyW) _ (hsm _ hm _ hyW)), map_sub,
        hPlin x' hx' m hm _ hyW, (hP x' hx' y hyW).2, hPlin x' hx' _ hdd _ hyW]
    have hl := hlow x' hx' hne _ hhm' hh0 d hd
    rw [← hPy, ← hPzeq] at hl
    have h3 : c' * (vectorSpectralNorm S (P x' y) * S.snorm d) ≤
        K * (M0 * S.snorm d * (t * δ * S.snorm d)) :=
      hl.trans ((hPz x' hx').trans (mul_le_mul_of_nonneg_left
        (hZb.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hM00 hdpos.le))) hK))
    rw [div_mul_eq_mul_div, le_div_iff₀ hc']
    have h4 : S.snorm d * (vectorSpectralNorm S (P x' y) * c') ≤
        S.snorm d * (K * M0 * (t * δ * S.snorm d)) :=
      calc _ = c' * (vectorSpectralNorm S (P x' y) * S.snorm d) := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 hdpos
  have hsplit : d • v - P x y = w + ∑ x' ∈ XX.erase x, P x' y := by
    have e1 := Finset.add_sum_erase XX (fun x' => P x' y) hx
    rw [hPsum y hyW] at e1
    rw [hwdef]
    calc d • v - P x y = d • v - (P x y + ∑ x' ∈ XX.erase x, P x' y) +
          ∑ x' ∈ XX.erase x, P x' y := by abel
      _ = d • v - y + ∑ x' ∈ XX.erase x, P x' y := by rw [e1]
  have hSeW : ∑ x' ∈ XX.erase x, P x' y ∈ W :=
    hsumWC _ _ fun x' hx' => (hP x' (Finset.mem_of_mem_erase hx') y hyW).1
  rw [hsplit]
  refine (anorm_add S (hA _ hwW) (hA _ hSeW)).trans (max_le ?_ ?_)
  · calc vectorSpectralNorm S w ≤ t * δ * S.snorm d := hw
      _ ≤ max 1 (K * M0 / c') * (t * δ * S.snorm d) := le_mul_of_one_le_left hX (le_max_left _ _)
      _ = _ := by ring
  · refine (anorm_sum_le S _ _
      (fun x' hx' => hA _ (hP x' (Finset.mem_of_mem_erase hx') y hyW).1)
      (mul_nonneg (div_nonneg (mul_nonneg hK hM00) hc'.le) hX) hu).trans ?_
    calc K * M0 / c' * (t * δ * S.snorm d) ≤ max 1 (K * M0 / c') * (t * δ * S.snorm d) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hX
      _ = _ := by ring

end

end AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance
