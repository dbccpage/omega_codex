import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormLemmas

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Filter

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def gaussWeightTerm (f : S.PS) (t : Fin S.g →₀ ℕ) : ℝ := ‖coeff t f‖ * t.prod (S.rad · ^ ·)

lemma w_gauss_eq (f : S.PS) : S.gauss f = ⨆ t, gaussWeightTerm S f t := rfl

lemma w_radPow_pos (t : Fin S.g →₀ ℕ) : 0 < t.prod (S.rad · ^ ·) :=
  Finset.prod_pos fun i _ => pow_pos (aedeca_rad_pos S i) _

lemma gaussWeightTerm_nonneg (f : S.PS) (t : Fin S.g →₀ ℕ) : 0 ≤ gaussWeightTerm S f t :=
  mul_nonneg (norm_nonneg _) (w_radPow_pos S t).le

lemma gaussWeightTerm_le {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (t : Fin S.g →₀ ℕ) :
    gaussWeightTerm S f t ≤ S.gauss f :=
  le_ciSup (hasGaussNorm_rad_of_mem_restricted S hf) t

lemma w_gauss_le {f : S.PS} {C : ℝ} (h : ∀ t, gaussWeightTerm S f t ≤ C) : S.gauss f ≤ C :=
  ciSup_le h

lemma gaussWeightTerm_tendsto {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    Tendsto (gaussWeightTerm S f) cofinite (nhds 0) :=
  (Subring.mem_inf.1 hf).1

lemma w_achieve {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (hpos : 0 < S.gauss f) :
    ∃ t, gaussWeightTerm S f t = S.gauss f := by
  set N := S.gauss f with hN
  have hev : ∀ᶠ t in cofinite, gaussWeightTerm S f t < N / 2 :=
    (gaussWeightTerm_tendsto S hf).eventually (gt_mem_nhds (half_pos hpos))
  have hs : {t | ¬ gaussWeightTerm S f t < N / 2}.Finite := Filter.eventually_cofinite.mp hev
  by_contra hne
  push Not at hne
  have hlt : ∀ t, gaussWeightTerm S f t < N := fun t =>
    lt_of_le_of_ne (gaussWeightTerm_le S hf t) (hne t)
  set B : NNReal := hs.toFinset.sup (fun t => ⟨gaussWeightTerm S f t, gaussWeightTerm_nonneg S f t⟩) with hB
  have hBN : (B : ℝ) < N := by
    have hN0 : (⊥ : NNReal) < ⟨N, hpos.le⟩ := by
      show (0 : NNReal) < ⟨N, hpos.le⟩
      exact hpos
    have := (Finset.sup_lt_iff (f := fun t => (⟨gaussWeightTerm S f t, gaussWeightTerm_nonneg S f t⟩ : NNReal))
      (s := hs.toFinset) hN0).mpr (fun t _ => hlt t)
    exact this
  have hall : ∀ t, gaussWeightTerm S f t ≤ max (B : ℝ) (N / 2) := by
    intro t
    by_cases ht : t ∈ hs.toFinset
    · refine le_trans ?_ (le_max_left _ _)
      have := Finset.le_sup (f := fun t => (⟨gaussWeightTerm S f t, gaussWeightTerm_nonneg S f t⟩ : NNReal)) ht
      exact this
    · rw [Set.Finite.mem_toFinset] at ht
      simp only [Set.mem_setOf_eq, not_not] at ht
      exact le_trans ht.le (le_max_right _ _)
  have := w_gauss_le S hall
  rw [← hN] at this
  have hmax : max (B : ℝ) (N / 2) < N := max_lt hBN (half_lt_self hpos)
  linarith

theorem w_gauss_mul_eq {f g : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (hg : g ∈ S.PolydiscTateAlgebra ⊤) :
    S.gauss (f * g) = S.gauss f * S.gauss g := by
  classical
  have hfg : f * g ∈ S.PolydiscTateAlgebra ⊤ := mul_mem hf hg
  rcases (gauss_nonneg₂ S f).eq_or_lt with hf0 | hfpos
  · have h := gauss_mul_le₂ S hf hg
    rw [← hf0, zero_mul] at h ⊢
    exact le_antisymm h (gauss_nonneg₂ S _)
  rcases (gauss_nonneg₂ S g).eq_or_lt with hg0 | hgpos
  · have h := gauss_mul_le₂ S hf hg
    rw [← hg0, mul_zero] at h ⊢
    exact le_antisymm h (gauss_nonneg₂ S _)
  set m : MonomialOrder (Fin S.g) := MonomialOrder.lex
  have hsf : {t | ¬ gaussWeightTerm S f t < S.gauss f / 2}.Finite := Filter.eventually_cofinite.mp
    ((gaussWeightTerm_tendsto S hf).eventually (gt_mem_nhds (half_pos hfpos)))
  have hsg : {t | ¬ gaussWeightTerm S g t < S.gauss g / 2}.Finite := Filter.eventually_cofinite.mp
    ((gaussWeightTerm_tendsto S hg).eventually (gt_mem_nhds (half_pos hgpos)))
  set Mf := hsf.toFinset.filter (fun t => gaussWeightTerm S f t = S.gauss f) with hMf
  set Mg := hsg.toFinset.filter (fun t => gaussWeightTerm S g t = S.gauss g) with hMg
  have memMf : ∀ t, gaussWeightTerm S f t = S.gauss f → t ∈ Mf := by
    intro t ht
    rw [hMf, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨?_, ht⟩
    simp only [Set.mem_setOf_eq, not_lt, ht]
    linarith
  have memMg : ∀ t, gaussWeightTerm S g t = S.gauss g → t ∈ Mg := by
    intro t ht
    rw [hMg, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨?_, ht⟩
    simp only [Set.mem_setOf_eq, not_lt, ht]
    linarith
  obtain ⟨t0, ht0⟩ := w_achieve S hf hfpos
  obtain ⟨s0, hs0⟩ := w_achieve S hg hgpos
  obtain ⟨i, hiM, hmin_i⟩ := Finset.exists_min_image Mf (fun t => m.toSyn t) ⟨t0, memMf t0 ht0⟩
  obtain ⟨j, hjM, hmin_j⟩ := Finset.exists_min_image Mg (fun t => m.toSyn t) ⟨s0, memMg s0 hs0⟩
  have hi : gaussWeightTerm S f i = S.gauss f := (Finset.mem_filter.mp hiM).2
  have hj : gaussWeightTerm S g j = S.gauss g := (Finset.mem_filter.mp hjM).2
  apply MvPowerSeries.gaussNorm_mul_eq_mul _ _ f g (hasGaussNorm_rad_of_mem_restricted S hf) (hasGaussNorm_rad_of_mem_restricted S hg)
    (hasGaussNorm_rad_of_mem_restricted S hfg) (fun a => norm_nonneg a) norm_zero
    IsUltrametricDist.isNonarchimedean_norm norm_mul norm_neg (fun x hx => norm_eq_zero.mp hx)
    (aedeca_rad_pos S)
  refine ⟨i, j, hi, hj, ?_⟩
  intro q hq hne
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hR : q.1.prod (S.rad · ^ ·) * q.2.prod (S.rad · ^ ·) =
      i.prod (S.rad · ^ ·) * j.prod (S.rad · ^ ·) := by
    rw [← aedeca_radPow_add, ← aedeca_radPow_add, hq]
  have hRpos : 0 < i.prod (S.rad · ^ ·) * j.prod (S.rad · ^ ·) :=
    mul_pos (w_radPow_pos S i) (w_radPow_pos S j)
  have hwt : gaussWeightTerm S f q.1 * gaussWeightTerm S g q.2 < gaussWeightTerm S f i * gaussWeightTerm S g j := by
    have h1 := gaussWeightTerm_le S hf q.1
    have h2 := gaussWeightTerm_le S hg q.2
    have h1n := gaussWeightTerm_nonneg S f q.1
    have h2n := gaussWeightTerm_nonneg S g q.2
    rw [hi, hj]
    by_cases e1 : gaussWeightTerm S f q.1 = S.gauss f
    · by_cases e2 : gaussWeightTerm S g q.2 = S.gauss g
      · exfalso
        apply hne
        have l1 := hmin_i q.1 (memMf _ e1)
        have l2 := hmin_j q.2 (memMg _ e2)
        have hsum : m.toSyn q.1 + m.toSyn q.2 = m.toSyn i + m.toSyn j := by
          rw [← map_add, ← map_add, hq]
        have a1 : m.toSyn (q.1 + j) = m.toSyn (i + j) := by
          apply le_antisymm
          · rw [map_add, map_add, ← hsum]; exact add_le_add_right l2 _
          · rw [map_add, map_add]; exact add_le_add_left l1 _
        have a2 : m.toSyn (i + q.2) = m.toSyn (i + j) := by
          apply le_antisymm
          · rw [map_add, map_add, ← hsum]; exact add_le_add_left l1 _
          · rw [map_add, map_add]; exact add_le_add_right l2 _
        have b1 := add_right_cancel (m.toSyn.injective a1)
        have b2 := add_left_cancel (m.toSyn.injective a2)
        exact Prod.ext b1 b2
      · have e2' : gaussWeightTerm S g q.2 < S.gauss g := lt_of_le_of_ne h2 e2
        calc gaussWeightTerm S f q.1 * gaussWeightTerm S g q.2 ≤ S.gauss f * gaussWeightTerm S g q.2 :=
              mul_le_mul_of_nonneg_right h1 h2n
          _ < S.gauss f * S.gauss g := mul_lt_mul_of_pos_left e2' hfpos
    · have e1' : gaussWeightTerm S f q.1 < S.gauss f := lt_of_le_of_ne h1 e1
      calc gaussWeightTerm S f q.1 * gaussWeightTerm S g q.2 ≤ gaussWeightTerm S f q.1 * S.gauss g :=
            mul_le_mul_of_nonneg_left h2 h1n
        _ < S.gauss f * S.gauss g := mul_lt_mul_of_pos_right e1' hgpos
  unfold gaussWeightTerm at hwt
  have e : ∀ a b c d : ℝ, a * c * (b * d) = a * b * (c * d) := fun a b c d => by ring
  rw [e ‖coeff q.1 f‖ ‖coeff q.2 g‖, e ‖coeff i f‖ ‖coeff j g‖, hR] at hwt
  rw [norm_mul]
  exact lt_of_mul_lt_mul_right hwt hRpos.le

lemma w_gauss_one : S.gauss 1 = 1 := by
  apply le_antisymm (gauss_one_le S)
  have := gaussWeightTerm_le S (one_mem (S.PolydiscTateAlgebra ⊤)) 0
  unfold gaussWeightTerm at this
  simpa using this

lemma w_gauss_add_eq {a b : S.PS} (ha : a ∈ S.PolydiscTateAlgebra ⊤) (hb : b ∈ S.PolydiscTateAlgebra ⊤)
    (h : S.gauss b < S.gauss a) : S.gauss (a + b) = S.gauss a := by
  apply le_antisymm
  · exact (gauss_add_le_max S ha hb).trans (max_le le_rfl h.le)
  · have h2 := gauss_add_le_max S (add_mem ha hb) (neg_mem hb)
    rw [add_neg_cancel_right, gauss_neg] at h2
    by_contra hc
    push Not at hc
    exact absurd h2 (not_le.mpr (max_lt hc h))

lemma w_gauss_eq_of_sub_lt {a b : S.PS} (ha : a ∈ S.PolydiscTateAlgebra ⊤) (hb : b ∈ S.PolydiscTateAlgebra ⊤)
    (h : S.gauss (a - b) < S.gauss b) : S.gauss a = S.gauss b := by
  have e : a = b + (a - b) := by ring
  rw [e]
  exact w_gauss_add_eq S hb (sub_mem ha hb) h

lemma w_gauss_sum_lt {ι : Type*} (s : Finset ι) (f : ι → S.PS) {C : ℝ} (hC : 0 < C)
    (hf : ∀ i ∈ s, f i ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (f i) < C) :
    (∑ i ∈ s, f i) ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (∑ i ∈ s, f i) < C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨zero_mem _, by rw [gauss_zero₂]; exact hC⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨add_mem h1.1 h2.1, lt_of_le_of_lt (gauss_add_le_max S h1.1 h2.1) (max_lt h1.2 h2.2)⟩

lemma w_radPow_add_single (t : Fin S.g →₀ ℕ) (i : Fin S.g) :
    (t + Finsupp.single i 1).prod (S.rad · ^ ·) = t.prod (S.rad · ^ ·) * S.rad i := by
  rw [aedeca_radPow_add]
  congr 1
  rw [Finsupp.prod_single_index] <;> simp

lemma w_pderiv_mem {F : Subfield Cp} {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra F) (i : Fin S.g) :
    pderiv (R := Cp) i f ∈ S.PolydiscTateAlgebra F := by
  have hf' : f ∈ S.PolydiscTateAlgebra ⊤ := Subring.mem_inf.2 ⟨(Subring.mem_inf.1 hf).1,
    show ∀ I, MvPowerSeries.coeff I f ∈ (⊤ : Subfield Cp) from fun _ => Subfield.mem_top _⟩
  refine Subring.mem_inf.2 ⟨?_, ?_⟩
  ·
    have hinj : Function.Injective (fun m : Fin S.g →₀ ℕ => m + Finsupp.single i 1) :=
      fun a b h => add_right_cancel h
    have ht := (gaussWeightTerm_tendsto S hf').comp hinj.tendsto_cofinite
    have ht2 : Tendsto (fun m => gaussWeightTerm S f (m + Finsupp.single i 1) / S.rad i) cofinite
        (nhds 0) := by
      have := ht.div_const (S.rad i)
      simpa using this
    refine squeeze_zero (fun m => ?_) (fun m => ?_) ht2
    · exact mul_nonneg (norm_nonneg _) (w_radPow_pos S m).le
    · show ‖coeff m (pderiv (R := Cp) i f)‖ * m.prod (S.rad · ^ ·) ≤ _
      rw [le_div_iff₀ (aedeca_rad_pos S i), coeff_pderiv, norm_mul]
      unfold gaussWeightTerm
      rw [w_radPow_add_single]
      have h1 : ‖((m i : Cp) + 1)‖ ≤ 1 := by
        have := IsUltrametricDist.norm_natCast_le_one Cp (m i + 1)
        push_cast at this; exact this
      have h0 := (w_radPow_pos S m).le
      have h00 := (aedeca_rad_pos S i).le
      calc ‖coeff (m + Finsupp.single i 1) f‖ * ‖((m i : Cp) + 1)‖ * m.prod (S.rad · ^ ·) * S.rad i
          ≤ ‖coeff (m + Finsupp.single i 1) f‖ * 1 * m.prod (S.rad · ^ ·) * S.rad i := by gcongr
        _ = _ := by ring
  · intro m
    rw [coeff_pderiv]
    exact mul_mem ((Subring.mem_inf.1 hf).2 _) (add_mem (by exact_mod_cast natCast_mem F (m i))
      (one_mem F))

lemma w_gauss_pderiv_le {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (i : Fin S.g) :
    S.rad i * S.gauss (pderiv (R := Cp) i f) ≤ S.gauss f := by
  rw [mul_comm, ← le_div_iff₀ (aedeca_rad_pos S i)]
  apply w_gauss_le
  intro m
  rw [le_div_iff₀ (aedeca_rad_pos S i)]
  unfold gaussWeightTerm
  rw [coeff_pderiv, norm_mul]
  have h2 := gaussWeightTerm_le S hf (m + Finsupp.single i 1)
  unfold gaussWeightTerm at h2
  rw [w_radPow_add_single] at h2
  have h1 : ‖((m i : Cp) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one Cp (m i + 1)
    push_cast at this; exact this
  have h0 := (w_radPow_pos S m).le
  have h00 := (aedeca_rad_pos S i).le
  calc ‖coeff (m + Finsupp.single i 1) f‖ * ‖((m i : Cp) + 1)‖ * m.prod (S.rad · ^ ·) * S.rad i
      ≤ ‖coeff (m + Finsupp.single i 1) f‖ * 1 * m.prod (S.rad · ^ ·) * S.rad i := by gcongr
    _ = ‖coeff (m + Finsupp.single i 1) f‖ * (m.prod (S.rad · ^ ·) * S.rad i) := by ring
    _ ≤ S.gauss f := h2

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
