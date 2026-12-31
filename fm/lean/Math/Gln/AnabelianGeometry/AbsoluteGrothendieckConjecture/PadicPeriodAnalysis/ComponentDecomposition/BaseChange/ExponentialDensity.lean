import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.FromDensity

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
  AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def isExpCombination (S : W4Base p Cp G) (C1 : Subfield Cp) (h : S.PS) : Prop :=
  ∃ (u : Finset (padicRationalSpace p S.h)) (d : padicRationalSpace p S.h → Cp), (∀ t ∈ u, t ∈ S.T ∧ d t ∈ C1) ∧
    h = ∑ t ∈ u, MvPowerSeries.C (d t) * S.expLin (S.lin t)

open Classical in
theorem isExpCombination_extend (S : W4Base p Cp G) (u v : Finset (padicRationalSpace p S.h)) (huv : u ⊆ v)
    (d : padicRationalSpace p S.h → Cp) :
    ∑ t ∈ u, MvPowerSeries.C (d t) * S.expLin (S.lin t) =
      ∑ t ∈ v, MvPowerSeries.C (if t ∈ u then d t else 0) * S.expLin (S.lin t) := by
  classical
  rw [← Finset.sum_subset huv (f := fun t => MvPowerSeries.C (if t ∈ u then d t else 0) * S.expLin (S.lin t))]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [if_pos ht]
  · intro t _ ht
    rw [if_neg ht, map_zero, zero_mul]

theorem isExpCombination_add (S : W4Base p Cp G) (C1 : Subfield Cp) {h1 h2 : S.PS}
    (h1c : isExpCombination S C1 h1) (h2c : isExpCombination S C1 h2) : isExpCombination S C1 (h1 + h2) := by
  classical
  obtain ⟨u1, d1, hu1, rfl⟩ := h1c
  obtain ⟨u2, d2, hu2, rfl⟩ := h2c
  refine ⟨u1 ∪ u2, fun t => (if t ∈ u1 then d1 t else 0) + (if t ∈ u2 then d2 t else 0),
    fun t ht => ⟨?_, ?_⟩, ?_⟩
  · rcases Finset.mem_union.1 ht with h | h
    · exact (hu1 t h).1
    · exact (hu2 t h).1
  · refine add_mem ?_ ?_
    · split_ifs with h
      · exact (hu1 t h).2
      · exact zero_mem _
    · split_ifs with h
      · exact (hu2 t h).2
      · exact zero_mem _
  · rw [isExpCombination_extend S u1 (u1 ∪ u2) Finset.subset_union_left d1,
      isExpCombination_extend S u2 (u1 ∪ u2) Finset.subset_union_right d2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_add, add_mul]

theorem isExpCombination_mul (S : W4Base p Cp G) (C1 : Subfield Cp) {h1 h2 : S.PS}
    (h1c : isExpCombination S C1 h1) (h2c : isExpCombination S C1 h2) : isExpCombination S C1 (h1 * h2) := by
  classical
  obtain ⟨u1, d1, hu1, rfl⟩ := h1c
  obtain ⟨u2, d2, hu2, rfl⟩ := h2c
  set P := u1 ×ˢ u2 with hP
  refine ⟨P.image (fun q => q.1 + q.2),
    fun τ => ∑ q ∈ P with q.1 + q.2 = τ, d1 q.1 * d2 q.2, fun τ hτ => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
    exact AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.add_mem_small₂ S (hu1 _ hq1).1 (hu2 _ hq2).1
  · refine sum_mem fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    exact mul_mem (hu1 _ hq1).2 (hu2 _ hq2).2
  · rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : padicRationalSpace p S.h × padicRationalSpace p S.h => q.1 + q.2)
      (t := P.image (fun q => q.1 + q.2)) (fun q hq => Finset.mem_image_of_mem _ hq)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqτ : q.1 + q.2 = τ := (Finset.mem_filter.1 hq).2
    rw [← hqτ, aedeca_lin_add, aedeca_expLin_add, map_mul]
    ring


theorem isExpCombination_mem (S : W4Base p Cp G) (C1 : Subfield Cp) {h : S.PS}
    (hc : isExpCombination S C1 h) : h ∈ S.PolydiscTateAlgebra ⊤ := by
  obtain ⟨u, d, hu, rfl⟩ := hc
  exact sum_mem fun t ht => mul_mem (fieldLift_C_mem_OP_top S _)
    (OP_le_top S _ (AbsoluteGrothendieck.PadicPeriodAnalysis.R.expLin_lin_mem_OP S (hu t ht).1))

theorem isExpCombination_C (S : W4Base p Cp G) (C1 : Subfield Cp) {c : Cp} (hc : c ∈ C1) :
    isExpCombination S C1 (MvPowerSeries.C c) := by
  refine ⟨{0}, fun _ => c, fun t ht => ?_, ?_⟩
  · rw [Finset.mem_singleton.1 ht]; exact ⟨AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.zero_mem_small S, hc⟩
  · rw [Finset.sum_singleton, aedeca_lin_zero, aedeca_expLin_zero, mul_one]

theorem isExpCombination_neg (S : W4Base p Cp G) (C1 : Subfield Cp) {h : S.PS}
    (hc : isExpCombination S C1 h) : isExpCombination S C1 (-h) := by
  obtain ⟨u, d, hu, rfl⟩ := hc
  refine ⟨u, fun t => -d t, fun t ht => ⟨(hu t ht).1, neg_mem (hu t ht).2⟩, ?_⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_neg, neg_mul]

def isExpCombinationLimit (S : W4Base p Cp G) (C1 : Subfield Cp) (g : S.PS) : Prop :=
  g ∈ S.PolydiscTateAlgebra ⊤ ∧ ∀ ε : ℝ, 0 < ε → ∃ h : S.PS, isExpCombination S C1 h ∧ S.gauss (g - h) ≤ ε

theorem isExpCombinationLimit_of_isComb (S : W4Base p Cp G) (C1 : Subfield Cp) {g : S.PS}
    (hg : isExpCombination S C1 g) : isExpCombinationLimit S C1 g :=
  ⟨isExpCombination_mem S C1 hg, fun ε hε => ⟨g, hg, by rw [sub_self, gauss_zero₂]; exact hε.le⟩⟩

theorem isExpCombinationLimit_add (S : W4Base p Cp G) (C1 : Subfield Cp) {g1 g2 : S.PS}
    (h1 : isExpCombinationLimit S C1 g1) (h2 : isExpCombinationLimit S C1 g2) :
    isExpCombinationLimit S C1 (g1 + g2) := by
  refine ⟨add_mem h1.1 h2.1, fun ε hε => ?_⟩
  obtain ⟨k1, hk1, hd1⟩ := h1.2 ε hε
  obtain ⟨k2, hk2, hd2⟩ := h2.2 ε hε
  refine ⟨k1 + k2, isExpCombination_add S C1 hk1 hk2, ?_⟩
  rw [show g1 + g2 - (k1 + k2) = (g1 - k1) + (g2 - k2) by ring]
  exact (gauss_add_le_max S (sub_mem h1.1 (isExpCombination_mem S C1 hk1))
    (sub_mem h2.1 (isExpCombination_mem S C1 hk2))).trans (max_le hd1 hd2)

theorem isExpCombinationLimit_neg (S : W4Base p Cp G) (C1 : Subfield Cp) {g : S.PS}
    (h : isExpCombinationLimit S C1 g) : isExpCombinationLimit S C1 (-g) := by
  refine ⟨neg_mem h.1, fun ε hε => ?_⟩
  obtain ⟨k, hk, hd⟩ := h.2 ε hε
  refine ⟨-k, isExpCombination_neg S C1 hk, ?_⟩
  rw [show -g - -k = -(g - k) by ring, gauss_neg]
  exact hd

theorem isExpCombinationLimit_mul (S : W4Base p Cp G) (C1 : Subfield Cp) {g1 g2 : S.PS}
    (h1 : isExpCombinationLimit S C1 g1) (h2 : isExpCombinationLimit S C1 g2) :
    isExpCombinationLimit S C1 (g1 * g2) := by
  refine ⟨mul_mem h1.1 h2.1, fun ε hε => ?_⟩
  set A := S.gauss g1 with hA
  set B := S.gauss g2 with hB
  have hA0 : 0 ≤ A := gauss_nonneg₂ S _
  have hB0 : 0 ≤ B := gauss_nonneg₂ S _
  set δ := min 1 (ε / (A + B + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (A + B + 1) ≤ ε := by
    have := min_le_right 1 (ε / (A + B + 1))
    rw [← hδ] at this
    calc δ * (A + B + 1) ≤ ε / (A + B + 1) * (A + B + 1) :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  obtain ⟨k1, hk1, hd1⟩ := h1.2 δ hδ0
  obtain ⟨k2, hk2, hd2⟩ := h2.2 δ hδ0
  have hk1m := isExpCombination_mem S C1 hk1
  have hk2m := isExpCombination_mem S C1 hk2
  refine ⟨k1 * k2, isExpCombination_mul S C1 hk1 hk2, ?_⟩
  have hgk2 : S.gauss k2 ≤ B + 1 := by
    have := gauss_add_le_max S h2.1 (sub_mem hk2m h2.1)
    rw [add_sub_cancel] at this
    refine this.trans (max_le (by linarith) ?_)
    rw [← neg_sub, gauss_neg]
    linarith
  rw [show g1 * g2 - k1 * k2 = g1 * (g2 - k2) + (g1 - k1) * k2 by ring]
  refine (gauss_add_le_max S (mul_mem h1.1 (sub_mem h2.1 hk2m))
    (mul_mem (sub_mem h1.1 hk1m) hk2m)).trans (max_le ?_ ?_)
  · rw [AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_gauss_mul_eq S h1.1 (sub_mem h2.1 hk2m)]
    calc A * S.gauss (g2 - k2) ≤ A * δ := mul_le_mul_of_nonneg_left hd2 hA0
      _ ≤ δ * (A + B + 1) := by nlinarith
      _ ≤ ε := hδε
  · rw [AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_gauss_mul_eq S (sub_mem h1.1 hk1m) hk2m]
    calc S.gauss (g1 - k1) * S.gauss k2 ≤ δ * (B + 1) :=
          mul_le_mul hd1 hgk2 (gauss_nonneg₂ S _) hδ0.le
      _ ≤ δ * (A + B + 1) := by nlinarith
      _ ≤ ε := hδε

theorem den1_of_gens (S : W4Base p Cp G) (C1 : Subfield Cp)
    (hs : isExpCombinationLimit S C1 (MvPowerSeries.X 0))
    (hst : ∀ j : Fin S.d, isExpCombinationLimit S C1 (MvPowerSeries.C (S.ta j.succ) * MvPowerSeries.X 0))
    (hu : ∀ l : Fin S.e, isExpCombinationLimit S C1 (MvPowerSeries.X l.succ)) :
    expSumsGaussDense S C1 := by
  have key : ∀ g ∈ lieCoordPolySubring S C1, isExpCombinationLimit S C1 g := by
    intro g hg
    induction hg using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ((⟨c, hc, rfl⟩ | hx) | ⟨j, rfl⟩) | ⟨l, rfl⟩
      · exact isExpCombinationLimit_of_isComb S C1 (isExpCombination_C S C1 hc)
      · rw [Set.mem_singleton_iff.1 hx]; exact hs
      · exact hst j
      · exact hu l
    | zero =>
      have := isExpCombinationLimit_of_isComb S C1 (isExpCombination_C S C1 (zero_mem C1))
      rwa [map_zero] at this
    | one =>
      have := isExpCombinationLimit_of_isComb S C1 (isExpCombination_C S C1 (one_mem C1))
      rwa [map_one] at this
    | add x y _ _ hx hy => exact isExpCombinationLimit_add S C1 hx hy
    | neg x _ hx => exact isExpCombinationLimit_neg S C1 hx
    | mul x y _ _ hx hy => exact isExpCombinationLimit_mul S C1 hx hy
  intro g hg ε hε
  obtain ⟨h, ⟨u, d, hud, rfl⟩, hgh⟩ := (key g hg).2 ε hε
  exact ⟨u, d, hud, hgh⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
