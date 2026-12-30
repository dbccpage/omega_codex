import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRochDuality.Defs

universe u

namespace PadicSections
namespace K

open B V

section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private theorem isUnif_valuation_zpow_neg_le_of_le {W : HPlace k F} {t : F} (ht : IsUnif W t) {m n : ℤ} (h : m ≤ n) :
    W.1.valuation t ^ (-m) ≤ W.1.valuation t ^ (-n) :=
  zpow_le_zpow_right_of_le_one₀ (pos_iff_ne_zero.2 (Voc_unif_ne_zero W ht)) ht.1.le (neg_le_neg h)

private theorem offPointSpace_mono (P0 : HPlace k F) {D E : HDiv k F} (h : D ≤ E) :
    OrderBoundedAwaySubmodule P0 D ≤ OrderBoundedAwaySubmodule P0 E :=
  Submodule.span_mono fun _ hf W t hW ht => (hf W t hW ht).trans (isUnif_valuation_zpow_neg_le_of_le ht (h W))

private theorem atPointSpace_mono (P0 : HPlace k F) {D E : HDiv k F} (h : D ≤ E) :
    OrderBoundedAtSubmodule P0 D ≤ OrderBoundedAtSubmodule P0 E :=
  Submodule.span_mono fun _ hf t ht => (hf t ht).trans (isUnif_valuation_zpow_neg_le_of_le ht (h P0))

private theorem sumSpace_mono (P0 : HPlace k F) {D E : HDiv k F} (h : D ≤ E) :
    OrderBoundedSumSubmodule P0 D ≤ OrderBoundedSumSubmodule P0 E :=
  sup_le_sup (offPointSpace_mono P0 h) (atPointSpace_mono P0 h)

private noncomputable def DivisorUpdateAt (P0 : HPlace k F) (E : HDiv k F) (N : ℤ) : HDiv k F :=
  E + Finsupp.single P0 (N - E P0)

private theorem divisorUpdateAt_at (P0 : HPlace k F) (E : HDiv k F) (N : ℤ) :
    DivisorUpdateAt P0 E N P0 = N := by
  simp [DivisorUpdateAt]

private theorem divisorUpdateAt_ne (P0 : HPlace k F) (E : HDiv k F) (N : ℤ) {W : HPlace k F}
    (hW : W ≠ P0) : DivisorUpdateAt P0 E N W = E W := by
  simp [DivisorUpdateAt, Ne.symm hW]

private theorem divisorUpdateAt_deg (P0 : HPlace k F) (h1 : P0.deg = 1) (E : HDiv k F) (N : ℤ) :
    HDiv.deg (DivisorUpdateAt P0 E N) = HDiv.deg E + (N - E P0) := by
  have e : HDiv.deg (DivisorUpdateAt P0 E N) =
      HDiv.deg E + HDiv.deg (Finsupp.single P0 (N - E P0)) := (degHom k F).map_add _ _
  rw [e]
  congr 1
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), h1]
  simp

private theorem divisorUpdateAt_sup (P0 : HPlace k F) (D₁ D₂ : HDiv k F) (N : ℤ) :
    DivisorUpdateAt P0 D₁ N ⊔ DivisorUpdateAt P0 D₂ N = DivisorUpdateAt P0 (D₁ ⊔ D₂) N := by
  ext W
  rw [Finsupp.sup_apply]
  by_cases hW : W = P0
  · subst hW
    rw [divisorUpdateAt_at, divisorUpdateAt_at, divisorUpdateAt_at, sup_idem]
  · rw [divisorUpdateAt_ne P0 _ N hW, divisorUpdateAt_ne P0 _ N hW, divisorUpdateAt_ne P0 _ N hW,
      Finsupp.sup_apply]

private theorem divisorUpdateAt_inf (P0 : HPlace k F) (D₁ D₂ : HDiv k F) (N : ℤ) :
    DivisorUpdateAt P0 D₁ N ⊓ DivisorUpdateAt P0 D₂ N = DivisorUpdateAt P0 (D₁ ⊓ D₂) N := by
  ext W
  rw [Finsupp.inf_apply]
  by_cases hW : W = P0
  · subst hW
    rw [divisorUpdateAt_at, divisorUpdateAt_at, divisorUpdateAt_at, inf_idem]
  · rw [divisorUpdateAt_ne P0 _ N hW, divisorUpdateAt_ne P0 _ N hW, divisorUpdateAt_ne P0 _ N hW,
      Finsupp.inf_apply]

private theorem divisor_deg_sup_add_deg_inf (X Y : HDiv k F) :
    HDiv.deg (X ⊔ Y) + HDiv.deg (X ⊓ Y) = HDiv.deg X + HDiv.deg Y := by
  have e : X ⊔ Y + X ⊓ Y = X + Y := by
    ext W
    simp only [Finsupp.add_apply, Finsupp.sup_apply, Finsupp.inf_apply]
    rcases le_total (X W) (Y W) with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h, add_comm]
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  have h1 : HDiv.deg (X ⊔ Y + X ⊓ Y) = HDiv.deg (X ⊔ Y) + HDiv.deg (X ⊓ Y) :=
    (degHom k F).map_add _ _
  have h2 : HDiv.deg (X + Y) = HDiv.deg X + HDiv.deg Y := (degHom k F).map_add _ _
  rw [← h1, ← h2, e]

private theorem mem_LSp_iff_orderBoundAway_and_orderBoundAt (hM : MemOrderBoundedSubmodules.{u}) (P0 : HPlace k F) (D : HDiv k F) (x : F) :
    x ∈ LSp D ↔ HasOrderBoundAwayFrom P0 D x ∧ HasOrderBoundAt P0 D x := by
  obtain ⟨hA, hO, hL⟩ := hM k F P0 D
  rw [hL, Submodule.mem_inf, hA, hO]

private theorem riemannRochSpace_mono_of_le (hM : MemOrderBoundedSubmodules.{u}) (P0 : HPlace k F) {D E : HDiv k F}
    (h : D ≤ E) : LSp D ≤ LSp E := by
  rw [(hM k F P0 D).2.2, (hM k F P0 E).2.2]
  exact inf_le_inf (offPointSpace_mono P0 h) (atPointSpace_mono P0 h)

private theorem LSp_inf_LSp (hM : MemOrderBoundedSubmodules.{u}) (P0 : HPlace k F) (X Y : HDiv k F) :
    LSp X ⊓ LSp Y = LSp (X ⊓ Y) := by
  ext x
  rw [Submodule.mem_inf, mem_LSp_iff_orderBoundAway_and_orderBoundAt hM P0, mem_LSp_iff_orderBoundAway_and_orderBoundAt hM P0, mem_LSp_iff_orderBoundAway_and_orderBoundAt hM P0]
  have key : ∀ (W : HPlace k F) (t : F), IsUnif W t →
      (W.1.valuation x ≤ W.1.valuation t ^ (-((X ⊓ Y) W)) ↔
        W.1.valuation x ≤ W.1.valuation t ^ (-(X W)) ∧
          W.1.valuation x ≤ W.1.valuation t ^ (-(Y W))) := by
    intro W t ht
    rw [Finsupp.inf_apply]
    rcases le_total (X W) (Y W) with h | h
    · rw [inf_eq_left.2 h]
      exact ⟨fun hx => ⟨hx, hx.trans (isUnif_valuation_zpow_neg_le_of_le ht h)⟩, fun hx => hx.1⟩
    · rw [inf_eq_right.2 h]
      exact ⟨fun hx => ⟨hx.trans (isUnif_valuation_zpow_neg_le_of_le ht h), hx⟩, fun hx => hx.2⟩
  unfold HasOrderBoundAwayFrom HasOrderBoundAt
  constructor
  · rintro ⟨⟨a1, o1⟩, ⟨a2, o2⟩⟩
    exact ⟨fun W t hW ht => (key W t ht).2 ⟨a1 W t hW ht, a2 W t hW ht⟩,
      fun t ht => (key P0 t ht).2 ⟨o1 t ht, o2 t ht⟩⟩
  · rintro ⟨a, o⟩
    exact ⟨⟨fun W t hW ht => ((key W t ht).1 (a W t hW ht)).1,
        fun t ht => ((key P0 t ht).1 (o t ht)).1⟩,
      ⟨fun W t hW ht => ((key W t ht).1 (a W t hW ht)).2,
        fun t ht => ((key P0 t ht).1 (o t ht)).2⟩⟩

private theorem mem_orderBoundedAway_of_mem_riemannRochSpace (hM : MemOrderBoundedSubmodules.{u}) (P0 : HPlace k F) (E : HDiv k F) (N : ℤ)
    {x : F} (hx : x ∈ LSp (DivisorUpdateAt P0 E N)) : x ∈ OrderBoundedAwaySubmodule P0 E := by
  rw [(hM k F P0 E).1]
  intro W t hW ht
  have h := ((mem_LSp_iff_orderBoundAway_and_orderBoundAt hM P0 _ x).1 hx).1 W t hW ht
  rwa [divisorUpdateAt_ne P0 E N hW] at h

end

theorem orderBoundedSumMaxEqSup_of_memOrderBounded (hM : MemOrderBoundedSubmodules.{u}) : OrderBoundedSumMaxEqSup.{u} := by
  intro hB hRR k F _ _ _ _ hF P0 D₁ D₂
  obtain ⟨⟨g, hg⟩, -, hdiv, -, -, hdeg1, -⟩ := hB k F hF
  apply le_antisymm
  swap
  · exact sup_le (sumSpace_mono P0 le_sup_left) (sumSpace_mono P0 le_sup_right)
  have hAO : ∀ E : HDiv k F, OrderBoundedAwaySubmodule P0 E ≤ OrderBoundedSumSubmodule P0 E ∧ OrderBoundedAtSubmodule P0 E ≤ OrderBoundedSumSubmodule P0 E :=
    fun E => ⟨le_sup_left, le_sup_right⟩
  refine sup_le ?_ ?_
  swap
  · rcases le_total (D₁ P0) (D₂ P0) with h | h
    · have e : OrderBoundedAtSubmodule P0 (D₁ ⊔ D₂) = OrderBoundedAtSubmodule P0 D₂ := by
        unfold OrderBoundedAtSubmodule HasOrderBoundAt
        rw [Finsupp.sup_apply, max_eq_right h]
      rw [e]
      exact (hAO D₂).2.trans le_sup_right
    · have e : OrderBoundedAtSubmodule P0 (D₁ ⊔ D₂) = OrderBoundedAtSubmodule P0 D₁ := by
        unfold OrderBoundedAtSubmodule HasOrderBoundAt
        rw [Finsupp.sup_apply, max_eq_left h]
      rw [e]
      exact (hAO D₁).2.trans le_sup_left
  refine Submodule.span_le.2 fun f hf => ?_
  suffices hs : f ∈ OrderBoundedAwaySubmodule P0 D₁ ⊔ OrderBoundedAwaySubmodule P0 D₂ from
    (sup_le_sup (hAO D₁).1 (hAO D₂).1) hs
  obtain ⟨M, hMf⟩ : ∃ M : ℤ, ∀ E : HDiv k F, M ≤ E P0 → HasOrderBoundAt P0 E f := by
    by_cases hf0 : f = 0
    · refine ⟨0, fun E _ t _ => ?_⟩
      rw [hf0, map_zero]
      exact zero_le
    · obtain ⟨Df, hDf⟩ := hdiv f hf0
      refine ⟨-Df P0, fun E hE t ht => ?_⟩
      rw [hDf P0 t ht]
      exact zpow_le_zpow_right_of_le_one₀ (pos_iff_ne_zero.2 (Voc_unif_ne_zero P0 ht)) ht.1.le
        (by linarith)
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 2 * (g : ℤ) + 1 + |M| + |HDiv.deg D₁| + |D₁ P0| +
      |HDiv.deg D₂| + |D₂ P0| + |HDiv.deg (D₁ ⊔ D₂)| + |(D₁ ⊔ D₂) P0| +
      |HDiv.deg (D₁ ⊓ D₂)| + |(D₁ ⊓ D₂) P0| := ⟨_, rfl⟩
  have a0 := abs_nonneg M
  have a1 := abs_nonneg (HDiv.deg D₁)
  have a2 := abs_nonneg (D₁ P0)
  have a3 := abs_nonneg (HDiv.deg D₂)
  have a4 := abs_nonneg (D₂ P0)
  have a5 := abs_nonneg (HDiv.deg (D₁ ⊔ D₂))
  have a6 := abs_nonneg ((D₁ ⊔ D₂) P0)
  have a7 := abs_nonneg (HDiv.deg (D₁ ⊓ D₂))
  have a8 := abs_nonneg ((D₁ ⊓ D₂) P0)
  have hb : ∀ E : HDiv k F, 2 * (g : ℤ) + 1 + |HDiv.deg E| + |E P0| ≤ N →
      2 * (g : ℤ) - 1 ≤ HDiv.deg (DivisorUpdateAt P0 E N) ∧
        (g : ℤ) + 2 ≤ HDiv.deg (DivisorUpdateAt P0 E N) + 1 - g := by
    intro E hE
    rw [divisorUpdateAt_deg P0 (hdeg1 P0)]
    have := le_abs_self (HDiv.deg E)
    have := neg_abs_le (HDiv.deg E)
    have := le_abs_self (E P0)
    constructor <;> linarith
  have rr : ∀ E : HDiv k F, 2 * (g : ℤ) + 1 + |HDiv.deg E| + |E P0| ≤ N →
      (Module.finrank k (LSp (DivisorUpdateAt P0 E N)) : ℤ) =
        HDiv.deg (DivisorUpdateAt P0 E N) + 1 - g :=
    fun E hE => hRR k F hF g hg _ (hb E hE).1
  have fin : ∀ E : HDiv k F, 2 * (g : ℤ) + 1 + |HDiv.deg E| + |E P0| ≤ N →
      FiniteDimensional k (LSp (DivisorUpdateAt P0 E N)) := by
    intro E hE
    apply Module.finite_of_finrank_pos
    have h1 := rr E hE
    have h2 := (hb E hE).2
    have h3 : (0 : ℤ) < Module.finrank k (LSp (DivisorUpdateAt P0 E N)) := by linarith
    exact_mod_cast h3
  have p1 : 2 * (g : ℤ) + 1 + |HDiv.deg D₁| + |D₁ P0| ≤ N := by rw [hN]; linarith
  have p2 : 2 * (g : ℤ) + 1 + |HDiv.deg D₂| + |D₂ P0| ≤ N := by rw [hN]; linarith
  have p3 : 2 * (g : ℤ) + 1 + |HDiv.deg (D₁ ⊔ D₂)| + |(D₁ ⊔ D₂) P0| ≤ N := by rw [hN]; linarith
  have p4 : 2 * (g : ℤ) + 1 + |HDiv.deg (D₁ ⊓ D₂)| + |(D₁ ⊓ D₂) P0| ≤ N := by rw [hN]; linarith
  have : FiniteDimensional k (LSp (DivisorUpdateAt P0 D₁ N)) := fin D₁ p1
  have : FiniteDimensional k (LSp (DivisorUpdateAt P0 D₂ N)) := fin D₂ p2
  have : FiniteDimensional k (LSp (DivisorUpdateAt P0 (D₁ ⊔ D₂) N)) := fin _ p3
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LSp (DivisorUpdateAt P0 D₁ N))
    (LSp (DivisorUpdateAt P0 D₂ N))
  rw [LSp_inf_LSp hM P0, divisorUpdateAt_inf] at hsum
  have hsumZ : (Module.finrank k ↥(LSp (DivisorUpdateAt P0 D₁ N) ⊔ LSp (DivisorUpdateAt P0 D₂ N)) : ℤ)
      + Module.finrank k (LSp (DivisorUpdateAt P0 (D₁ ⊓ D₂) N)) =
      Module.finrank k (LSp (DivisorUpdateAt P0 D₁ N)) +
        Module.finrank k (LSp (DivisorUpdateAt P0 D₂ N)) := by exact_mod_cast hsum
  have r1 := rr D₁ p1
  have r2 := rr D₂ p2
  have r3 := rr _ p3
  have r4 := rr _ p4
  have hds := divisor_deg_sup_add_deg_inf (DivisorUpdateAt P0 D₁ N) (DivisorUpdateAt P0 D₂ N)
  rw [divisorUpdateAt_sup, divisorUpdateAt_inf] at hds
  have hle : LSp (DivisorUpdateAt P0 D₁ N) ⊔ LSp (DivisorUpdateAt P0 D₂ N) ≤
      LSp (DivisorUpdateAt P0 (D₁ ⊔ D₂) N) := by
    rw [← divisorUpdateAt_sup]
    exact sup_le (riemannRochSpace_mono_of_le hM P0 le_sup_left) (riemannRochSpace_mono_of_le hM P0 le_sup_right)
  have heq : LSp (DivisorUpdateAt P0 D₁ N) ⊔ LSp (DivisorUpdateAt P0 D₂ N) =
      LSp (DivisorUpdateAt P0 (D₁ ⊔ D₂) N) := by
    by_contra hne
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
    have hltZ : (Module.finrank k ↥(LSp (DivisorUpdateAt P0 D₁ N) ⊔ LSp (DivisorUpdateAt P0 D₂ N)) : ℤ)
        < Module.finrank k (LSp (DivisorUpdateAt P0 (D₁ ⊔ D₂) N)) := by exact_mod_cast hlt
    linarith
  have hfL : f ∈ LSp (DivisorUpdateAt P0 (D₁ ⊔ D₂) N) := by
    rw [mem_LSp_iff_orderBoundAway_and_orderBoundAt hM P0]
    refine ⟨fun W t hW ht => ?_, hMf _ ?_⟩
    · rw [divisorUpdateAt_ne P0 _ N hW]
      exact hf W t hW ht
    · rw [divisorUpdateAt_at, hN]
      have := le_abs_self M
      linarith
  rw [← heq] at hfL
  obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.1 hfL
  exact Submodule.add_mem_sup (mem_orderBoundedAway_of_mem_riemannRochSpace hM P0 D₁ N ha) (mem_orderBoundedAway_of_mem_riemannRochSpace hM P0 D₂ N hb')

end K
end PadicSections
