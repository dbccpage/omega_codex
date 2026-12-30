import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.FibreStatements

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerLiftBaseChange

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p)

theorem mem_wf [Finite k] (q : ℕ) (hq : q = Nat.card k) (c : k) :
    om.om (algebraMap k (AlgebraicClosure k) c) ∈ TeichmullerWittSubring k om q := by
  apply Subring.subset_closure
  refine Or.inr ⟨_, ?_, rfl⟩
  show (algebraMap k (AlgebraicClosure k) c) ^ q = algebraMap k (AlgebraicClosure k) c
  have := Fintype.ofFinite k
  rw [← map_pow, hq, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem coe_teichmuller_pow_eq [Finite k] (q : ℕ) (hq : q = Nat.card k) (j : ℕ) (c : k) :
    ((tk om (q ^ j) c : ConstructionWittRing om (q ^ j)) : PadicAlgCl p) = om.om (algebraMap k (AlgebraicClosure k) c) := by
  have h := wf_mono om q j (mem_wf om q hq c)
  simp only [tk, dif_pos h]

theorem mk_teichmuller_pow_eq_map [Finite k] (q : ℕ) (hq : q = Nat.card k) (j κ : ℕ) (c : k) :
    (Ideal.Quotient.mk _ (tk om (q ^ j) c) : WittLevelRing om (q ^ j) κ) =
      iR om q j κ (Ideal.Quotient.mk _ (tk om q c)) := by
  have h := mem_wf om q hq c
  simp only [tk, dif_pos h, dif_pos (wf_mono om q j h)]
  rfl

theorem Yk_pow_eq_image [Finite k] (q : ℕ) (hq : q = Nat.card k) (j κ : ℕ) (Fs : Finset k) :
    TeichmullerLiftedPoints om (q ^ j) κ Fs = (TeichmullerLiftedPoints om q κ Fs).image (iR om q j κ) := by
  unfold TeichmullerLiftedPoints
  rw [Finset.image_image]
  apply Finset.image_congr
  intro c _
  exact mk_teichmuller_pow_eq_map om q hq j κ c

theorem norm_le (Q : ℕ) (z : PadicAlgCl p) (hz : z ∈ TeichmullerWittSubring k om Q) : ‖z‖ ≤ 1 := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, -, rfl⟩ | ⟨y, -, rfl⟩
    · rw [PadicAlgCl.norm_extends]
      exact PadicInt.norm_le_one a
    · by_cases hy : y = 0
      · rw [hy, om.zero, norm_zero]; exact zero_le_one
      · obtain ⟨n, hn, h⟩ := om.root y hy
        have h1 : ‖om.om y‖ ^ (p ^ n - 1) = 1 := by rw [← norm_pow, h, norm_one]
        have hp : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
        rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1]
  | zero => rw [norm_zero]; exact zero_le_one
  | one => rw [norm_one]
  | add x y _ _ hx hy => exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

theorem padicAlgCl_norm_p_lt_one₃ : ‖(p : PadicAlgCl p)‖ < 1 := by
  have : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by simp
  rw [this, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem injOn [Finite k] (q : ℕ) (hq : q = Nat.card k) (j κ : ℕ) (hκ : 1 ≤ κ) (Fs : Finset k) :
    Set.InjOn (iR om q j κ) (TeichmullerLiftedPoints om q κ Fs : Set (WittLevelRing om q κ)) := by
  intro x hx x' hx' h
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
  rw [← mk_teichmuller_pow_eq_map om q hq j κ, ← mk_teichmuller_pow_eq_map om q hq j κ, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨t, ht⟩ := h
  have h2 := congrArg (fun w : ConstructionWittRing om (q ^ j) => (w : PadicAlgCl p)) ht
  simp only [Subring.coe_mul, Subring.coe_pow, AddSubgroupClass.coe_sub, coe_teichmuller_pow_eq om q hq j] at h2
  have h3 : ‖om.om (algebraMap k (AlgebraicClosure k) c) - om.om (algebraMap k (AlgebraicClosure k) c')‖ < 1 := by
    rw [← h2, norm_mul, norm_pow]
    have ht1 := norm_le om (q ^ j) _ t.2
    have hpn : ‖((p : ConstructionWittRing om (q ^ j)) : PadicAlgCl p)‖ < 1 := by
      have : ((p : ConstructionWittRing om (q ^ j)) : PadicAlgCl p) = (p : PadicAlgCl p) := by simp
      rw [this]; exact padicAlgCl_norm_p_lt_one₃
    calc ‖(t : PadicAlgCl p)‖ * ‖((p : ConstructionWittRing om (q ^ j)) : PadicAlgCl p)‖ ^ κ
        ≤ 1 * ‖((p : ConstructionWittRing om (q ^ j)) : PadicAlgCl p)‖ ^ κ :=
          mul_le_mul_of_nonneg_right ht1 (pow_nonneg (norm_nonneg _) _)
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ (norm_nonneg _) hpn (by omega)
  have h4 := om.sep _ _ h3
  rw [(algebraMap k (AlgebraicClosure k)).injective h4]

end TeichmullerLiftBaseChange
end G
end PadicSections
