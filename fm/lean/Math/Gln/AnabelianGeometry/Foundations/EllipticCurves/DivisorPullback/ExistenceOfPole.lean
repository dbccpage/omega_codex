import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.PicardMap
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace LtL_E3_G
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A LtL_E2_B LtL_E3_A LtL_E3_B LtL_E3_C LtL_E3_D LtL_E3_E LtL_E3_F WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem deg_single (hdeg : ∀ W : HPlace K L, W.deg = 1) (Q : HPlace K L) (n : ℤ) : HDiv.deg (Finsupp.single Q n) = n := by
  unfold HDiv.deg; rw [Finsupp.sum_single_index (by simp), hdeg, Nat.cast_one, mul_one]

theorem deg_sum (hdeg : ∀ W : HPlace K L, W.deg = 1) (D : HDiv K L) : HDiv.deg D = ∑ Q ∈ D.support, D Q := by
  unfold HDiv.deg Finsupp.sum; simp only [hdeg, Nat.cast_one, mul_one]

theorem deg_pos (hdeg : ∀ W : HPlace K L, W.deg = 1) {D : HDiv K L} (hn : ∀ W, 0 ≤ D W) {Q : HPlace K L} (hQ : 0 < D Q) :
    0 < HDiv.deg D := by
  rw [deg_sum hdeg]
  exact lt_of_lt_of_le hQ (Finset.single_le_sum (fun W _ => hn W) (Finsupp.mem_support_iff.2 hQ.ne'))

theorem deg_nonneg (hdeg : ∀ W : HPlace K L, W.deg = 1) {D : HDiv K L} (hn : ∀ W, 0 ≤ D W) : 0 ≤ HDiv.deg D := by
  rw [deg_sum hdeg]; exact Finset.sum_nonneg fun W _ => hn W

theorem mem_P0 (hdeg : ∀ W : HPlace K L, W.deg = 1) (Q0 : HPlace K L) (D : HDiv K L) (hD : HDiv.deg D = 0) :
    (QuotientAddGroup.mk D : Pic K L) ∈ P0 K L := by
  have key : ∀ D : HDiv K L, (QuotientAddGroup.mk D : Pic K L) - HDiv.deg D • (QuotientAddGroup.mk (Finsupp.single Q0 1) : Pic K L) ∈ P0 K L := by
    intro D
    refine Finsupp.induction D ?_ ?_
    · have : HDiv.deg (0 : HDiv K L) = 0 := by simp [HDiv.deg]
      rw [this, zero_smul, sub_zero]; exact zero_mem _
    · intro Q n f _ _ ih
      have hdd : HDiv.deg (Finsupp.single Q n + f) = n + HDiv.deg f := by
        rw [show HDiv.deg (Finsupp.single Q n + f) = degHom K L (Finsupp.single Q n + f) from rfl, map_add]
        exact congrArg (· + _) (deg_single hdeg Q n)
      rw [hdd, QuotientAddGroup.mk_add, add_smul]
      have e : (QuotientAddGroup.mk (Finsupp.single Q n) : Pic K L) + QuotientAddGroup.mk f -
          (n • (QuotientAddGroup.mk (Finsupp.single Q0 1) : Pic K L) + HDiv.deg f • QuotientAddGroup.mk (Finsupp.single Q0 1)) =
          n • df Q Q0 + ((QuotientAddGroup.mk f : Pic K L) - HDiv.deg f • QuotientAddGroup.mk (Finsupp.single Q0 1)) := by
        rw [df, ← Finsupp.smul_single_one Q n, QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_sub, smul_sub]; abel
      rw [e]
      have hdf : df Q Q0 ∈ P0 K L := AddSubgroup.subset_closure ⟨Q, Q0, rfl⟩
      exact add_mem (zsmul_mem hdf n) ih
  have := key D
  rwa [hD, zero_smul, sub_zero] at this

theorem picardPushforward_mk (a : K) (u : PtL a L) (hP : IsPointPushforward a u (pu a u)) (D : HDiv K L) :
    pu a u (QuotientAddGroup.mk D) = sv a u D := by
  have : (pu a u).comp (QuotientAddGroup.mk' (Prin K L)) = sv a u := by
    apply Finsupp.addHom_ext
    intro Q n
    rw [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, pu_mk_single a u hP Q n, sv_single_eq_smul_vp]
  exact congrArg (fun φ => φ D) this

theorem sv_eq_deg_smul (a : K) (hdeg : ∀ W : HPlace K L, W.deg = 1) (u : PtL a L) (P : Pt a) (D : HDiv K L)
    (hD : ∀ Q, D Q ≠ 0 → vp a u Q = P) : sv a u D = HDiv.deg D • P := by
  rw [deg_sum hdeg, Finset.sum_smul]
  unfold sv
  rw [Finsupp.liftAddHom_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [zmultiplesHom_apply, hD Q (Finsupp.mem_support_iff.1 hQ)]

theorem exists_pole [IsAlgClosed K] (hF : IsFunField K L) {x : L} (hx : x ∉ Set.range (algebraMap K L)) : ∃ Q : HPlace K L, x ∉ Q.1 := by
  by_contra hc
  push Not at hc
  have hB := PadicSections.V.CBaseT_base K L hF
  have hin : ∀ f : L, (∀ Q : HPlace K L, f ∈ Q.1) → f ∈ LSp (0 : HDiv K L) := by
    intro f hf
    apply Submodule.subset_span
    intro V t _
    rw [Finsupp.zero_apply, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff _).2 (hf V)
  have h1 : (⟨1, hin 1 fun Q => Q.1.one_mem⟩ : LSp (0 : HDiv K L)) ≠ 0 := by
    intro e; exact one_ne_zero (congrArg Subtype.val e)
  obtain ⟨c, hc'⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hB.2.2.2.1 ⟨x, hin x hc⟩
  apply hx
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc'
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

end LtL_E3_G
end PadicSections.G.LocalCurveModels
