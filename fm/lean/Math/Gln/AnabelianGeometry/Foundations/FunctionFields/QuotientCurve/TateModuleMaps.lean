import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PicardMaps

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotC2

open PadicSections.B PadicSections.H.YFixQuotC

variable {K F1 F2 : Type} [Field K] [Field F1] [Field F2] [Algebra K F1] [Algebra K F2]

def tateModuleMap (p : ℕ) (A : PicardZero K F1 →+ PicardZero K F2) : TateMod K F1 p →+ TateMod K F2 p where
  toFun x := ⟨fun n => A (x.1 n), fun n => by
    refine ⟨?_, ?_⟩
    · change (p ^ n) • A (x.1 n) = 0
      rw [← map_nsmul]
      have h0 : (p ^ n) • x.1 n = 0 := (x.2 n).1
      rw [h0, map_zero]
    · change p • A (x.1 (n + 1)) = A (x.1 n)
      rw [← map_nsmul, (x.2 n).2]⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero A
  map_add' a b := by
    apply Subtype.ext
    funext n
    exact map_add A _ _

theorem tateModuleMap_apply (p : ℕ) (A : PicardZero K F1 →+ PicardZero K F2) (x : TateMod K F1 p) (n : ℕ) :
    (tateModuleMap p A x).1 n = A (x.1 n) := rfl

theorem tateModuleMap_level_eq_zero (p : ℕ) (A : PicardZero K F1 →+ PicardZero K F2) (x : TateMod K F1 p) (n : ℕ)
    (hx : x.1 n = 0) : (tateModuleMap p A x).1 n = 0 := by
  rw [tateModuleMap_apply, hx, map_zero]

theorem iter_tate (p : ℕ) (s : ConstantPreservingAut₃ K F1) (x : TateMod K F1 p) (i n : ℕ) :
    ((⇑(TateMod.push p s))^[i] x).1 n = (⇑(PicardZero.push placeDegreeAutInvariant_holds s))^[i] (x.1 n) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY] {σ : ConstantPreservingAut₃ K FY} {h : ℕ} (H : Hyp (F' := F') σ h)
  (p : ℕ)

theorem tateModule_pushforward_pullback_eq_nsmul (y : TateMod K F' p) : tateModuleMap p (picZeroPushforward H) (tateModuleMap p (pbP H) y) = h • y := by
  apply Subtype.ext
  funext n
  change picZeroPushforward H (pbP H (y.1 n)) = (h • y).1 n
  rw [picZeroPushforward_pullback]
  rfl

theorem tateModule_pullback_pushforward_eq_sum (x : TateMod K FY p) : tateModuleMap p (pbP H) (tateModuleMap p (picZeroPushforward H) x) =
    ∑ i ∈ Finset.range h, (⇑(TateMod.push p σ))^[i] x := by
  apply Subtype.ext
  funext n
  change pbP H (picZeroPushforward H (x.1 n)) = _
  rw [picZeroPullback_pushforward, AddSubgroup.val_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (iter_tate p σ x i n).symm

theorem push_tateModuleMap_pullback (y : TateMod K F' p) :
    TateMod.push p σ (tateModuleMap p (pbP H) y) = tateModuleMap p (pbP H) y := by
  apply Subtype.ext
  funext n
  change PicardZero.push placeDegreeAutInvariant_holds σ (pbP H (y.1 n)) = pbP H (y.1 n)
  exact push_picZeroPullback H _

end YFixQuotC2
end H
end PadicSections
