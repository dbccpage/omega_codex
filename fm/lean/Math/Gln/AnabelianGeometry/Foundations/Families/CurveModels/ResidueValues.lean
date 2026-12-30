import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.BasisOrders
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.FunctionFieldStatements
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.PrincipalDivisorFamilies

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem valuationSubringRestrict_uniq (P : HPlace k L) {f : L} {a b : k} (ha : P.1.valuation (f - algebraMap k L a) < 1)
    (hb : P.1.valuation (f - algebraMap k L b) < 1) : a = b := by
  by_contra h
  have h1 := DefinableFunctionsPart1.val_const P (sub_ne_zero.2 h)
  have e : algebraMap k L (a - b) = (f - algebraMap k L b) - (f - algebraMap k L a) := by
    rw [map_sub]; ring
  rw [e] at h1
  have := Valuation.map_sub P.1.valuation (f - algebraMap k L b) (f - algebraMap k L a)
  rw [h1] at this
  exact absurd (this.trans_lt (max_lt hb ha)) (lt_irrefl _)

theorem valuationSubringRestrict_valAt (P : HPlace k L) (hd : P.deg = 1) {f : L} (hf : f ∈ P.1) :
    P.1.valuation (f - algebraMap k L (valAt P f)) < 1 := by
  have hx := DefinableFunctionsPart1.valAt_exists hd f
  unfold valAt
  rw [dif_pos hx]
  exact hx.choose_spec.1 hf

theorem valuationSubringRestrict_pow (P : HPlace k L) {f : L} (hf : f ∈ P.1) {a : k}
    (ha : P.1.valuation (f - algebraMap k L a) < 1) (N : ℕ) :
    P.1.valuation (f ^ N - algebraMap k L (a ^ N)) < 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : f ^ (N + 1) - algebraMap k L (a ^ (N + 1)) =
        f ^ N * (f - algebraMap k L a) + algebraMap k L a * (f ^ N - algebraMap k L (a ^ N)) := by
      rw [map_pow, map_pow]; ring
    rw [e]
    have hfN : P.1.valuation (f ^ N) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.1.pow_mem hf N)
    have hA : P.1.valuation (algebraMap k L a) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 a)
    apply Valuation.map_add_lt
    · rw [map_mul]; exact (mul_le_of_le_one_left' hfN).trans_lt ha
    · rw [map_mul]; exact (mul_le_of_le_one_left' hA).trans_lt ih

theorem valuationSubringRestrict_grdVal (P : HPlace k L) {f : L} {a : k} (ha : P.1.valuation (f - algebraMap k L a) < 1) :
    grdVal P f = a := by
  have hx : ∃ c : k, P.1.valuation (f - algebraMap k L c) < 1 := ⟨a, ha⟩
  unfold grdVal
  rw [dif_pos hx]
  exact valuationSubringRestrict_uniq P hx.choose_spec ha

theorem valuationSubringRestrict_grdVal_pow (P : HPlace k L) (hd : P.deg = 1) {f : L} (hf : f ∈ P.1) (N : ℕ) :
    grdVal P (f ^ N) = valAt P f ^ N :=
  valuationSubringRestrict_grdVal P (valuationSubringRestrict_pow P hf (valuationSubringRestrict_valAt P hd hf) N)

end HR
end G
end PadicSections
