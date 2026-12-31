import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalDivisibility.OneDisc
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
namespace SeriesEvaluationValue
variable {B L : Type} [Field B] [Field L] [Algebra B L] (Q : HPlace B L)

theorem val_iff (h : L) (c : B) : Val Q h c ↔ Q.1.valuation (h - algebraMap B L c) < 1 := Iff.rfl

theorem v_const_le (c : B) : Q.1.valuation (algebraMap B L c) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 c)

theorem v_const_eq (c : B) (hc : c ≠ 0) : Q.1.valuation (algebraMap B L c) = 1 := by
  have hu : IsUnit (⟨algebraMap B L c, Q.2.1 c⟩ : Q.1) :=
    ⟨⟨_, ⟨algebraMap B L c⁻¹, Q.2.1 _⟩, by ext; simp [hc], by ext; simp [hc]⟩, rfl⟩
  exact (Q.1.valuation_eq_one_iff _).1 hu

theorem uniq {h : L} {a b : B} (ha : Val Q h a) (hb : Val Q h b) : a = b := by
  by_contra hne
  have h1 := v_const_eq Q (a - b) (sub_ne_zero.2 hne)
  have e : algebraMap B L (a - b) = (h - algebraMap B L b) - (h - algebraMap B L a) := by rw [map_sub]; ring
  rw [e] at h1
  have := Valuation.map_sub_lt Q.1.valuation ((val_iff Q _ _).1 hb) ((val_iff Q _ _).1 ha)
  rw [h1] at this
  exact lt_irrefl _ this

theorem v_le_one {h : L} {a : B} (ha : Val Q h a) : Q.1.valuation h ≤ 1 := by
  have e : h = (h - algebraMap B L a) + algebraMap B L a := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le ((val_iff Q _ _).1 ha).le (v_const_le Q a))

theorem val_add {h h' : L} {a a' : B} (ha : Val Q h a) (ha' : Val Q h' a') : Val Q (h + h') (a + a') := by
  rw [val_iff]
  have e : h + h' - algebraMap B L (a + a') = (h - algebraMap B L a) + (h' - algebraMap B L a') := by rw [map_add]; ring
  rw [e]
  exact Valuation.map_add_lt _ ((val_iff Q _ _).1 ha) ((val_iff Q _ _).1 ha')

theorem lt_mul_le {x y : L} (hx : Q.1.valuation x < 1) (hy : Q.1.valuation y ≤ 1) : Q.1.valuation (x * y) < 1 := by
  rw [map_mul]
  calc Q.1.valuation x * Q.1.valuation y ≤ Q.1.valuation x * 1 := by gcongr
    _ = Q.1.valuation x := mul_one _
    _ < 1 := hx

theorem val_mul {h h' : L} {a a' : B} (ha : Val Q h a) (ha' : Val Q h' a') : Val Q (h * h') (a * a') := by
  rw [val_iff]
  have e : h * h' - algebraMap B L (a * a') = (h - algebraMap B L a) * h' + (h' - algebraMap B L a') * algebraMap B L a := by
    rw [map_mul]; ring
  rw [e]
  exact Valuation.map_add_lt _ (lt_mul_le Q ((val_iff Q _ _).1 ha) (v_le_one Q ha'))
    (lt_mul_le Q ((val_iff Q _ _).1 ha') (v_const_le Q a))

theorem val_const (c : B) : Val Q (algebraMap B L c) c := by
  rw [val_iff, sub_self, map_zero]; exact zero_lt_one

variable (W : Submodule B L) (h1 : 1 ∈ W) (hm : ∀ x y, x ∈ W → y ∈ W → x * y ∈ W) (e : L → B)
  (hv : ∀ h ∈ W, Val Q h (e h))

def evA : W.toSubalgebra h1 hm →ₐ[B] B where
  toFun x := e x
  map_one' := (uniq Q (hv 1 h1) (by simpa using val_const Q (1 : B))).trans rfl
  map_mul' x y := uniq Q (hv _ (hm _ _ x.2 y.2)) (val_mul Q (hv _ x.2) (hv _ y.2))
  map_zero' := uniq Q (hv 0 W.zero_mem) (by simpa using val_const Q (0 : B))
  map_add' x y := uniq Q (hv _ (W.add_mem x.2 y.2)) (val_add Q (hv _ x.2) (hv _ y.2))
  commutes' c := uniq Q (hv _ (by simpa [Algebra.algebraMap_eq_smul_one] using W.smul_mem c h1)) (val_const Q c)

theorem evA_apply (x : W.toSubalgebra h1 hm) : evA Q W h1 hm e hv x = e x := rfl
end SeriesEvaluationValue
end PadicSections.G.LocalCurveModels
