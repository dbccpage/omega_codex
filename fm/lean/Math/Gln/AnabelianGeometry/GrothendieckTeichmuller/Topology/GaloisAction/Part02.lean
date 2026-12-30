import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open PadicSections.GrothendieckTeichmullerTheory

theorem pathClass_eq_of_simplyConnected {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] [SimplyConnectedSpace Z]
    (f : C(Z, X)) {a b : Z} (p' q' : Path a b) {x y x' y' : X} (p : Path x y) (q : Path x' y')
    (hp : ∀ s, p s = f (p' s)) (hq : ∀ s, q s = f (q' s)) : cls p = cls q := by
  rw [cls_congr p (p'.map f.continuous) hp, cls_congr q (q'.map f.continuous) hq]
  exact cls_hom ((SimplyConnectedSpace.paths_homotopic p' q').map f)

theorem pathClass_eq_mul_of_simplyConnected {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] [SimplyConnectedSpace Z]
    (f : C(Z, X)) {a b b' c a' c' : Z} (p1 : Path a b) (p2 : Path b' c) (p3 : Path a' c')
    (hb : b = b') (ha : a = a') (hc : c = c')
    {x1 y1 x2 y2 x3 y3 : X} (q1 : Path x1 y1) (q2 : Path x2 y2) (q3 : Path x3 y3)
    (h1 : ∀ s, q1 s = f (p1 s)) (h2 : ∀ s, q2 s = f (p2 s)) (h3 : ∀ s, q3 s = f (p3 s)) :
    cls q3 = cls q2 * cls q1 := by
  subst hb ha hc
  rw [cls_congr q1 (p1.map f.continuous) h1, cls_congr q2 (p2.map f.continuous) h2,
    ← cls_trans, ← Path.map_trans]
  exact pathClass_eq_of_simplyConnected f p3 (p1.trans p2) q3 _ h3 (fun _ => rfl)

def RealSegmentPath (a b : ℝ) : Path a b where
  toFun s := a + (s : ℝ) * (b - a)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem norm_circleExp₂ (r : ℝ) : ‖ex r‖ = 1 := by
  unfold ex
  rw [Complex.norm_exp]
  simp

theorem circleExp_add (r s : ℝ) : ex (r + s) = ex r * ex s := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem circleExp_natCast (n : ℕ) : ex n = 1 := by
  unfold ex
  rw [← Complex.exp_nat_mul_two_pi_mul_I n]; congr 1; push_cast; ring

theorem circleExp_zero : ex 0 = 1 := by simpa using circleExp_natCast 0

theorem circleExp_one₂ : ex 1 = 1 := by simpa using circleExp_natCast 1

theorem circleExp_pow (r : ℝ) (n : ℕ) : ex r ^ n = ex (n * r) := by
  unfold ex; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem circleExp_ne_zero (r : ℝ) : ex r ≠ 0 := by
  unfold ex; exact Complex.exp_ne_zero _
