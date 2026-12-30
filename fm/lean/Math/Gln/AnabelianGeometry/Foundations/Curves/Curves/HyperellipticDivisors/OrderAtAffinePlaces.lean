import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.Discreteness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.Norm

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem le_one_of_sq (V : B.HPlace K F) {z : F} (h : V.1.valuation (z ^ 2) ≤ 1) :
    V.1.valuation z ≤ 1 := by
  by_contra hc
  rw [not_le] at hc
  rw [map_pow, pow_two] at h
  exact absurd (lt_of_lt_of_le hc (le_mul_of_one_le_right' hc.le)) (not_lt.2 h)

theorem y_mem (C : KCurve K F f) (V : B.HPlace K F) (hx : C.x ∈ V.1) : C.y ∈ V.1 := by
  rw [← V.1.valuation_le_one_iff]
  apply le_one_of_sq V
  rw [C.eq, V.1.valuation_le_one_iff]
  exact aeval_mem V hx f

theorem sub_eval_lt (V : B.HPlace K F) {z : F} {a : K}
    (hz : V.1.valuation (z - algebraMap K F a) < 1) (r : K[X]) :
    V.1.valuation (aeval z r - algebraMap K F (r.eval a)) < 1 := by
  obtain ⟨q, hq⟩ : X - C a ∣ r - C (r.eval a) := dvd_iff_isRoot.2 (by simp)
  have e : aeval z r - algebraMap K F (r.eval a) = (z - algebraMap K F a) * aeval z q := by
    have := congrArg (aeval z) hq
    simpa [map_sub, map_mul] using this
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2
    (aeval_mem V (mem_of_sub V hz) q))) hz

theorem const_eq_zero (V : B.HPlace K F) {c : K} (h : V.1.valuation (algebraMap K F c) < 1) :
    c = 0 := by
  by_contra hc; rw [const_val V hc] at h; exact lt_irrefl _ h

theorem on_aff (C : KCurve K F f) (V : B.HPlace K F) {a b : K} (h : C.IsFirstChartPoint V a b) :
    b ^ 2 = f.eval a := by
  have hx := mem_of_sub V h.1
  have hy := y_mem C V hx
  have h1 := sub_eval_lt V h.1 f
  have h2 : V.1.valuation (C.y ^ 2 - algebraMap K F (b ^ 2)) < 1 := by
    have e : C.y ^ 2 - algebraMap K F (b ^ 2) =
        (C.y - algebraMap K F b) * (C.y + algebraMap K F b) := by rw [map_pow]; ring
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2
      (V.1.add_mem _ _ hy (V.2.1 b)))) h.2
  have e : algebraMap K F (b ^ 2 - f.eval a) =
      (aeval C.x f - algebraMap K F (f.eval a)) - (C.y ^ 2 - algebraMap K F (b ^ 2)) := by
    rw [C.eq, map_sub]; ring
  have h3 : V.1.valuation (algebraMap K F (b ^ 2 - f.eval a)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  exact sub_eq_zero.1 (const_eq_zero V h3)

theorem ord_fin [IsAlgClosed K] (C : KCurve K F f) (hf : Squarefree f) (hd : 1 ≤ f.natDegree)
    (V : B.HPlace K F) {t : F} (ht : B.IsUnif V t) {a : K} {e : ℕ}
    (hlt : V.1.valuation (C.x - algebraMap K F a) < 1)
    (he : V.1.valuation (C.x - algebraMap K F a) = V.1.valuation t ^ e) {p q : K[X]}
    (hs : aeval C.x p + aeval C.x q * C.y ≠ 0) :
    ∃ k : ℕ, V.1.valuation (aeval C.x p + aeval C.x q * C.y) = V.1.valuation t ^ k := by
  have hx := mem_of_sub V hlt
  have hy := y_mem C V hx
  have hN : p ^ 2 - q ^ 2 * f ≠ 0 := fun h0 => norm_ne_zero C hf hd hs (by rw [h0, map_zero])
  have hv := val_aeval V hlt hN
  rw [he, ← pow_mul, ← norm_eq, map_mul] at hv
  have m1 : aeval C.x p + aeval C.x q * C.y ∈ V.1 :=
    V.1.add_mem _ _ (aeval_mem V hx p) (V.1.mul_mem _ _ (aeval_mem V hx q) hy)
  have m2 : aeval C.x p - aeval C.x q * C.y ∈ V.1 :=
    V.1.sub_mem (aeval_mem V hx p) (V.1.mul_mem _ _ (aeval_mem V hx q) hy)
  obtain ⟨k, -, hk⟩ := pow_of_mul V ht _ _ _ ((V.1.valuation_le_one_iff _).2 m1)
    ((V.1.valuation_le_one_iff _).2 m2) hv
  exact ⟨k, hk⟩

theorem root_of_lt [IsAlgClosed K] (C : KCurve K F f) (hf : Squarefree f) (hd : 1 ≤ f.natDegree)
    (V : B.HPlace K F) {a b : K} (h : C.IsFirstChartPoint V a b) {p q : K[X]}
    (hs : aeval C.x p + aeval C.x q * C.y ≠ 0)
    (hlt : V.1.valuation (aeval C.x p + aeval C.x q * C.y) < 1) :
    (p ^ 2 - q ^ 2 * f).IsRoot a := by
  have hx := mem_of_sub V h.1
  have hy := y_mem C V hx
  have hN : p ^ 2 - q ^ 2 * f ≠ 0 := fun h0 => norm_ne_zero C hf hd hs (by rw [h0, map_zero])
  have hv := val_aeval V h.1 hN
  rw [← norm_eq, map_mul] at hv
  have m2 : aeval C.x p - aeval C.x q * C.y ∈ V.1 :=
    V.1.sub_mem (aeval_mem V hx p) (V.1.mul_mem _ _ (aeval_mem V hx q) hy)
  by_contra hr
  rw [rootMultiplicity_eq_zero hr, pow_zero] at hv
  have : V.1.valuation (aeval C.x p + aeval C.x q * C.y) *
      V.1.valuation (aeval C.x p - aeval C.x q * C.y) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 m2)) hlt
  rw [hv] at this; exact lt_irrefl _ this

end HyperellipticPrincipalDivisors
end K
end PadicSections
