import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.PlaceBelow

namespace PadicSections.G.Mv.DivisorPullbackDegree

open PadicSections.B PadicSections.V

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E]

noncomputable def pb (S : HPlace k F → Finset (HPlace k E)) (e : HPlace k F → HPlace k E → ℕ)
    (D : HDiv k F) : HDiv k E :=
  D.sum fun V n => n • ∑ W ∈ S V, ((e V W : ℤ)) • Finsupp.single W (1 : ℤ)

theorem divisorPullback_apply₂ [Algebra.IsAlgebraic F E] (S : HPlace k F → Finset (HPlace k E))
    (e : HPlace k F → HPlace k E → ℕ) (hS : ∀ V W, W ∈ S V ↔ PlaceLiesOver₅ W V)
    (D : HDiv k F) (W : HPlace k E) :
    pb S e D W = (e (PlaceBelow₂.bl W) W : ℤ) * D (PlaceBelow₂.bl W) := by
  classical
  unfold pb
  rw [Finsupp.sum_apply]
  have key : ∀ V : HPlace k F, ∀ n : ℤ,
      (n • ∑ W' ∈ S V, ((e V W' : ℤ)) • Finsupp.single W' (1 : ℤ)) W =
        if V = PlaceBelow₂.bl W then n * (e V W : ℤ) else 0 := by
    intro V n
    rw [Finsupp.smul_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    by_cases hV : V = PlaceBelow₂.bl W
    · subst hV
      rw [if_pos ((hS _ W).2 (PlaceBelow₂.place_over_bl W)), if_pos rfl]
    · rw [if_neg hV]
      have : W ∉ S V := fun h => hV (PlaceBelow₂.placeBelow_eq_of_over ((hS V W).1 h)).symm
      rw [if_neg this, mul_zero]
  simp only [key]
  rw [Finsupp.sum, Finset.sum_ite_eq']
  split_ifs with h
  · ring
  · rw [Finsupp.notMem_support_iff.1 h, mul_zero]


theorem deg_eq_sum {K L : Type} [Field K] [Field L] [Algebra K L] (h1 : ∀ W : HPlace K L, W.deg = 1)
    (D : HDiv K L) : D.deg = D.sum fun _ m => m := by
  unfold HDiv.deg
  exact Finsupp.sum_congr fun W _ => by rw [h1 W]; simp

theorem deg_pb_eq_mul_deg (S : HPlace k F → Finset (HPlace k E)) (e : HPlace k F → HPlace k E → ℕ)
    (h1E : ∀ W : HPlace k E, W.deg = 1) (h1F : ∀ V : HPlace k F, V.deg = 1) (n : ℕ)
    (hsum : ∀ V, ∑ W ∈ S V, e V W = n) (D : HDiv k F) : (pb S e D).deg = (n : ℤ) * D.deg := by
  rw [deg_eq_sum h1E, deg_eq_sum h1F, pb, Finsupp.sum_sum_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.mul_sum]
  refine Finsupp.sum_congr fun V _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum,
    ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  have : ∀ W ∈ S V, ((((e V W : ℤ)) • Finsupp.single W (1 : ℤ)).sum fun _ m => m) = (e V W : ℤ) := by
    intro W _
    rw [Finsupp.sum_smul_index (fun _ => rfl), Finsupp.sum_single_index (by simp)]
    simp
  rw [Finset.sum_congr rfl this, ← Nat.cast_sum, hsum V, mul_comm]

end PadicSections.G.Mv.DivisorPullbackDegree
