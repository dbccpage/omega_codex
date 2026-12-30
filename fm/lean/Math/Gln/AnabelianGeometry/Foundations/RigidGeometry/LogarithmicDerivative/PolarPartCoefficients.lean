import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.Part17
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}

theorem b_projection_idem (C : PolarGapLaurentChart D S K) (x : K) : C.b (C.b x) = C.b x := by
  have := (C.sp x).2.2.2.2.2.2.2.2 1 C.B.one_mem
  simpa using this

theorem h_eq_sub_a_sub_b (C : PolarGapLaurentChart D S K) (x : K) : C.h x = x - C.a x - C.b x := by
  have e := (C.sp x).1
  linear_combination e

theorem h_projection_idem (C : PolarGapLaurentChart D S K) (x : K) : C.h (C.h x) = C.h x := by
  have ha : C.a (C.h x) = 0 := by
    rw [h_eq_sub_a_sub_b C x, map_sub, map_sub, (C.sp x).2.2.2.2.2.1, (C.sp x).2.2.2.2.2.2.1]; abel
  have hb : C.b (C.h x) = 0 := by
    rw [h_eq_sub_a_sub_b C x, map_sub, map_sub, (C.sp x).2.2.2.2.2.2.2.1, b_projection_idem]; abel
  have e := (C.sp (C.h x)).1
  rw [ha, hb] at e
  simpa using e

theorem b_projection_mem_B (C : PolarGapLaurentChart D S K) (x : K) : C.b x ∈ C.B := by
  have hh : C.h (C.b x) = 0 := by
    have e := (C.sp (C.b x)).1
    rw [(C.sp x).2.2.2.2.2.2.1, b_projection_idem] at e
    simpa using e
  exact ((C.sp (C.b x)).2.2.2.2.1).mpr ⟨hh, by rw [(C.sp x).2.2.2.2.2.2.1]; exact C.B.zero_mem⟩

theorem a_projection_mem_A (C : PolarGapLaurentChart D S K) (x : K) : C.a x ∈ C.A :=
  ((C.sp (C.a x)).2.2.2.1).mpr ((C.sp x).2.2.2.2.2.1)

theorem polar_coeff_add {f g : LaurentCoefficientFamily r S} (p : PolarIndex r) : po (f + g) p = po f p + po g p := rfl
theorem polar_coeff_sub {f g : LaurentCoefficientFamily r S} (p : PolarIndex r) : po (f - g) p = po f p - po g p := rfl

theorem polar_coeff_h_mem_subring (C : PolarGapLaurentChart D S K) (T : Subring S) (hT : IsClosed (T : Set S)) (hι : ∀ c, C.ι c ∈ T)
    (x : K) (hx : ∀ j i, C.co x j i ∈ T) (γ : PolarIndex r) : po (C.co (C.h x)) γ ∈ T := by
  have hΓ := (((C.ft (C.h x)).2.2.2).mp (h_projection_idem C x)).2
  by_cases hγ : γ ∈ D.Γ
  · have hbpo : po (C.co (C.b x)) = 0 := ((C.ft (C.b x)).2.1).mp (b_projection_mem_B C x)
    have hdec : ∀ p, po (C.co (C.h x)) p = po (C.co x) p - po (C.co (C.a x)) p - po (C.co (C.b x)) p := by
      intro p
      rw [h_eq_sub_a_sub_b C x, map_sub, map_sub]; rfl
    have hsum := ((C.ft (C.a x)).1.mp (a_projection_mem_A C x)) γ.1 (-((γ.2 : ℤ) + 1))
    have hne : (-((γ.2 : ℤ) + 1)) ≠ 0 := by omega
    rw [if_neg hne, sub_zero] at hsum
    have hterm : ∀ p, po (C.co (C.a x)) p * C.ι (D.a p γ.1 (-((γ.2 : ℤ) + 1))) ∈ T := by
      intro p
      by_cases hp : p ∈ D.Γ
      · rw [((D.ec p).1 hp)]
        simp only [Pi.zero_apply, map_zero, mul_zero]
        exact T.zero_mem
      · have e := hdec p
        rw [hΓ p hp, hbpo] at e
        have : po (C.co (C.a x)) p = po (C.co x) p := by
          simp only [Pi.zero_apply, sub_zero] at e
          linear_combination e
        rw [this]
        exact T.mul_mem (hx _ _) (hι _)
    have hA : po (C.co (C.a x)) γ ∈ T := by
      have := hT.mem_of_tendsto hsum (Eventually.of_forall fun s => T.sum_mem fun p _ => hterm p)
      exact this
    rw [hdec γ, hbpo]
    exact T.sub_mem (T.sub_mem (hx _ _) hA) T.zero_mem
  · rw [hΓ γ hγ]; exact T.zero_mem
end
end PadicSections.G.LocalCurveModels
