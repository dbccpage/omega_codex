import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.GaussNorm

open Polynomial

namespace AbsoluteGrothendieck

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem gaussP_denom_ne_zero (f : RatFunc F) : abGaussP f.denom ≠ 0 := by
  have := one_le_gaussP_of_monic _ (RatFunc.monic_denom f)
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one this)

theorem gaussP_one : abGaussP (1 : F[X]) = 1 := by
  have := gaussP_C (F := F) 1
  simpa using this

theorem gaussR_div (p q : F[X]) (hq : q ≠ 0) :
    abGaussR (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      abGaussP p / abGaussP q := by
  set f := algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q with hf
  have hq' : algebraMap F[X] (RatFunc F) q ≠ 0 := by
    intro h; exact hq (RatFunc.algebraMap_injective F (by simpa using h))
  have hd' : algebraMap F[X] (RatFunc F) f.denom ≠ 0 := by
    intro h; exact RatFunc.denom_ne_zero f (RatFunc.algebraMap_injective F (by simpa using h))
  have key : f.num * q = p * f.denom := by
    apply RatFunc.algebraMap_injective F
    have h1 := RatFunc.num_div_denom f
    rw [hf] at h1 ⊢
    rw [div_eq_div_iff hd' hq'] at h1
    simpa [map_mul] using h1
  have hm := congrArg abGaussP key
  rw [gaussP_mul, gaussP_mul] at hm
  have hq0 : abGaussP q ≠ 0 := fun h => hq ((gaussP_eq_zero_iff q).1 h)
  have hd0 := gaussP_denom_ne_zero f
  unfold abGaussR
  rw [div_eq_div_iff hd0 hq0]
  exact hm

theorem gaussR_algebraMap (p : F[X]) :
    abGaussR (algebraMap F[X] (RatFunc F) p) = abGaussP p := by
  unfold abGaussR
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, gaussP_one, div_one]

theorem eq_num_div_denom (f : RatFunc F) :
    f = algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom :=
  (RatFunc.num_div_denom f).symm

theorem gaussR_mul (f g : RatFunc F) : abGaussR (f * g) = abGaussR f * abGaussR g := by
  have hfg : f * g = algebraMap F[X] (RatFunc F) (f.num * g.num) /
      algebraMap F[X] (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [eq_num_div_denom f, eq_num_div_denom g]
    rw [map_mul, map_mul, div_mul_div_comm]
  rw [hfg, gaussR_div _ _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    gaussP_mul, gaussP_mul, mul_div_mul_comm]
  rfl

theorem gaussR_add_le (f g : RatFunc F) :
    abGaussR (f + g) ≤ max (abGaussR f) (abGaussR g) := by
  have hfd := RatFunc.denom_ne_zero f
  have hgd := RatFunc.denom_ne_zero g
  have hfd' : algebraMap F[X] (RatFunc F) f.denom ≠ 0 := by
    intro h; exact hfd (RatFunc.algebraMap_injective F (by simpa using h))
  have hgd' : algebraMap F[X] (RatFunc F) g.denom ≠ 0 := by
    intro h; exact hgd (RatFunc.algebraMap_injective F (by simpa using h))
  have hfg : f + g = algebraMap F[X] (RatFunc F) (f.num * g.denom + g.num * f.denom) /
      algebraMap F[X] (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [eq_num_div_denom f, eq_num_div_denom g]
    rw [div_add_div _ _ hfd' hgd']
    simp only [map_add, map_mul]
    ring
  rw [hfg, gaussR_div _ _ (mul_ne_zero hfd hgd), gaussP_mul]
  have hN := gaussP_add_le (f.num * g.denom) (g.num * f.denom)
  rw [gaussP_mul, gaussP_mul] at hN
  have hX := gaussP_denom_ne_zero f
  have hY := gaussP_denom_ne_zero g
  unfold abGaussR
  rcases le_total (abGaussP f.num * abGaussP g.denom) (abGaussP g.num * abGaussP f.denom) with h | h
  · rw [max_eq_right h] at hN
    calc _ ≤ abGaussP g.num * abGaussP f.denom / (abGaussP f.denom * abGaussP g.denom) := by
            gcongr
      _ = abGaussP g.num / abGaussP g.denom := by
            rw [mul_comm (abGaussP f.denom), mul_div_mul_right _ _ hX]
      _ ≤ _ := le_max_right _ _
  · rw [max_eq_left h] at hN
    calc _ ≤ abGaussP f.num * abGaussP g.denom / (abGaussP f.denom * abGaussP g.denom) := by
            gcongr
      _ = abGaussP f.num / abGaussP f.denom := by
            rw [mul_div_mul_right _ _ hY]
      _ ≤ _ := le_max_left _ _

theorem gaussR_zero : abGaussR (0 : RatFunc F) = 0 := by
  have h := gaussR_algebraMap (F := F) 0
  rw [map_zero] at h
  rw [h]
  exact (gaussP_eq_zero_iff (0 : F[X])).2 rfl

theorem gaussR_one : abGaussR (1 : RatFunc F) = 1 := by
  have h := gaussR_algebraMap (F := F) 1
  rw [map_one] at h
  rw [h, gaussP_one]

theorem gaussR_sum_le {ι : Type} (s : Finset ι) (f : ι → RatFunc F) (r : NNReal)
    (h : ∀ i ∈ s, abGaussR (f i) ≤ r) : abGaussR (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussR_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (gaussR_add_le _ _) (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem gaussR_matMul_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) (RatFunc F))
    (hA : ∀ i j, abGaussR (A i j) ≤ 1) (hB : ∀ i j, abGaussR (B i j) ≤ 1) :
    ∀ i j, abGaussR ((A * B) i j) ≤ 1 := by
  intro i j
  rw [Matrix.mul_apply]
  refine gaussR_sum_le _ _ 1 (fun k _ => ?_)
  rw [gaussR_mul]
  calc abGaussR (A i k) * abGaussR (B k j) ≤ 1 * 1 := mul_le_mul' (hA i k) (hB k j)
    _ = 1 := one_mul 1

end AbsoluteGrothendieck
