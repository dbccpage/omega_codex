import Gln.ArtinConjecture.GaloisFields.LieTheory.ExteriorWeightSpace.RegularTorusElement
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ExteriorPowerWeights
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam exteriorPower

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (e : Fin D.β ≃ PositiveRootIndex₂ D j) (t : T0 D)

theorem pair_prod (x : Fin D.N → ℂ) (hx : ∀ a, x a ≠ 0) :
    ∏ a, ∏ b, (if a < b then x a * (x b)⁻¹ else 1) = ∏ a, x a ^ ((D.N : ℤ) - 1 - 2 * ((a : ℕ) : ℤ)) := by
  have h1 : ∀ a b : Fin D.N, (if a < b then x a * (x b)⁻¹ else 1) =
      (if a < b then x a else 1) * (if a < b then (x b)⁻¹ else 1) := by
    intro a b; split_ifs <;> simp
  simp only [h1, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun a b => if a < b then (x b)⁻¹ else 1), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hA : ∏ b, (if a < b then x a else 1) = x a ^ (D.N - 1 - (a : ℕ)) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_lt_eq_Ioi,
      Fin.card_Ioi]
  have hB : ∏ b, (if b < a then (x a)⁻¹ else 1) = (x a)⁻¹ ^ (a : ℕ) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_gt_eq_Iio,
      Fin.card_Iio]
  rw [hA, hB, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (hx a)]
  congr 1
  have := a.isLt
  push_cast [Nat.sub_sub, Nat.cast_sub (by omega : 1 + (a : ℕ) ≤ D.N)]
  ring

theorem sumPositiveRoots_character_regularElement : CompactTorusCharacter D j (SumPositiveRoots D) (k0 D) = ∏ m, positiveRootWeight D j (fun _ => d0 D) (e m) := by
  rw [Equiv.prod_comp e (positiveRootWeight D j (fun _ => d0 D))]
  unfold CompactTorusCharacter SumPositiveRoots
  have hk : ∀ ι (a : Fin D.N), ((k0 D ι : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) a a = d0 D a := by
    intro ι a; show Matrix.diagonal (d0 D) a a = d0 D a; simp
  simp only [hk]
  have hsub : ∏ q : PositiveRootIndex₂ D j, positiveRootWeight D j (fun _ => d0 D) q =
      ∏ p ∈ Finset.univ.filter (fun p : (D.K →+* ℂ) × Fin D.N × Fin D.N => Phi D j p.1 ∧ p.2.1 < p.2.2),
        d0 D p.2.1 * (d0 D p.2.2)⁻¹ := by
    rw [Finset.prod_subtype (p := fun p : (D.K →+* ℂ) × Fin D.N × Fin D.N => Phi D j p.1 ∧ p.2.1 < p.2.2)
      (Finset.univ.filter _) (fun p => by simp)]
    rfl
  rw [hsub, Finset.prod_filter, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun ι _ => ?_
  rw [Fintype.prod_prod_type]
  by_cases hι : Phi D j ι
  · rw [if_pos hι, ← pair_prod D (d0 D) (d0_ne D)]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · simp [hab, hι]
    · simp [hab]
  · rw [if_neg hι]
    symm
    refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ => ?_
    simp [hι]

end ArtinGaloisProofs.ExteriorPowerWeights
