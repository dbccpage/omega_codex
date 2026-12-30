import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def inertiaSubgroupFixedField (H : Subgroup (padicInertiaSubgroup p)) : Subfield (PadicAlgebraicClosure p) where
  carrier := InertiaFixedElements₂ p H
  mul_mem' := by
    intro a b ha hb σ hσ
    rw [map_mul, ha σ hσ, hb σ hσ]
  one_mem' := by
    intro σ _
    exact map_one _
  add_mem' := by
    intro a b ha hb σ hσ
    rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' := by
    intro σ _
    exact map_zero _
  neg_mem' := by
    intro a ha σ hσ
    rw [map_neg, ha σ hσ]
  inv_mem' := by
    intro a ha σ hσ
    rw [map_inv₀, ha σ hσ]

theorem mem_inertiaFixedField_iff {H : Subgroup (padicInertiaSubgroup p)} {x : PadicAlgebraicClosure p} : x ∈ inertiaSubgroupFixedField p H ↔ x ∈ InertiaFixedElements₂ p H := Iff.rfl

theorem mem_fixed_field_of_mem_primeToPRootsOfUnity (H : Subgroup (padicInertiaSubgroup p)) {z : PadicAlgebraicClosure p} (hz : z ∈ padicPrimeToPRootsOfUnity p) : z ∈ InertiaFixedElements₂ p H :=
  fun σ _ => padicInertiaSubgroup_fix_K0 σ z (IntermediateField.subset_adjoin ℚ_[p] (padicPrimeToPRootsOfUnity p) hz)

theorem norm_eq_one_of_mem_primeToPRootsOfUnity {z : PadicAlgebraicClosure p} (hz : z ∈ padicPrimeToPRootsOfUnity p) : ‖z‖ = 1 := by
  obtain ⟨m, hm, -, hzm⟩ := hz
  have h1 : ‖z‖ ^ m = 1 := by rw [← norm_pow, hzm, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h1

theorem norm_eq_one_of_isPrimitiveRoot_prime {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) : ‖ζ‖ = 1 := by
  have h1 : ‖ζ‖ ^ p = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).1 h1

theorem norm_prime_le_norm_primitiveRoot_sub_one_pow {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) : ‖(p : PadicAlgebraicClosure p)‖ ≤ ‖ζ - 1‖ ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have h1 : (p : PadicAlgebraicClosure p) = ∏ μ ∈ primitiveRoots p (PadicAlgebraicClosure p), (1 - μ) := by
    have := congrArg (eval (1 : PadicAlgebraicClosure p)) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    rw [eval_one_cyclotomic_prime, eval_prod] at this
    simpa using this
  have hb : ∀ μ ∈ primitiveRoots p (PadicAlgebraicClosure p), ‖1 - μ‖ ≤ ‖ζ - 1‖ := by
    intro μ hμ
    have hμ' : IsPrimitiveRoot μ p := (mem_primitiveRoots hp.pos).1 hμ
    obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ'.pow_eq_one
    rw [← mul_neg_geom_sum, norm_mul, norm_sub_rev]
    have hs : ‖∑ i ∈ Finset.range k, ζ ^ i‖ ≤ 1 := by
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro i _
      rw [norm_pow, norm_eq_one_of_isPrimitiveRoot_prime p hζ, one_pow]
    calc ‖ζ - 1‖ * ‖∑ i ∈ Finset.range k, ζ ^ i‖ ≤ ‖ζ - 1‖ * 1 :=
          mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ = ‖ζ - 1‖ := mul_one _
  rw [h1, norm_prod]
  calc ∏ μ ∈ primitiveRoots p (PadicAlgebraicClosure p), ‖1 - μ‖ ≤ ∏ μ ∈ primitiveRoots p (PadicAlgebraicClosure p), ‖ζ - 1‖ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hb
    _ = ‖ζ - 1‖ ^ (p - 1) := by
        rw [Finset.prod_const, hζ.card_primitiveRoots, Nat.totient_prime hp]

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
