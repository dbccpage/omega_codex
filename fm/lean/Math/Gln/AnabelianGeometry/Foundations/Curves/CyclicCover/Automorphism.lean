import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.AutomorphismAction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.BoundedPoles

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O Polynomial

theorem BSplitE1_zeta {p l : ℕ} {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hl : l.Prime) (hlp : l ≠ p) : ∃ ζ : k, IsPrimitiveRoot ζ l := by
  have : NeZero (l : k) := ⟨by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic l k)
    (degree_cyclotomic_pos l k hl.pos).ne'
  exact ⟨z, (isRoot_cyclotomic_iff).1 hz⟩

theorem BSplitE1_aut {l : ℕ} {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] (hl : 0 < l)
    (c : KummerCyclicCover (k := k) (F := F) l E) (ζ : F) (hζ : ζ ^ l = 1) :
    ∃ σ : E ≃ₐ[F] E, σ c.y = algebraMap F E ζ * c.y := by
  have hfin : Module.Finite F E := Module.finite_of_finrank_pos (c.deg ▸ hl)
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne'] at hζ
    exact zero_ne_one hζ
  obtain ⟨z, hzd⟩ : ∃ z, z = algebraMap F E ζ * c.y := ⟨_, rfl⟩
  have hzgen : Algebra.adjoin F {z} = ⊤ := by
    rw [eq_top_iff, ← c.gen]
    apply Algebra.adjoin_le
    rintro _ rfl
    have e : c.y = algebraMap F E ζ⁻¹ * z := by
      rw [hzd, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hζ0, map_one, one_mul]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
  have hzl : z ^ l = algebraMap F E c.f := by
    rw [hzd, mul_pow, ← map_pow, hζ, map_one, one_mul, c.pow]
  have hpoly : ∀ x : E, x ^ l = algebraMap F E c.f → Algebra.adjoin F {x} = ⊤ →
      minpoly F x = X ^ l - C c.f := by
    intro x hx hgen
    have hxI : IsIntegral F x := IsIntegral.of_finite F x
    have hdeg : (minpoly F x).natDegree = l := by
      rw [← PowerBasis.ofAdjoinEqTop_dim hxI hgen, ← PowerBasis.finrank, c.deg]
    have hm : (X ^ l - C c.f : F[X]).Monic := monic_X_pow_sub_C _ hl.ne'
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxI) hm
      (minpoly.dvd F x (by rw [map_sub, map_pow, aeval_X, aeval_C, hx, sub_self])) ?_).symm
    rw [natDegree_X_pow_sub_C, hdeg]
  let pb1 := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite F c.y) c.gen
  let pb2 := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite F z) hzgen
  have hmin : minpoly F pb1.gen = minpoly F pb2.gen := by
    rw [PowerBasis.ofAdjoinEqTop_gen, PowerBasis.ofAdjoinEqTop_gen, hpoly _ c.pow c.gen,
      hpoly z hzl hzgen]
  refine ⟨pb1.equivOfMinpoly pb2 hmin, ?_⟩
  have := PowerBasis.equivOfMinpoly_gen pb1 pb2 hmin
  rw [PowerBasis.ofAdjoinEqTop_gen, PowerBasis.ofAdjoinEqTop_gen] at this
  rw [this, hzd]

end G
end PadicSections
