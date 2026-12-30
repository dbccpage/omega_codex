import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem galoisTopologyFact3_holds : GaloisTopologyFact3 := by
  classical
  intro K _ _ g _ hsep
  obtain ⟨a, b, hab⟩ := (hsep : IsCoprime (g.map (algebraMap K[X] (RatFunc K)))
    (derivative (g.map (algebraMap K[X] (RatFunc K)))))
  obtain ⟨b1, hb1, hA⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) a
  obtain ⟨b2, hb2, hB⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) b
  set A := IsLocalization.integerNormalization (nonZeroDivisors K[X]) a
  set B := IsLocalization.integerNormalization (nonZeroDivisors K[X]) b
  have key : C b2 * A * g + C b1 * B * derivative g = C (b1 * b2) := by
    apply Polynomial.map_injective (algebraMap K[X] (RatFunc K))
      (IsFractionRing.injective K[X] (RatFunc K))
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB,
      ← derivative_map]
    rw [← algebraMap_smul (RatFunc K) b1 a, ← algebraMap_smul (RatFunc K) b2 b,
      smul_eq_C_mul, smul_eq_C_mul, map_mul, map_mul]
    linear_combination (C (algebraMap K[X] (RatFunc K) b1) *
      C (algebraMap K[X] (RatFunc K) b2)) * hab
  have hd : b1 * b2 ≠ 0 :=
    mul_ne_zero (nonZeroDivisors.ne_zero hb1) (nonZeroDivisors.ne_zero hb2)
  refine ⟨((b1 * b2).roots.toFinset : Set K), Finset.finite_toSet _, ?_⟩
  intro ι z hz
  have hφ : eval₂RingHom ι z (b1 * b2) ≠ 0 := by
    intro h0
    apply hz
    have hr : ((b1 * b2).map ι).IsRoot z := by
      rw [IsRoot, eval_map]
      simpa using h0
    rw [← mem_roots (map_ne_zero hd), (IsAlgClosed.splits (b1 * b2)).roots_map ι,
      Multiset.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact ⟨x, by simpa using hx, rfl⟩
  have h2 := congrArg (Polynomial.map (eval₂RingHom ι z)) key
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at h2
  show IsCoprime _ _
  rw [derivative_map]
  refine ⟨C (eval₂RingHom ι z (b1 * b2))⁻¹ * C (eval₂RingHom ι z b2) * A.map (eval₂RingHom ι z),
    C (eval₂RingHom ι z (b1 * b2))⁻¹ * C (eval₂RingHom ι z b1) * B.map (eval₂RingHom ι z), ?_⟩
  calc _ = C (eval₂RingHom ι z (b1 * b2))⁻¹ * (C (eval₂RingHom ι z b2) * A.map (eval₂RingHom ι z)
        * g.map (eval₂RingHom ι z) + C (eval₂RingHom ι z b1) * B.map (eval₂RingHom ι z)
        * (derivative g).map (eval₂RingHom ι z)) := by ring
    _ = 1 := by rw [h2, ← C_mul, inv_mul_cancel₀ hφ, C_1]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
