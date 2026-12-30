import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.LiftedGaussSum
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.NewtonStatement

noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset IntermediateField
open scoped Classical

variable {F F' R : Type} [Field F] [Fintype F] [Field F'] [Fintype F'] [Algebra F F']
  [CommRing R]

theorem powSum_eq (χ : MulChar F R) (ψ : AddChar F R) :
    EffectiveDivisorNewtonIdentity.powSum (fun P : MonicIrreducible F => P.1.natDegree) (fun P => lam χ ψ P.1) (Module.finrank F F') =
      ∑ x : F', ψ (Algebra.trace F F' x) * χ (Algebra.norm F x) := by
  unfold EffectiveDivisorNewtonIdentity.powSum
  rw [← image_eq (F' := F'), finsum_mem_coe_finset]
  rw [← Finset.sum_fiberwise_of_maps_to (g := minpolyMonicIrreducible (F := F) (F' := F')) (t := univ.image minpolyMonicIrreducible)
    (fun x _ => mem_image_of_mem _ (mem_univ x))]
  refine sum_congr rfl (fun P hP => ?_)
  have hd : P.1.natDegree ∣ Module.finrank F F' := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hP
    exact minpoly.degree_dvd (isIntegral_finite_field_extension x)
  have hv : ∀ x ∈ univ.filter (fun x : F' => minpolyMonicIrreducible x = P),
      ψ (Algebra.trace F F' x) * χ (Algebra.norm F x) =
        lam χ ψ P.1 ^ (Module.finrank F F' / P.1.natDegree) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [← value_eq]
    have : minpoly F x = P.1 := congrArg Subtype.val hx
    rw [this]
  rw [sum_congr rfl hv, sum_const, fiber_card P hd, nsmul_eq_mul]

end HasseDavenportLift
end G
end PadicSections
