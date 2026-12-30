import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.Integrality

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicIntegersFinite

open VirtualEigenvalueFunctions₂ CyclotomicIntegersNorm

variable (l : ℕ) [Fact l.Prime]

theorem exists_prim (N : ℕ) (hN : 1 ≤ N) : ∃ ζ : PadicAlgCl l, IsPrimitiveRoot ζ N := by
  have : NeZero N := ⟨by omega⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl l) N

theorem cyclotomicIntegers_eq_adjoin {N : ℕ} (hN : 1 ≤ N) {ζ : PadicAlgCl l} (hζ : IsPrimitiveRoot ζ N) :
    PadicCyclotomicIntegers l N = (Algebra.adjoin ℤ_[l] {ζ}).toSubring := by
  have : NeZero N := ⟨by omega⟩
  apply le_antisymm
  · refine Subring.closure_le.2 ?_
    rintro y (⟨a, rfl⟩ | hy)
    · show iK l a ∈ Algebra.adjoin ℤ_[l] {ζ}
      rw [← CyclotomicIntegersNorm.algebraMap_eq]
      exact Subalgebra.algebraMap_mem _ a
    · obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (show y ^ N = 1 from hy)
      exact Subalgebra.mem_toSubring.2
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ_[l] ζ) i)
  · intro y hy
    have hle : Algebra.adjoin ℤ_[l] {ζ} ≤
        { PadicCyclotomicIntegers l N with algebraMap_mem' := fun a => Subring.subset_closure (Or.inl ⟨a, rfl⟩) } := by
      refine Algebra.adjoin_le ?_
      rintro _ rfl
      exact Subring.subset_closure (Or.inr hζ.pow_eq_one)
    exact hle hy

@[instance_reducible]
def cyclotomicIntegersAlgebra (N : ℕ) : Algebra ℤ_[l] (PadicCyclotomicIntegers l N) :=
  ((iK l).codRestrict (PadicCyclotomicIntegers l N) (fun a => Subring.subset_closure (Or.inl ⟨a, rfl⟩))).toAlgebra

theorem coe_algebraMap_cyclotomicIntegers (N : ℕ) (a : ℤ_[l]) :
    ((@algebraMap ℤ_[l] (PadicCyclotomicIntegers l N) _ _ (cyclotomicIntegersAlgebra l N) a : PadicCyclotomicIntegers l N) : PadicAlgCl l) =
      (algebraMap ℚ_[l] (PadicAlgCl l)) (a : ℚ_[l]) := rfl

theorem finite {N : ℕ} (hN : 1 ≤ N) : @Module.Finite ℤ_[l] (PadicCyclotomicIntegers l N) _ _ (cyclotomicIntegersAlgebra l N).toModule := by
  let _ := cyclotomicIntegersAlgebra l N
  obtain ⟨ζ, hζ⟩ := exists_prim l N hN
  have hi : IsIntegral ℤ_[l] ζ := isIntegral l hN (Subring.subset_closure (Or.inr hζ.pow_eq_one))
  have hF : Module.Finite ℤ_[l] (Algebra.adjoin ℤ_[l] {ζ}) :=
    Algebra.finite_adjoin_simple_of_isIntegral hi
  have hE := cyclotomicIntegers_eq_adjoin l hN hζ
  let e : (Algebra.adjoin ℤ_[l] {ζ}) ≃ₗ[ℤ_[l]] PadicCyclotomicIntegers l N :=
    { toFun := fun x => ⟨x.1, (SetLike.ext_iff.1 hE _).2 (Subalgebra.mem_toSubring.2 x.2)⟩
      invFun := fun x => ⟨x.1, Subalgebra.mem_toSubring.1 ((SetLike.ext_iff.1 hE _).1 x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        apply Subtype.ext
        show c • (x : PadicAlgCl l) = iK l c * x
        rw [Algebra.smul_def]; rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Finite.equiv e

end CyclotomicIntegersFinite
end G
end PadicSections
