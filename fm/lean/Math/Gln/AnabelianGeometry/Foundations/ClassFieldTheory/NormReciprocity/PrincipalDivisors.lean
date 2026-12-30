import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.IdeleCharacter
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Reciprocity

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem exists_ideleCharacter_of_principal_reciprocity {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hF : B.IsFunField ka K) (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    {R : Type} [CommRing R] (a₀ : B.HPlace ka K) (μ : ℕ) (hμ : 0 < μ) (u : B.HPlace ka K → Rˣ) (n : ℕ)
    (hu : ∀ x, u x ^ n = 1)
    (hk : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D → Og a₀ (a - 1) μ →
      D.prod (fun x m => u x ^ m) = 1) :
    ∃ Y : Ide ka K →* Rˣ, (∀ x ∈ RaySubgroupOfDivisor (Finsupp.single a₀ (μ : ℤ)), Y x = 1) ∧
      ∀ x ≠ a₀, Y (piE pi (Finsupp.single x 1)) = u x := by
  have hm : (0 : B.HDiv ka K) ≤ Finsupp.single a₀ (μ : ℤ) := by
    intro v; by_cases h : v = a₀
    · subst h; simp
    · simp [Ne.symm h]
  have hh : ∀ D D' : B.HDiv ka K, (D + D').prod (fun x m => u x ^ m) =
      D.prod (fun x m => u x ^ m) * D'.prod (fun x m => u x ^ m) := fun D D' =>
    Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)
  have hn : ∀ D : B.HDiv ka K, D.prod (fun x m => u x ^ m) ^ n = 1 := by
    intro D
    rw [Finsupp.prod, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun x _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu, one_zpow]
  have hk' : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ (Finsupp.single a₀ (μ : ℤ)).support, Og v (a - 1) ((Finsupp.single a₀ (μ : ℤ)) v)) →
      D.prod (fun x m => u x ^ m) = 1 := by
    intro a D ha hD hog
    refine hk a D ha hD ?_
    have := hog a₀ (by simp [hμ.ne'])
    simpa using this
  obtain ⟨ch, -, hprin, hUD, hval⟩ := exists_ideleChar_of_rayClassChar ka K hF pi hpi (Finsupp.single a₀ (μ : ℤ)) hm
    (fun D => D.prod (fun x m => u x ^ m)) n hh hn hk'
  refine ⟨ch, fun x hx => ?_, fun x hx => ?_⟩
  · have hle : RaySubgroupOfDivisor (Finsupp.single a₀ (μ : ℤ)) ≤ ch.ker := by
      refine sup_le ((Subgroup.closure_le _).2 fun y hy => ?_) fun y hy => hUD y hy
      exact hprin y hy
    exact hle hx
  · rw [hval _ (fun v hv => by
      have : v = a₀ := by simpa using Finsupp.support_single_subset hv
      subst this; simp [hx])]
    simp

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
