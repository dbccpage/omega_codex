import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

omit [Algebra k F] [IsScalarTower k F E₁] in
theorem kummerTower_root_pow {l a : ℕ} (c : KummerCyclicCover (k := k) (F := E₁) l E) {f : F}
    (hf : c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f) (ha : 1 ≤ a) :
    c.y ^ (l ^ a) = algebraMap E₁ E (algebraMap F E₁ f) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [pow_succ', pow_mul, c.pow, ← map_pow, show b + 1 - 1 = b by omega] at *
  rw [hf]

theorem pull_pull_smul (g : F) (η : KaehlerDifferential k F) :
    pull E (pull E₁ (g • η)) =
      algebraMap E₁ E (algebraMap F E₁ g) • pull E (pull E₁ η) := by
  rw [LinearMap.map_smul, ← algebraMap_smul E₁ g (pull E₁ η), LinearMap.map_smul,
    algebraMap_smul E]

theorem pull_pull_dd (x : F) :
    pull E (pull E₁ (dd (k := k) x)) = dd (k := k) (algebraMap E₁ E (algebraMap F E₁ x)) := by
  simp only [pull, dd, KaehlerDifferential.map_D]

end G
end PadicSections

end
