import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.MatrixNorm

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G]

def congruenceNormalSubgroup (M : G →* Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) (hB : ∀ g, entriesNormLe 1 (M g)) (r : ℝ)
    (hr : 0 < r) : Subgroup G where
  carrier := {g | entriesNormLt r (M g - 1)}
  one_mem' := by
    intro i j; simp [hr]
  mul_mem' := by
    intro a b ha hb
    have : M (a * b) - 1 = M a * (M b - 1) + (M a - 1) := by
      rw [map_mul, mul_sub, mul_one]; abel
    show entriesNormLt r (M (a * b) - 1)
    rw [this]
    exact entriesNormLt_add (entriesNormLt_mul_left (hB a) hb) ha
  inv_mem' := by
    intro a ha
    have h1 : M a⁻¹ * M a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have : M a⁻¹ - 1 = -(M a⁻¹ * (M a - 1)) := by
      rw [mul_sub, h1, mul_one]; abel
    show entriesNormLt r (M a⁻¹ - 1)
    rw [this]
    exact entriesNormLt_neg (entriesNormLt_mul_left (hB _) ha)

theorem congruenceNormalSubgroup_mem {M : G →* Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} {hB : ∀ g, entriesNormLe 1 (M g)}
    {r : ℝ} {hr : 0 < r} {g : G} : g ∈ congruenceNormalSubgroup M hB r hr ↔ entriesNormLt r (M g - 1) := Iff.rfl

theorem congruenceNormalSubgroup_normal (M : G →* Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) (hB : ∀ g, entriesNormLe 1 (M g))
    (r : ℝ) (hr : 0 < r) : (congruenceNormalSubgroup M hB r hr).Normal := by
  constructor
  intro g hg h
  rw [congruenceNormalSubgroup_mem] at hg ⊢
  have h1 : M h * M h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have : M (h * g * h⁻¹) - 1 = M h * (M g - 1) * M h⁻¹ := by
    rw [map_mul, map_mul, mul_sub, sub_mul, mul_one, h1]
  rw [this]
  exact entriesNormLt_mul_right (entriesNormLt_mul_left (hB h) hg) (hB _)

end FunctionFieldLFunctionRoots
end G
end PadicSections
