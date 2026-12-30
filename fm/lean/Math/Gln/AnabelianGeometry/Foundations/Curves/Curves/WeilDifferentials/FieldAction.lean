import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements

universe u

namespace PadicSections
namespace K

theorem functional_action_module : FunctionalActionModule.{u} := by
  intro k F _ _ _ f f' c ω ω'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext a; simp [repartitionDualSmul_apply]
  · ext a; simp only [repartitionDualSmul_apply]; rw [mul_comm, mul_smul]
  · ext a; simp [repartitionDualSmul_apply, add_smul]
  · ext a; simp [repartitionDualSmul_apply]
  · ext a; simp [repartitionDualSmul_apply, algebraMap_smul]
  · ext a; simp [repartitionDualSmul_apply]
  · intro hf h
    ext a
    have h1 : RepartitionDualSmul f ω (f⁻¹ • a) = 0 := by rw [h]; rfl
    rw [repartitionDualSmul_apply, smul_smul, mul_inv_cancel₀ hf, one_smul] at h1
    simpa using h1

end K
end PadicSections
