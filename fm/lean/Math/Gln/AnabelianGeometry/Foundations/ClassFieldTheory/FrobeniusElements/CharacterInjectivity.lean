import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.WellDefinedValue

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def FrobeniusMeetsEveryCoset : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (N : Subgroup (HE.GK K)), IsOpen (N : Set (HE.GK K)) → ∀ (g : HE.GK K)
    (S : Finset (B.HPlace ka K)), ∃ x : B.HPlace ka K, x ∉ S ∧ ∃ ph, IsFrobeniusOverPlace x ph ∧ g⁻¹ * ph ∈ N

theorem cFInjL_of (hD : FrobeniusMeetsEveryCoset) : ChebotarevGaloisCharacterUnique := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi M ch et et' h1 h2
  ext1 s
  have hN : IsOpen ((et.ker ⊓ et'.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
    rw [Subgroup.coe_inf]; exact h1.1.inter h2.1
  obtain ⟨x, hx, ph, hph, hs⟩ := hD p hp ka K hK _ hN s M
  rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
    map_inv, inv_mul_eq_one, inv_mul_eq_one] at hs
  rw [hs.1, hs.2, h1.2.2 x hx ph hph, h2.2.2 x hx ph hph]

end FunctionFieldLFunctionRoots
end G
end PadicSections
