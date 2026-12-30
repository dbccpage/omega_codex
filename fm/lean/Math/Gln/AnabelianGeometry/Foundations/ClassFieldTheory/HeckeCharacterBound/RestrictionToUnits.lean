import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterBound.TrivialityOnUnits
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterBound.EmptyModulus

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace HeckeUnitRestrictionBound

open LocalConstantIdele

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem quot_mem (l : ℕ) [Fact l.Prime] (M : Finset (B.HPlace ka K)) (n : ℕ) (hn : 0 < n)
    (v0 : B.HPlace ka K) (hv0 : v0 ∈ M) (hdeg : ∀ P ∈ M, P.deg = 1) (γ : kaˣ)
    (hγ : ∀ c : kaˣ, c ∈ Subgroup.zpowers γ) (χ ρ : Ide ka K →* (PadicAlgCl l)ˣ)
    (hχ : χ ∈ HeckeCharacterSet l M n) (hρ : ρ ∈ HeckeCharacterSet l M n)
    (he : ∀ w ∈ M.erase v0, χ (localConstantIdele₂ w γ) = ρ (localConstantIdele₂ w γ)) :
    χ * ρ⁻¹ ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) n := by
  have hpow : ∀ x, (χ * ρ⁻¹) x ^ n = 1 := fun x => by
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_pow, inv_pow, hχ.2 x, hρ.2 x, inv_one, mul_one]
  have hd : ∀ x : Ide ka K, (∃ a : Kˣ, ∀ v, (x : B.HPlace ka K → Kˣ) v = a) → (χ * ρ⁻¹) x = 1 :=
    fun x hx => by
      rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hχ.1.2.1 x hx, hρ.1.2.1 x hx, inv_one, mul_one]
  have hM : IsHecke M (χ * ρ⁻¹) := by
    refine ⟨⟨n, hn, hpow⟩, hd, fun x h1 h2 => ?_⟩
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hχ.1.2.2 x h1 h2, hρ.1.2.2 x h1 h2, inv_one, mul_one]
  refine ⟨⟨⟨n, hn, hpow⟩, hd, fun u hu _ => ?_⟩, hpow⟩
  refine HeckeTrivialOnUnits.res M v0 hv0 hdeg _ hM γ hγ (fun w hw => ?_) u hu
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply, he w hw, mul_inv_cancel]

end HeckeUnitRestrictionBound
end FunctionFieldLFunctionRoots
end G
end PadicSections
