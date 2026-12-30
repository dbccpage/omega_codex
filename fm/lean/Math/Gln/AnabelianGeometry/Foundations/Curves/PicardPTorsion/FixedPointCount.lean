import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.DivisibleGroupFixedPoints
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.FiniteKernelImage

noncomputable section

namespace PadicSections
namespace G
namespace DivisibleGroupFixedCount

open PadicSections.G.DivisibleGroupEndomorphism

variable {M : Type*} [AddCommGroup M]

theorem count (p : ℕ) (hp : p.Prime) (σ : AddMonoid.End M)
    (hprim : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0) (hdiv : ∀ x : M, ∃ y : M, p • y = x)
    (hfin : ∀ n : ℕ, Finite (nsmulEndomorphism M (p ^ n)).ker) (htriv : ∀ x : M, (p ^ 2) • x = 0 → σ x = x)
    (hK : Finite {x : M // σ x = x}) :
    Nat.card {x : M // (σ ^ p) x = x} = Nat.card {x : M // σ x = x} * Nat.card (nsmulEndomorphism M p).ker := by
  let τ : M →+ M := (σ - 1 : AddMonoid.End M)
  have hτ : ∀ y, τ y = σ y - y := fun y => rfl
  have eK : τ.ker ≃ {x : M // σ x = x} :=
    Equiv.subtypeEquivRight (fun x => by rw [AddMonoidHom.mem_ker, hτ, sub_eq_zero])
  haveI : Finite τ.ker := Finite.of_equiv _ eK.symm
  let S : AddSubgroup M := (nsmulEndomorphism M p).ker.comap τ
  have eS : S ≃ {x : M // (σ ^ p) x = x} :=
    Equiv.subtypeEquivRight (fun x => by
      rw [DivisibleGroupFixedPoints.fix_pow_iff p σ hdiv hprim htriv x]; rfl)
  have hKS : τ.ker ≤ S := fun x hx => by
    show p • τ x = 0
    rw [AddMonoidHom.mem_ker.1 hx, smul_zero]
  have hmap : S.map τ = (nsmulEndomorphism M p).ker := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact hx
    · intro z hz
      obtain ⟨x, rfl⟩ := tor_le_range p hp τ hprim hdiv hfin hz
      exact ⟨x, show p • τ x = 0 from hz, rfl⟩
  rw [← Nat.card_congr eS, ← Nat.card_congr eK, card_le τ S hKS, hmap]

end DivisibleGroupFixedCount
end G
end PadicSections
