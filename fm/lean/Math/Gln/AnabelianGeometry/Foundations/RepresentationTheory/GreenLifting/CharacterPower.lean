import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.CharacterPowerStatements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.CyclicInjectiveCharacter

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

theorem LGood1_holds : LGood1 := by
  intro p _ k _ _ _ te N hN
  classical
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ψ, hψ⟩ := exists_injective_character_of_isCyclic (rootsOfUnity N k)
  let φ : rootsOfUnity N k →* ℂˣ := te.comp (rootsOfUnity N k).subtype
  obtain ⟨j, hj⟩ := exists_character_eq_pow_of_injective ψ φ hψ
  have hx0 : ∀ x : k, x ^ N = 1 → x ≠ 0 := fun x hx h => by
    subst h; rw [zero_pow hN.ne'] at hx; exact zero_ne_one hx
  have hmem : ∀ x (hx : x ^ N = 1), Units.mk0 x (hx0 x hx) ∈ rootsOfUnity N k := fun x hx => by
    rw [mem_rootsOfUnity]; ext; simp [hx]
  let t : k → ℂ := fun x => if hx : x ^ N = 1 then ((ψ ⟨_, hmem x hx⟩ : ℂˣ) : ℂ) else 0
  have ht : ∀ x (hx : x ^ N = 1), t x = ψ ⟨_, hmem x hx⟩ := fun x hx => dif_pos hx
  refine ⟨t, ⟨?_, ?_⟩, j + Nat.card (rootsOfUnity N k), by have := Nat.card_pos (α := rootsOfUnity N k); omega, ?_⟩
  · intro x y hx hy
    have hxy : (x * y) ^ N = 1 := by rw [mul_pow, hx, hy, one_mul]
    rw [ht _ hxy, ht _ hx, ht _ hy, ← Units.val_mul, ← map_mul]
    congr 2
    ext; simp
  · intro x y hx hy h
    rw [ht _ hx, ht _ hy] at h
    have h2 := congrArg (fun u : rootsOfUnity N k => ((u : kˣ) : k)) (hψ (Units.ext h))
    simpa using h2
  · intro x hx
    rw [ht _ hx, teF, dif_neg (hx0 x hx), ← Units.val_pow_eq_pow_val, pow_add,
      ← map_pow ψ _ (Nat.card _), pow_card_eq_one', map_one, mul_one, ← hj]
    rfl

end GreenBrauerCharacters
end G
end PadicSections
