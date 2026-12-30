import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.RootsModuloLevel

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

def LuH (l q₁ D : ℕ) (n n' : ℤ) (la la' : ∀ m : ℕ, ZMod m) : Prop :=
  ∀ i : ℕ, (D : ZMod (q₁ ^ l ^ i - 1)) * ((n : ZMod (q₁ ^ l ^ i - 1)) * (q₁ : ZMod (q₁ ^ l ^ i - 1)) ^ (la (l ^ i)).val
      - (n' : ZMod (q₁ ^ l ^ i - 1)) * (q₁ : ZMod (q₁ ^ l ^ i - 1)) ^ (la' (l ^ i)).val) = 0

def TwoCompatibleExponentSystems : Prop := ∀ (l q₁ : ℕ) (la la' : ∀ m : ℕ, ZMod m), l.Prime → 2 ≤ q₁ →
  CharacterSumRootsModLevel.IsCompatibleAtPrimePowerLevels l (fun m => m) la → CharacterSumRootsModLevel.IsCompatibleAtPrimePowerLevels l (fun m => m) la' →
  ∃ e : ℕ, (∀ (D : ℕ) (n n' : ℤ), 1 ≤ D → LuH l q₁ D n n' la la' → n * (q₁ : ℤ) ^ e = n') ∨
    (∀ (D : ℕ) (n n' : ℤ), 1 ≤ D → LuH l q₁ D n n' la la' → n = n' * (q₁ : ℤ) ^ e)

def TowerOfBasesAndSigns : Prop := ∀ p l : ℕ, p.Prime → l.Prime → p ≠ l → ∃ f₁ : ℕ, 1 ≤ f₁ ∧ (∀ i, ∃ n₀, (∀ j, ((p : ZMod (l ^ n₀)) ^ j = 1 ∨ (p : ZMod (l ^ n₀)) ^ j = -1) ↔ f₁ * l ^ i ∣ j)) ∧
  ((∀ b, ∃ i, l ^ b ∣ p ^ (f₁ * l ^ i) - 1) ∨ (l ≠ 2 ∧ ∀ b, ∃ i, l ^ b ∣ p ^ (f₁ * l ^ i) + 1)) ∧ ∀ B, ∃ i₀, ∀ i₁, i₀ ≤ i₁ → ∃ M₀, M₀ ∣ p ^ (f₁ * l ^ i₁) - 1 ∧
    ∀ i r, r.Prime → r ≠ l → r ≤ B → ¬ r ∣ ((p ^ (f₁ * l ^ i₁)) ^ l ^ i - 1) / M₀

end AffineCurveCorrespondences
end G
end PadicSections
