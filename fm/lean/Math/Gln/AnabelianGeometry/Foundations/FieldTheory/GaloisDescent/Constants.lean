import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.CommutingStatements

namespace PadicSections
namespace G

theorem twistedFrobeniusTrivialOnConstants_holds : TwistedFrobeniusTrivialOnConstants := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ S₁ S₂ g₁ g₂ al th h ph hph x hx
  obtain ⟨⟨-, -, -, -, -, hcard, -, -, -, -, -, -, hact, -⟩, -⟩ := h
  have h1 : hcActsAs ka₁ K₁ l S₁ (al ph) 1 := (hact ph 1 le_rfl).1 hph
  have hpx : ph x = x ^ Nat.card ka₂ := by simpa using hph x hx
  obtain ⟨n, hn, hxn⟩ := hx
  have hxn' : x ^ (Nat.card ka₂ ^ n) = x := Subtype.ext (by simpa using hxn)
  have hc : ((th x : hcM ka₁ K₁ l S₁) : AlgebraicClosure K₁) ∈
      constSet ka₁ (AlgebraicClosure K₁) := by
    refine ⟨n, hn, ?_⟩
    rw [hcard, ← SubmonoidClass.coe_pow, ← map_pow, hxn']
  have e : (al ph) (th x) = th (ph x) := by
    apply Subtype.ext
    rw [h1 _ hc, hpx, map_pow, pow_one, hcard]
  rw [← e]
  simp

end G
end PadicSections
