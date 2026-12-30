import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.Defs

noncomputable section
namespace MumfordTateTateForms.N

def HeadTau : Prop := ∀ c : ℤ, Thin {p | (p : ℤ) ∣ tau p - c}
def Head12 : Prop := ∀ c : ℤ, c ≠ 8 → Thin {p | (p : ℤ) ∣ r12 p - c}

def ConeSystemTheorem : Prop := ∀ (n l d : ℕ) (Δ : Seeded n) (D : Datum Δ l d) (t : ℕ → ℤ) (c₁ c₂ : ℤ),
  l.Prime → 0 < d → D.Spread → IsCoprime c₁ c₂ → (c₂ ≠ 0 ∨ Fat {p | D.Tr p (t p) ∧ ¬ (p : ℤ) ∣ t p}) →
  Thin {p | D.Tr p (t p) ∧ (p : ℤ) ∣ c₁ * t p + c₂}
def Has (t : ℕ → ℤ) : Prop := ∃ (n l d : ℕ) (Δ : Seeded n) (D : Datum Δ l d),
  l.Prime ∧ 0 < d ∧ D.Spread ∧ Thin {p | ¬ D.Tr p (t p)}
def Join : Prop := ∀ t : ℕ → ℤ, ConeSystemTheorem → Has t → ∀ c₁ c₂ : ℤ, c₁ ≠ 0 →
  (c₂ ≠ 0 ∨ Fat {p | ¬ (p : ℤ) ∣ t p}) → Thin {p | (p : ℤ) ∣ c₁ * t p + c₂}
def HasTau : Prop := ∃ t : ℕ → ℤ, Has t ∧ Thin {p | t p ≠ tau p ∧ t p ≠ -tau p}
def Has12 : Prop := ∃ t : ℕ → ℤ, Has t ∧
  Thin {p | ¬ (p : ℤ) ∣ r12 p - 8 - 16 * t p ∧ ¬ (p : ℤ) ∣ r12 p - 8 + 16 * t p}
def O : Prop := Fat {p | ¬ (p : ℤ) ∣ tau p}
def Tie : Prop := ConeSystemTheorem → (HasTau → O → HeadTau) ∧ (Has12 → Head12)

end MumfordTateTateForms.N
