import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part01

noncomputable section
namespace ProPGrothendieck.FreeCase
open ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
def TorsionBasesCyclotomicTwist : Prop := ∀ (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] (C : IntermediateField k F) (B : ∀ w, ((Fin w → ℚ_[p]) →+ FW.To k C) → Prop), Nonempty (k →+* PadicAlgCl p) → Cv C ∅ →
  (∀ w b, B w b ↔ (∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) ∧ ∀ x (n : ℕ), p ^ n • x = 0 → x ∈ b.range) → (∃ w b, B w b) ∧ ∀ w b, B w b → ∃ e : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] PadicH1OfSubfield p C, ∀ (a : ConstantPreservingAutomorphisms k F) (s : RingAut C), (∀ z : C, a.1.1 z = s z) →
    ∀ v v' y, CarriesFunctionTo a.1.1 (e v).1 (e v').1 → FW.Ph s.symm.toRingHom (b v) y → y = b ((((cyclotomicCharacter k p a.1.2 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • v')
end ProPGrothendieck.FreeCase
