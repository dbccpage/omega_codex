import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.Model

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open Polynomial

structure LineExpansionData (O k R E : Type) [CommRing O] [Field k] [CommRing R] [Algebra O R] [CommRing E] [Algebra O E] where
  (π : O) (p f : ℕ) (r : O →+* k) (τ : k →*₀ O) (t : R) (F : R →ₐ[O] R) (δ : Derivation O R R) (ι : LaurentSeries O →ₐ[O] E) (co : ℤ → (E →ₗ[O] O)) (lb : Option k → (R →ₐ[O] E))
namespace LineExpansionData
variable {O k R E : Type} [CommRing O] [Field k] [CommRing R] [Algebra O R] [CommRing E] [Algebra O E] (Λ : LineExpansionData O k R E)
def IsValidLineExpansion : Prop := Λ.p.Prime ∧ 1 ≤ Λ.f ∧ Irreducible Λ.π ∧ Λ.π ∣ (Λ.p : O) ∧ Λ.r Λ.π = 0 ∧ (∀ c, Λ.r (Λ.τ c) = c) ∧ Irreducible (algebraMap O R Λ.π) ∧ IsAdicComplete (Ideal.span {Λ.π}) R ∧
  (∀ P : O[X], algebraMap O R Λ.π ∣ aeval Λ.t P → C Λ.π ∣ P) ∧ (∀ x, ∃ P Q : O[X], ¬ C Λ.π ∣ Q ∧ algebraMap O R Λ.π ∣ x * aeval Λ.t Q - aeval Λ.t P) ∧ Λ.F Λ.t = Λ.t ^ Λ.p ^ Λ.f ∧ Λ.δ Λ.t = 1 ∧
  IsAdicComplete (Ideal.span {Λ.π}) E ∧ (∀ n x, Λ.co n (Λ.ι x) = x.coeff n) ∧ (∀ y, ∃ x, algebraMap O E Λ.π ∣ y - Λ.ι x) ∧ (∀ y (j : ℕ), (∀ n, Λ.π ^ j ∣ Λ.co n y) → algebraMap O E Λ.π ^ j ∣ y) ∧
  (∀ b, Λ.lb (some b) Λ.t = Λ.ι (HahnSeries.C (Λ.τ b) + HahnSeries.single 1 1)) ∧ Λ.lb none Λ.t = Λ.ι (HahnSeries.single (-1) 1)
def HasPoleBoundModPower (c d : ℕ) (y : E) : Prop := ∀ (m : ℕ) (n : ℤ), n < -((d + c * m : ℕ) : ℤ) → Λ.π ^ m ∣ Λ.co n y
def HasPoleBoundsOnLine (β : Finset k) (c d : ℕ) (x : R) : Prop := Λ.HasPoleBoundModPower c d (Λ.lb none x) ∧ ∀ b, if b ∈ β then Λ.HasPoleBoundModPower c d (Λ.lb (some b) x) else Λ.HasPoleBoundModPower 0 0 (Λ.lb (some b) x)
end LineExpansionData
def ForallLineExpansionData (P : ∀ (O k R E : Type) [CommRing O] [Field k] [CommRing R] [Algebra O R] [CommRing E] [Algebra O E] (_ : LineExpansionData O k R E), Prop) : Prop := ∀ (O k R E : Type) [CommRing O] [IsDomain O] [CharZero O]
  [IsDiscreteValuationRing O] [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra O R] [CommRing E] [Algebra O E] (Λ : LineExpansionData O k R E)
  [IsAdicComplete (Ideal.span {Λ.π}) O], Λ.IsValidLineExpansion → P O k R E Λ
def LnE : Prop := ∀ (O k : Type) [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Field k] [IsAlgClosed k] (π : O) [IsAdicComplete (Ideal.span {π}) O] (p f : ℕ) (r : O →+* k), p.Prime → 1 ≤ f →
  Irreducible π → π ∣ (p : O) → r π = 0 → Function.Surjective r → ∃ (R E : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R) (_ : Algebra O R) (_ : CommRing E) (_ : Algebra O E)
    (Λ : LineExpansionData O k R E), Λ.IsValidLineExpansion ∧ Λ.π = π ∧ Λ.p = p ∧ Λ.f = f ∧ Λ.r = r
def LinePartialFractionsResidues : Prop := ForallLineExpansionData fun O _ R _ _ _ _ _ _ _ Λ => ∀ β c d x, (Λ.HasPoleBoundsOnLine β 0 d x ↔ ∃ P : O[X], P.natDegree ≤ d * (β.card + 1) ∧ x * ∏ b ∈ β, (Λ.t - algebraMap O R (Λ.τ b)) ^ d = aeval Λ.t P) ∧
  (Λ.HasPoleBoundsOnLine β c d x → (∀ m : ℕ, ∃ g, Λ.HasPoleBoundsOnLine β 0 (d + c * m) g ∧ algebraMap O R Λ.π ^ m ∣ x - g) ∧ ∑ b ∈ β, Λ.co (-1) (Λ.lb (some b) x) = Λ.co 1 (Λ.lb none x)) ∧
  ∀ b (n : ℤ), Λ.co n (Λ.lb (some b) (Λ.δ x)) = (n + 1) * Λ.co (n + 1) (Λ.lb (some b) x)
def LineFrobeniusSplitting : Prop := ForallLineExpansionData fun O k R E _ _ _ _ _ _ Λ => let q := Λ.p ^ Λ.f
  (Function.Bijective fun u : Fin q → R => ∑ i : Fin q, Λ.t ^ (i : ℕ) * Λ.F (u i)) ∧ ∀ b : Option k, ∃ Φ : E →ₐ[O] E, (∀ x, Λ.lb b (Λ.F x) = Φ (Λ.lb (b.map (· ^ q)) x)) ∧
    (∀ c d y, Λ.HasPoleBoundModPower c d y → Λ.HasPoleBoundModPower (q * c + q) (q * d) (Φ y)) ∧ (∀ y, Λ.HasPoleBoundModPower 0 0 y → Λ.HasPoleBoundModPower 0 0 (Φ y) ∧ Λ.co 0 (Φ y) = Λ.co 0 y) ∧ ∀ c d (y : Fin q → E), Λ.HasPoleBoundModPower c d (∑ i : Fin q, Λ.lb b Λ.t ^ (i : ℕ) * Φ (y i)) →
      ∀ i, Λ.HasPoleBoundModPower (c / q + 2) (d / q + 1) (y i) ∧ (b ≠ none → c = 0 → d = 0 → Λ.HasPoleBoundModPower 0 0 (y i))

end FrobeniusSlopes
end G
end PadicSections
