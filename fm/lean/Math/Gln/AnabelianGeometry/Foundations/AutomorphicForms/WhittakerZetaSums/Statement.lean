import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def ideleDivisor₂ (x : Ide ka K) : B.HDiv ka K :=
  if h : ∃ D : B.HDiv ka K, IsIdDiv x D then h.choose else 0

def ideleBallFunction (d : AD l ka K) (M : B.HDiv ka K) (x : Ide ka K) : PadicAlgCl l :=
  WhittakerSum d (-ideleDivisor₂ x - M) (ideleComponentFamily x)

variable (ka K) in
def principalMulCongruenceIdeles (M : B.HDiv ka K) : Subgroup (Ide ka K) :=
  Subgroup.closure ({h : Ide ka K | ∃ a : Kˣ, ∀ v, (h : B.HPlace ka K → Kˣ) v = a} ∪
    {h : Ide ka K | (∀ v : B.HPlace ka K, v.1.valuation ((h : B.HPlace ka K → Kˣ) v : K) = 1) ∧
      ∀ v : B.HPlace ka K, 0 < M v → v.1.valuation (((h : B.HPlace ka K → Kˣ) v : K) - 1) < 1})

def basePointIdele (d : AD l ka K) : Ide ka K := piE d.pi (Finsupp.single d.x0 1)

def gradedCharacterSum {R G : Type} [CommRing R] [CommGroup G] (H : Subgroup G) (dg : G → ℤ) (ch : G →* Rˣ)
    (f : G → R) (j : ℤ) : R :=
  ∑ᶠ (q : G ⧸ H) (_ : dg (Quotient.out q) = j), (ch (Quotient.out q) : R) * f (Quotient.out q)

def GradedCharacterSumSeparation : Prop :=
  ∀ (R : Type) [Field R] [IsAlgClosed R] [CharZero R] (G : Type) [CommGroup G] (H : Subgroup G)
    (dg : G → ℤ) (t : G) (f : G → R), (∀ g h, dg (g * h) = dg g + dg h) → dg t = 1 →
    (∀ h ∈ H, dg h = 0) → (∀ g, ∀ h ∈ H, f (g * h) = f g) →
    Finite (G ⧸ (H ⊔ Subgroup.zpowers t)) →
    (∀ ch : G →* Rˣ, (∀ h ∈ H, ch h = 1) → ch t = 1 → ∀ j,
      gradedCharacterSum H dg ch f j = gradedCharacterSum H dg ch⁻¹ f (-j)) →
    ∀ g, f g = f g⁻¹

def IdeleDivisorProperties : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    d.IsAdmissibleWhittakerData → (∀ (x : Ide ka K) (D : B.HDiv ka K), IsIdDiv x D → ideleDivisor₂ x = D ∧ ideleDivisor₂ x⁻¹ = -D) ∧
      (∀ x y : Ide ka K, (ideleDivisor₂ (x * y)).deg = (ideleDivisor₂ x).deg + (ideleDivisor₂ y).deg) ∧
      (ideleDivisor₂ (basePointIdele d)).deg = 1 ∧
      ∀ M : B.HDiv ka K, ∀ h ∈ principalMulCongruenceIdeles ka K M, (ideleDivisor₂ h).deg = 0

def IdeleBallFunctionInvariant : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    d.IsAdmissibleWhittakerData → ∀ M : B.HDiv ka K, 0 ≤ M → (∀ V, M V ≤ 1) →
      ∀ x : Ide ka K, ∀ h ∈ principalMulCongruenceIdeles ka K M, ideleBallFunction d M (x * h) = ideleBallFunction d M x

def RayClassQuotientFinite : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    d.IsAdmissibleWhittakerData → ∀ M : B.HDiv ka K, 0 ≤ M → Finite (Ide ka K ⧸ (principalMulCongruenceIdeles ka K M ⊔ Subgroup.zpowers (basePointIdele d)))

def CharacterSumFunctionalEquation : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    d.IsAdmissibleWhittakerData → ∀ M : B.HDiv ka K, 0 ≤ M → (∀ V, M V ≤ 1) → M d.x0 = 0 →
      ∀ ch : Ide ka K →* (PadicAlgCl l)ˣ, (∀ h ∈ principalMulCongruenceIdeles ka K M, ch h = 1) → ch (basePointIdele d) = 1 →
        ∀ j : ℤ, gradedCharacterSum (principalMulCongruenceIdeles ka K M) (fun x => (ideleDivisor₂ x).deg) ch (ideleBallFunction d M) j =
          gradedCharacterSum (principalMulCongruenceIdeles ka K M) (fun x => (ideleDivisor₂ x).deg) ch⁻¹ (ideleBallFunction d M) (-j)

theorem allWeylInvariantOnSquarefreeBalls_of (hS : GradedCharacterSumSeparation) (hD : IdeleDivisorProperties) (hI : IdeleBallFunctionInvariant) (hF : RayClassQuotientFinite) (hZ : CharacterSumFunctionalEquation) :
    AllWeylInvariantOnSquarefreeBalls := by
  intro l _ ka K _ _ _ d hok D Dx x hx hM0 hsq hx0
  obtain ⟨hdv, hadd, hT, hH⟩ := hD l ka K d hok
  have key := hS (PadicAlgCl l) (Ide ka K) (principalMulCongruenceIdeles ka K (-Dx - D)) (fun x => (ideleDivisor₂ x).deg)
    (basePointIdele d) (ideleBallFunction d (-Dx - D)) hadd hT (hH _) (hI l ka K d hok _ hM0 hsq)
    (hF l ka K d hok _ hM0) (hZ l ka K d hok _ hM0 hsq hx0) x
  unfold ideleBallFunction at key
  rw [(hdv x Dx hx).1, (hdv x Dx hx).2] at key
  have e1 : -Dx - (-Dx - D) = D := by abel
  have e2 : -(-Dx) - (-Dx - D) = Dx - (-Dx - D) := by abel
  rw [e1, e2] at key
  exact key

end FunctionFieldLFunctionRoots
end G
end PadicSections
