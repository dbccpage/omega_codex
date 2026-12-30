import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.Defs

open Matrix

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]} {FZ Fb : Type} [Field FZ]
  [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]

def TorsionSystemLevelDivisor {h : ℕ} (D : Fin h → ℕ → HDiv E FZ) (e : Fin h → ℤ_[q]) (m : ℕ) : HDiv E FZ :=
  ∑ j, (((e j).appr m : ℕ) : ℤ) • D j m

def IsCompatibleTorsionSystem {h : ℕ} (D : Fin h → ℕ → HDiv E FZ) : Prop :=
  ∀ (j : Fin h) (m : ℕ), D j m ∈ DegreeZeroDivisors E FZ ∧ ((q : ℤ) ^ m) • D j m ∈ Prin E FZ ∧
    (q : ℤ) • D j (m + 1) - D j m ∈ Prin E FZ

def HasIndependentReductions (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) {h : ℕ}
    (D : Fin h → ℕ → HDiv E FZ) : Prop :=
  ∀ (m : ℕ) (n : Fin h → ℤ) (D' : HDiv E FZ) (f : FZ), f ≠ 0 →
    IsDivOf E FZ f (((q : ℤ) ^ m) • D') → D' - ∑ j, n j • D j m ∈ Prin E FZ → f ∈ G.A →
    f⁻¹ ∈ G.A →
    (∃ g ∈ G.A, ∃ a : IsLocalRing.ResidueField ((PadicComplexInt q).comap io), a ≠ 0 ∧
      G.red f = algebraMap _ Fb a * G.red g ^ (q ^ m)) →
    ∀ j, ((q : ℤ) ^ m) ∣ n j

def DeckMovesTorsionSystems {h : ℕ} (ta : ConstantPreservingAut₃ E FZ) (D : Fin h → ℕ → HDiv E FZ)
    (T : Matrix (Fin h) (Fin h) ℤ_[q]) : Prop :=
  ∀ (j : Fin h) (m : ℕ),
    HDiv.push ta (D j m) - ∑ k, (((T k j).appr m : ℕ) : ℤ) • D k m ∈ Prin E FZ

def TorsionSystemsGiveClasses : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (h : ℕ) (B : FormsClassesData io G h) (D : Fin h → ℕ → HDiv E FZ),
    IsCompatibleTorsionSystem (q := q) D → ({ B with tl := TorsionSystemLevelDivisor D } : FormsClassesData io G h).Cls

def DeckMovesClassesOfSystems : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (h : ℕ) (D : Fin h → ℕ → HDiv E FZ) (ta : ConstantPreservingAut₃ E FZ)
    (T : Matrix (Fin h) (Fin h) ℤ_[q]), (∀ f : FZ, f ∈ G.A ↔ ta.σ f ∈ G.A) →
    (∀ c : E, ta.σ (algebraMap E FZ c) = algebraMap E FZ c) →
    IsCompatibleTorsionSystem (q := q) D → DeckMovesTorsionSystems ta D T →
    ∀ (e : Fin h → ℤ_[q]) (m : ℕ),
      HDiv.push ta (TorsionSystemLevelDivisor D e m) - TorsionSystemLevelDivisor D (T *ᵥ e) m ∈ Prin E FZ

def ClassReductionOfSystems : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (h : ℕ) (B : FormsClassesData io G h) (D : Fin h → ℕ → HDiv E FZ),
    IsCompatibleTorsionSystem (q := q) D → HasIndependentReductions G D → ({ B with tl := TorsionSystemLevelDivisor D } : FormsClassesData io G h).ClsRed

end K
end PadicSections
