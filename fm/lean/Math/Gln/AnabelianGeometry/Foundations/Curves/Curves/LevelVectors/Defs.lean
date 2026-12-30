import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]} {FZ Fb : Type} [Field FZ]
  [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]

def IsIntegralHolomorphicBasis (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) {g : ℕ}
    (et : Fin g → KaehlerDifferential E FZ) : Prop :=
  (∀ j, G.IsIntForm (et j) ∧ PadicSections.O.FormIn (k := E) 0 (et j)) ∧
  ∀ ω : KaehlerDifferential E FZ, G.IsIntForm ω → PadicSections.O.FormIn (k := E) 0 ω →
    ∃! c : Fin g → (PadicComplexInt q).comap io, ω = ∑ j, algebraMap E FZ (c j : E) • et j

def OmGen_KeyAt (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) {g : ℕ}
    (et : Fin g → KaehlerDifferential E FZ) (D0 : HDiv E FZ) (m : ℕ) (c : Fin g → ℂ_[q]) : Prop :=
  ∀ (D : HDiv E FZ) (f : FZ), f ≠ 0 → IsDivOf E FZ f (((q : ℤ) ^ m) • D) →
    D - D0 ∈ Prin E FZ → f ∈ G.A → f⁻¹ ∈ G.A →
    ∀ (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb) (tp : FZ)
      (ex : G.discRing2 W →+* PowerSeries ((PadicComplexInt q).comap io)),
      G.IsDiscExp2 W tp ex → (∀ P ∈ D.support, ¬ G.RedAt P W) →
      ∃ (gg : G.discRing2 W) (b : Fin g → G.discRing2 W),
        PadicSections.O.dlog (k := E) f = (gg : FZ) • KaehlerDifferential.D E FZ tp ∧
        (∀ j, et j = (b j : FZ) • KaehlerDifferential.D E FZ tp) ∧
        ∀ n : ℕ, ‖io ((PowerSeries.coeff n (ex gg) : (PadicComplexInt q).comap io) : E) -
            ∑ j, c j * io ((PowerSeries.coeff n (ex (b j)) : (PadicComplexInt q).comap io) : E)‖ ≤
          ‖(q : ℂ_[q])‖ ^ m

def IsActionOnForms (s : ConstantPreservingAut₃ E FZ) (P : KaehlerDifferential E FZ →+ KaehlerDifferential E FZ) :
    Prop :=
  (∀ f : FZ, P (KaehlerDifferential.D E FZ f) = KaehlerDifferential.D E FZ (s.σ f)) ∧
    ∀ (f : FZ) (ω : KaehlerDifferential E FZ), P (f • ω) = s.σ f • P ω

def IsIsometricSemilinearAut₂ (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (s : ConstantPreservingAut₃ E FZ)
    (σE : E ≃+* E) (σC : ℂ_[q] ≃+* ℂ_[q]) : Prop :=
  (∀ c : E, s.σ (algebraMap E FZ c) = algebraMap E FZ (σE c)) ∧
  (∀ c : E, ‖io (σE c)‖ = ‖io c‖) ∧ (∀ f : FZ, f ∈ G.A ↔ s.σ f ∈ G.A) ∧
  (∀ x, ‖σC x‖ = ‖x‖) ∧ ∀ c : E, σC (io c) = io (σE c)

def LevelVectorHypotheses (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) {g : ℕ}
    (et : Fin g → KaehlerDifferential E FZ) (x0 : HPlace E FZ) : Prop :=
  V.ClosedRk1 E ((PadicComplexInt q).comap io) ∧ G.NoDefect ∧ x0.deg = 1 ∧ IsIntegralHolomorphicBasis G et

def ExistsIntegralLevelVector : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (g : ℕ)
    (et : Fin g → KaehlerDifferential E FZ) (x0 : HPlace E FZ), LevelVectorHypotheses G et x0 →
    ∀ (D0 : HDiv E FZ) (m : ℕ), D0 ∈ DegreeZeroDivisors E FZ → ((q : ℤ) ^ m) • D0 ∈ Prin E FZ →
      ∃ c : Fin g → ℂ_[q], (∀ j, ‖c j‖ ≤ 1) ∧ OmGen_KeyAt G et D0 m c

def LevelVectorUnique : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (g : ℕ)
    (et : Fin g → KaehlerDifferential E FZ) (x0 : HPlace E FZ), LevelVectorHypotheses G et x0 →
    ∀ (D0 : HDiv E FZ) (m : ℕ) (c c' : Fin g → ℂ_[q]), (∀ j, ‖c j‖ ≤ 1) → (∀ j, ‖c' j‖ ≤ 1) →
      OmGen_KeyAt G et D0 m c → OmGen_KeyAt G et D0 m c' →
      ∀ j, ‖c j - c' j‖ ≤ ‖(q : ℂ_[q])‖ ^ m

def LevelVectorEquivariant : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (g : ℕ)
    (et : Fin g → KaehlerDifferential E FZ) (x0 : HPlace E FZ), LevelVectorHypotheses G et x0 →
    ∀ (s : ConstantPreservingAut₃ E FZ) (σE : E ≃+* E) (σC : ℂ_[q] ≃+* ℂ_[q]), IsIsometricSemilinearAut₂ G s σE σC →
    ∃ M : Matrix (Fin g) (Fin g) ℂ_[q], (∀ i j, ‖M i j‖ ≤ 1) ∧ ‖M.det‖ = 1 ∧
      ∀ (D0 : HDiv E FZ) (m : ℕ) (c : Fin g → ℂ_[q]), OmGen_KeyAt G et D0 m c →
        OmGen_KeyAt G et (HDiv.push s D0) m (fun k => ∑ j, σC (c j) * M j k)

def DlogZeroModOfLevelOneVector : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (g : ℕ)
    (et : Fin g → KaehlerDifferential E FZ) (x0 : HPlace E FZ), LevelVectorHypotheses G et x0 →
    ∀ (D0 : HDiv E FZ) (c : Fin g → ℂ_[q]), OmGen_KeyAt G et D0 1 c →
      (∀ j, ‖c j‖ ≤ ‖(q : ℂ_[q])‖) → ∀ (D : HDiv E FZ) (f : FZ), f ≠ 0 →
      IsDivOf E FZ f ((q : ℤ) • D) → D - D0 ∈ Prin E FZ → f ∈ G.A → f⁻¹ ∈ G.A →
      V.DlogVanishesModQ G q f

def ExistsGaussUnitOffDiscs : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (g : ℕ)
    (et : Fin g → KaehlerDifferential E FZ) (x0 : HPlace E FZ), LevelVectorHypotheses G et x0 →
    ∀ (D0 : HDiv E FZ) (m : ℕ), D0 ∈ DegreeZeroDivisors E FZ → ((q : ℤ) ^ m) • D0 ∈ Prin E FZ →
    ∀ WW : Finset (HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb),
    ∃ (D : HDiv E FZ) (f : FZ), f ≠ 0 ∧ IsDivOf E FZ f (((q : ℤ) ^ m) • D) ∧
      D - D0 ∈ Prin E FZ ∧ f ∈ G.A ∧ f⁻¹ ∈ G.A ∧
      (∀ P ∈ D.support, ∀ W ∈ WW, ¬ G.RedAt P W) ∧ x0.1.valuation (f - 1) < 1

def LevelVectorRationality : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (g : ℕ)
    (et : Fin g → KaehlerDifferential E FZ) (x0 : HPlace E FZ), LevelVectorHypotheses G et x0 →
    ∀ S : Set (ConstantPreservingAut₃ E FZ × (E ≃+* E) × (ℂ_[q] ≃+* ℂ_[q])),
    (∀ x ∈ S, IsIsometricSemilinearAut₂ G x.1 x.2.1 x.2.2 ∧ HPlace.push x.1 x0 = x0 ∧
      ∀ P, IsActionOnForms x.1 P → ∀ j, P (et j) = et j) →
    ∀ (D0 : HDiv E FZ) (m : ℕ), D0 ∈ DegreeZeroDivisors E FZ → ((q : ℤ) ^ m) • D0 ∈ Prin E FZ →
      (∀ x ∈ S, HDiv.push x.1 D0 - D0 ∈ Prin E FZ) →
      ∃ c : Fin g → ℂ_[q], (∀ j, ‖c j‖ ≤ 1) ∧ OmGen_KeyAt G et D0 m c ∧
        (∀ j, c j ∈ Set.range io) ∧ ∀ x ∈ S, ∀ j, x.2.2 (c j) = c j

def ExistsIntegralHolomorphicBasis : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb),
    V.ClosedRk1 E ((PadicComplexInt q).comap io) → G.NoDefect →
    ∃ (g : ℕ) (et : Fin g → KaehlerDifferential E FZ), (g : ℤ) = G.genus ∧ IsIntegralHolomorphicBasis G et

end K
end PadicSections
