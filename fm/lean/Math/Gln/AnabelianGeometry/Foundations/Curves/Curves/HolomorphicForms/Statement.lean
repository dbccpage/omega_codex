import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.Uniqueness

open Matrix

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

def DeckActsOnClassesByMatrix {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]} {FZ Fb : Type}
    [Field FZ] [Algebra E FZ] [Field Fb]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    {G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb} {h : ℕ} (B : FormsClassesData io G h)
    (ta : ConstantPreservingAut₃ E FZ) (T : Matrix (Fin h) (Fin h) ℤ_[q]) : Prop :=
  ∀ (e : Fin h → ℤ_[q]) (m : ℕ), HDiv.push ta (B.tl e m) - B.tl (T *ᵥ e) m ∈ Prin E FZ

def ActsOnClassesModPrincipalReduction {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]} {FZ Fb : Type}
    [Field FZ] [Algebra E FZ] [Field Fb]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    {G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb} {h : ℕ} (B : FormsClassesData io G h)
    (s : ConstantPreservingAut₃ E FZ) (A : Matrix (Fin h) (Fin h) ℤ_[q]) : Prop :=
  ∀ (e : Fin h → ℤ_[q]) (m : ℕ) (D : HDiv E FZ) (f : FZ), f ≠ 0 →
    IsDivOf E FZ f (((q : ℤ) ^ m) • D) →
    D - (HDiv.push s (B.tl e m) - B.tl (A *ᵥ e) m) ∈ Prin E FZ → f ∈ G.A → f⁻¹ ∈ G.A →
    ∃ g ∈ G.A, ∃ a : IsLocalRing.ResidueField ((PadicComplexInt q).comap io), a ≠ 0 ∧
      G.red f = algebraMap _ Fb a * G.red g ^ (q ^ m)

def ExistsFormsBasis : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∃ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl

def ExistsCompatibleTorsionClasses : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h, ∃ tl : (Fin D.C.h → ℤ_[D.q]) → ℕ → HDiv D.C.E D.C.FZ,
      ({ B with tl := tl } : FormsClassesData D.C.io D.C.G D.C.h).Cls ∧
      ({ B with tl := tl } : FormsClassesData D.C.io D.C.G D.C.h).ClsRed ∧
      (∃ T, DeckActsOnClassesByMatrix ({ B with tl := tl } : FormsClassesData D.C.io D.C.G D.C.h) D.C.ta T) ∧
      ∀ γ : D.C.Γ, D.C.IsIsom γ → ∃ A : Matrix (Fin D.C.h) (Fin D.C.h) ℤ_[D.q], IsUnit A ∧
        ActsOnClassesModPrincipalReduction ({ B with tl := tl } : FormsClassesData D.C.io D.C.G D.C.h) (D.C.act γ) A

def FormsClassesFixedDivisors : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.Cls →
      B.TorsionFunctionsFixed D.C

def FormsExistsIntegralLevelVector : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.Cls →
      ∀ (e : Fin D.C.h → ℤ_[D.q]) (m : ℕ), ∃ c : Fin D.C.h → ℂ_[D.q], (∀ j, ‖c j‖ ≤ 1) ∧ B.KeyAt e m c

def FormsLevelVectorUnique : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.Cls →
      ∀ (e : Fin D.C.h → ℤ_[D.q]) (m : ℕ) (c c' : Fin D.C.h → ℂ_[D.q]), (∀ j, ‖c j‖ ≤ 1) →
      (∀ j, ‖c' j‖ ≤ 1) → B.KeyAt e m c → B.KeyAt e m c' →
      ∀ j, ‖c j - c' j‖ ≤ ‖(D.q : ℂ_[D.q])‖ ^ m

def LevelVectorZeroOfPrincipalReduction : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (g : ℕ)
    (et : Fin g → KaehlerDifferential E FZ) (x0 : HPlace E FZ), LevelVectorHypotheses G et x0 →
    ∀ (X : HDiv E FZ) (m : ℕ) (D : HDiv E FZ) (f : FZ), f ≠ 0 →
      IsDivOf E FZ f (((q : ℤ) ^ m) • D) → D - X ∈ Prin E FZ → f ∈ G.A → f⁻¹ ∈ G.A →
      (∃ g ∈ G.A, ∃ a : IsLocalRing.ResidueField ((PadicComplexInt q).comap io), a ≠ 0 ∧
        G.red f = algebraMap _ Fb a * G.red g ^ (q ^ m)) →
      OmGen_KeyAt G et X m 0

def LevelOneVectorsIndependent : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.Cls → B.ClsRed →
      ∀ c : Fin D.C.h → Fin D.C.h → ℂ_[D.q], (∀ j i, ‖c j i‖ ≤ 1) →
      (∀ j, B.KeyAt (Pi.single j 1) 1 (c j)) →
      ∀ d : Fin D.C.h → ℂ_[D.q], (∀ j, ‖d j‖ ≤ 1) → (∀ i, ‖∑ j, d j * c j i‖ < 1) →
        ∀ j, ‖d j‖ < 1

def LevelVectorSemilinearEquivariance : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.Cls →
    ∀ (s : ConstantPreservingAut₃ D.C.E D.C.FZ) (σE : D.C.E ≃+* D.C.E) (σC : ℂ_[D.q] ≃+* ℂ_[D.q]),
      IsIsometricSemilinearAut₂ D.C.G s σE σC → (∀ f, s.σ (D.C.ta.σ f) = D.C.ta.σ (s.σ f)) →
      (∀ j k, s.σ (B.ea j k) = B.ea j k ∧ s.σ (B.eb j k) = B.eb j k) →
      ∀ A : Matrix (Fin D.C.h) (Fin D.C.h) ℤ_[D.q], ActsOnClassesModPrincipalReduction B s A →
      ∀ (e : Fin D.C.h → ℤ_[D.q]) (m : ℕ) (c : Fin D.C.h → ℂ_[D.q]), B.KeyAt e m c →
        B.KeyAt (A *ᵥ e) m (fun j => σC (c j))

def LevelVectorDeckEquivariance : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.Cls →
    ∀ T, DeckActsOnClassesByMatrix B D.C.ta T → ∃ M : Matrix (Fin D.C.h) (Fin D.C.h) D.C.E,
      (∀ P, IsSemilinearFormAction D.C.ta P → ∀ j, P (B.et j) = ∑ k, algebraMap D.C.E D.C.FZ (M j k) • B.et k) ∧
      ∀ (e : Fin D.C.h → ℤ_[D.q]) (m : ℕ) (c : Fin D.C.h → ℂ_[D.q]), B.KeyAt e m c →
        B.KeyAt (T *ᵥ e) m (M.transpose.map D.C.io *ᵥ c)

def FormsLevelVectorRationality : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.Cls →
      B.TorsionFunctionsFixed D.C → ∃ S : Finset D.C.E, ∀ (e : Fin D.C.h → ℤ_[D.q]) (m : ℕ),
      ∃ c : Fin D.C.h → ℂ_[D.q], (∀ j, ‖c j‖ ≤ 1) ∧ B.KeyAt e m c ∧ ∀ j, c j ∈ Subfield.closure
        (D.C.io '' (Subfield.closure (S : Set D.C.E) : Set D.C.E) ∪
          {z : ℂ_[D.q] | ∃ n : ℕ, Nat.Coprime n D.q ∧ 0 < n ∧ z ^ n = 1})

def FormsLimitPassage : Prop :=
  ExistsFormsBasis → ExistsCompatibleTorsionClasses → FormsClassesFixedDivisors → FormsExistsIntegralLevelVector → FormsLevelVectorUnique →
    LevelVectorZeroOfPrincipalReduction → LevelOneVectorsIndependent → LevelVectorSemilinearEquivariance → LevelVectorDeckEquivariance → FormsLevelVectorRationality → ExistsFormsClassesData

theorem existsFormsClassesData_of_limitPassage (h1 : ExistsFormsBasis) (h2 : ExistsCompatibleTorsionClasses) (h3 : FormsClassesFixedDivisors)
    (h4 : FormsExistsIntegralLevelVector) (h5 : FormsLevelVectorUnique) (h6 : LevelVectorZeroOfPrincipalReduction) (h7 : LevelOneVectorsIndependent)
    (h8 : LevelVectorSemilinearEquivariance) (h9 : LevelVectorDeckEquivariance) (h10 : FormsLevelVectorRationality) (hL : FormsLimitPassage) :
    ExistsFormsClassesData :=
  hL h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

end K
end PadicSections
