import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.PassageToLimit

open Matrix

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

def ClassesLieInEigenpart {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F)
    (B : FormsClassesData D.C.io D.C.G D.C.h) : Prop :=
  ∀ m : ℕ, ∃ a : Fin D.C.l → ℤ,
    (∀ j : ZMod D.C.l, ‖D.C.io (∑ i, (a i : D.C.E) * D.C.ζl ^ ((i : ℕ) * j.val)) -
        (if j ∈ D.C.ResidueIndexSet then 1 else 0)‖ ≤ ‖(D.q : ℂ_[D.q])‖ ^ m) ∧
    ∀ e : Fin D.C.h → ℤ_[D.q],
      ∑ i, a i • (HDiv.push D.C.ta)^[(i : ℕ)] (B.tl e m) - B.tl e m ∈ Prin D.C.E D.C.FZ

def ExistsTorsionClassesInEigenpart : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h, ∃ tl : (Fin D.C.h → ℤ_[D.q]) → ℕ → HDiv D.C.E D.C.FZ,
      ({ B with tl := tl } : FormsClassesData D.C.io D.C.G D.C.h).Cls ∧
      ({ B with tl := tl } : FormsClassesData D.C.io D.C.G D.C.h).ClsRed ∧
      ClassesLieInEigenpart D ({ B with tl := tl } : FormsClassesData D.C.io D.C.G D.C.h) ∧
      (∃ T, DeckActsOnClassesByMatrix ({ B with tl := tl } : FormsClassesData D.C.io D.C.G D.C.h) D.C.ta T) ∧
      ∀ γ : D.C.Γ, D.C.IsIsom γ → ∃ A : Matrix (Fin D.C.h) (Fin D.C.h) ℤ_[D.q], IsUnit A ∧
        ActsOnClassesModPrincipalReduction ({ B with tl := tl } : FormsClassesData D.C.io D.C.G D.C.h) (D.C.act γ) A

def ExistsLevelVectorInEigenpart : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.Cls →
      ClassesLieInEigenpart D B →
      ∀ (e : Fin D.C.h → ℤ_[D.q]) (m : ℕ), ∃ c : Fin D.C.h → ℂ_[D.q], (∀ j, ‖c j‖ ≤ 1) ∧ B.KeyAt e m c

def LevelVectorEquivarianceInEigenpart : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.Cls → B.ClsRed →
    ClassesLieInEigenpart D B →
    ∀ (s : ConstantPreservingAut₃ D.C.E D.C.FZ) (σE : D.C.E ≃+* D.C.E) (σC : ℂ_[D.q] ≃+* ℂ_[D.q]),
      IsIsometricSemilinearAut₂ D.C.G s σE σC → (∀ f, s.σ (D.C.ta.σ f) = D.C.ta.σ (s.σ f)) →
      (∀ j k, s.σ (B.ea j k) = B.ea j k ∧ s.σ (B.eb j k) = B.eb j k) →
      ∀ A : Matrix (Fin D.C.h) (Fin D.C.h) ℤ_[D.q], ActsOnClassesModPrincipalReduction B s A →
      ∀ (e : Fin D.C.h → ℤ_[D.q]) (m : ℕ) (c : Fin D.C.h → ℂ_[D.q]), B.KeyAt e m c →
        B.KeyAt (A *ᵥ e) m (fun j => σC (c j))

def LevelVectorRationalityInEigenpart : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl → B.Cls →
      ClassesLieInEigenpart D B → B.TorsionFunctionsFixed D.C → ∃ S : Finset D.C.E, ∀ (e : Fin D.C.h → ℤ_[D.q]) (m : ℕ),
      ∃ c : Fin D.C.h → ℂ_[D.q], (∀ j, ‖c j‖ ≤ 1) ∧ B.KeyAt e m c ∧ ∀ j, c j ∈ Subfield.closure
        (D.C.io '' (Subfield.closure (S : Set D.C.E) : Set D.C.E) ∪
          {z : ℂ_[D.q] | ∃ n : ℕ, Nat.Coprime n D.q ∧ 0 < n ∧ z ^ n = 1})

def FormsLimitPassageFromEigenpart : Prop :=
  ExistsFormsBasis → ExistsTorsionClassesInEigenpart → FormsClassesFixedDivisors → ExistsLevelVectorInEigenpart → FormsLevelVectorUnique →
    LevelOneVectorsIndependent → LevelVectorEquivarianceInEigenpart → LevelVectorDeckEquivariance → LevelVectorRationalityInEigenpart → ExistsFormsClassesData

theorem existsFormsClassesData_of_eigenpart (h1 : ExistsFormsBasis) (h2 : ExistsTorsionClassesInEigenpart) (h3 : FormsClassesFixedDivisors)
    (h4 : ExistsLevelVectorInEigenpart) (h5 : FormsLevelVectorUnique) (h7 : LevelOneVectorsIndependent) (h8 : LevelVectorEquivarianceInEigenpart)
    (h9 : LevelVectorDeckEquivariance) (h10 : LevelVectorRationalityInEigenpart) (hL : FormsLimitPassageFromEigenpart) : ExistsFormsClassesData :=
  hL h1 h2 h3 h4 h5 h7 h8 h9 h10

end K
end PadicSections
