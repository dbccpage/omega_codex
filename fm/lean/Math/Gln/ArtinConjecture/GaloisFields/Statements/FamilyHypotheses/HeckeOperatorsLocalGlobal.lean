import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HeckeOperators
set_option autoImplicit false

noncomputable section

namespace ArtinGalois.Fam
open ArtinGalois.ParahoricJacquetModule

open DworkFamily.St (Ql)
open LocalCorrespondence (lf)
def SelectedEigenvectors {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {x : LocalCorrespondence.LF} (b : ℕ) (σ : LocalCorrespondence.Irr x (2 * b + 1)) (ϖ : x.Kˣ)
    (χ : x.K →*₀ ℂ) : Set σ.V :=
  {v | v ∈ InvertiblePartEigenspace σ (b + 1) 1 ϖ χ ∧ ∃ cp cm : ℕ → ℂ,
    RootsCong ι (x.q : ℝ) (b + 1) (fun j => ((j : ℝ) * (j - 1) / 2 - j * b)) cp 1 ∧
    RootsCong ι (x.q : ℝ) b (fun j => ((j : ℝ) * (j + 1) / 2)) cm (-1) ∧
    (∀ j, 1 ≤ j → j ≤ b + 1 → GEv (hkJ σ (b + 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ)) (cp j) v) ∧
    (∃ cz : ℂ, cz ≠ 0 ∧ GEv (centralBlockOperator σ (b + 1) ϖ) cz v ∧ ∀ j, 1 ≤ j → j ≤ b →
      GEv (hkJ σ (b + 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp (b + 1) ϖ * ArtinGalois.CyclicBaseChangeInputs.lm (b + 1) j ϖ)) (cz * cm j) v) ∧ cp 0 = 1 ∧ cm 0 = 1}
def EvAt {x : LocalCorrespondence.LF} (b : ℕ) (σ : LocalCorrespondence.Irr x (2 * b + 1)) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) (v : σ.V) (cp cm : ℕ → ℂ) : Prop :=
  cp 0 = 1 ∧ cm 0 = 1 ∧ (∀ j, 1 ≤ j → j ≤ b + 1 → GEv (hkJ σ (b + 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ)) (cp j) v) ∧
    GEv (centralBlockOperator σ (b + 1) ϖ) (cp (b + 1)) v ∧
    ∀ j, 1 ≤ j → j ≤ b → GEv (hkJ σ (b + 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp (b + 1) ϖ * ArtinGalois.CyclicBaseChangeInputs.lm (b + 1) j ϖ)) (cp (b + 1) * cm j) v
def SelectedEigenvaluesIndependent : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (x : LocalCorrespondence.LF) (b : ℕ) (σ : LocalCorrespondence.Irr x (2 * b + 1)), σ.Generic → ‖ι.symm (x.q : ℂ) - 1‖ < 1 →
  ∀ (ϖ : x.Kˣ) (Φ : x.W), (a x Φ : x.K) = ϖ → ∀ (χ χ' : x.K →*₀ ℂ), ArtinGalois.CyclicBaseChangeInputs.IsChi 1 ϖ χ → ArtinGalois.CyclicBaseChangeInputs.IsChi 1 ϖ χ' →
  ∀ (v v' : σ.V) (cp cm cp' cm' : ℕ → ℂ), v ∈ SelectedEigenvectors ι b σ ϖ χ → v' ∈ SelectedEigenvectors ι b σ ϖ χ' → v ≠ 0 → v' ≠ 0 →
    EvAt b σ ϖ χ v cp cm → EvAt b σ ϖ χ' v' cp' cm' →
    (∀ j, j ≤ b + 1 → cp j = cp' j) ∧ ∀ j, j ≤ b → cp (b + 1) * cm j = cp' (b + 1) * cm' j

def SelectedVectorEigenvaluesGlobal : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    n ≠ 0 → IsOfFinOrder χ.μ → IsForm n χ φ → EvF n χ φ f →
    ∀ i (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w (D.q i n) → ∀ (hR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w),
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (e : LocalCorrespondence.Ext (lf (D.q i n)) (lf w)) (Φ : (lf w).W) U,
      e.Over → ((ar (lf w) Φ : (lf w).Kˣ) : (lf w).K) = e.f (D.unif i n) → Blocks r Φ φ U →
    ∀ (σ : LocalCorrespondence.Irr (lf w) (2 * B.b + 1)), IsLocalComponentOrTwist i n w φ σ → σ.Generic → ‖B.iC.symm ((lf w).q : ℂ) - 1‖ < 1 →
      ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
        ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ o : LevelOperatorChoice W0 f cc πU,
          ∃ (χ' : (lf w).K →*₀ ℂ) (v : σ.V) (cp cm : ℕ → ℂ), ArtinGalois.CyclicBaseChangeInputs.IsChi 1 (ar (lf w) Φ) χ' ∧
            v ∈ SelectedEigenvectors B.iC B.b σ (ar (lf w) Φ) χ' ∧ v ≠ 0 ∧ EvAt B.b σ (ar (lf w) Φ) χ' v cp cm ∧
            (∀ j, j ≤ B.b + 1 → ∀ u ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (o.P ⟨w, hR⟩ j)) u = B.iC.symm (cp j) • u) ∧
            ∀ j, j ≤ B.b → ∀ u ∈ UnitPartEigenspace o D.β,
              cohomologyEndomorphism D.β (cochainMapOfHom D (o.M ⟨w, hR⟩ j)) u = B.iC.symm (cp (B.b + 1) * cm j) • u

def SelectedLineEigencharOfGlobal : Prop := SelectedVectorEigenvaluesGlobal → SelectedEigenvaluesIndependent → SelectedLineEigencharacter
def SelectedGlobalOfComparison : Prop := ComplexGaloisComparisonAtPoint → GelfandKazhdanDuality → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine →
  ArtinGalois.CuspidalCohomologyInputs.GenIn → GenTw → ArtinGalois.Fam.StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → SelectedVectorEigenvaluesGlobal
def SelectedIndependentOfLLC : Prop := ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → LocalCorrespondence.LLC → SelectedEigenvaluesIndependent
end ArtinGalois.Fam
