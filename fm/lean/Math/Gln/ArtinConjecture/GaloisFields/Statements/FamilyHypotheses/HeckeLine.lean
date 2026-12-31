import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open LocalCorrespondence (lf)
open NumberField IsDedekindDomain
open ArtinGalois.ParahoricJacquetModule

def IsLocalComponentOrTwist {B : Base} {D : Datum B} (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (φ : RamanujanSelberg.G D.K D.N → ℂ)
    (σ : LocalCorrespondence.Irr (lf w) (2 * B.b + 1)) : Prop :=
  ∃ (h : D.N = 2 * B.b + 1) (σ0 : LocalCorrespondence.Irr (lf w) D.N), ArtinGalois.Aut.Loc w φ σ0 ∧
    (PlaceLiesAbove w (D.qt i n) → h ▸ σ0 = σ) ∧ (¬ PlaceLiesAbove w (D.qt i n) → IsThTw (h ▸ σ0) σ)

def LocalParameterTwoBlocks : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    n ≠ 0 → IsOfFinOrder χ.μ → IsForm n χ φ → EvF n χ φ f →
    ∀ i (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w (D.q i n) → D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (e : LocalCorrespondence.Ext (lf (D.q i n)) (lf w)) (Φ : (lf w).W) U,
      e.Over → ((ar (lf w) Φ : (lf w).Kˣ) : (lf w).K) = e.f (D.unif i n) → Blocks r Φ φ U →
    ∃ (σ : LocalCorrespondence.Irr (lf w) (2 * B.b + 1)) (χq : (lf w).K →*₀ ℂ), IsLocalComponentOrTwist i n w φ σ ∧
      σ.Generic ∧ ArtinGalois.CyclicBaseChangeInputs.IsChi 1 (ar (lf w) Φ) χq ∧ ‖B.iC.symm ((lf w).q : ℂ) - 1‖ < 1 ∧
      (∃ U' : Fin (2 * B.b + 1) → LocalCorrespondence.WD (lf w) 1, LocalCorrespondence.WD.IsSum U' 0 (r (lf w) _ σ) ∧
        ∀ k : Fin (2 * B.b + 1), (k.val < B.b + 1 → (U' k).Unr ∧ ‖B.iC.symm ((U' k).ρ Φ 0 0) - 1‖ < 1) ∧
          (B.b + 1 ≤ k.val → (∀ g, LocalCorrespondence.LF.deg g = 0 → (U' k).ρ g 0 0 = χq (ar (lf w) g : (lf w).K)) ∧ (U' k).N = 0 ∧
            ‖B.iC.symm ((U' k).ρ Φ 0 0) + 1‖ < 1)) ∧
      ((r (lf w) _ σ).ρ Φ).charpoly.roots = (Finset.univ : Finset (Fin D.N)).val.map
        (fun j => if PlaceLiesAbove w (D.qt i n) then (U j).ρ Φ 0 0 else ((U j).ρ Φ 0 0)⁻¹)

def SelectedLineEigencharacter : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    n ≠ 0 → IsOfFinOrder χ.μ → IsForm n χ φ → EvF n χ φ f →
    ∀ i (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w (D.q i n) → ∀ (hR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w),
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (e : LocalCorrespondence.Ext (lf (D.q i n)) (lf w)) (Φ : (lf w).W) U,
      e.Over → ((ar (lf w) Φ : (lf w).Kˣ) : (lf w).K) = e.f (D.unif i n) → Blocks r Φ φ U →
    ∀ (σ : LocalCorrespondence.Irr (lf w) (2 * B.b + 1)) (χq : (lf w).K →*₀ ℂ), IsLocalComponentOrTwist i n w φ σ →
      σ.Generic → ArtinGalois.CyclicBaseChangeInputs.IsChi 1 (ar (lf w) Φ) χq → ‖B.iC.symm ((lf w).q : ℂ) - 1‖ < 1 →
      ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
        ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ o : LevelOperatorChoice W0 f cc πU,
          let Sel : Set σ.V := {v | v ∈ InvertiblePartEigenspace σ (B.b + 1) 1 (ar (lf w) Φ) χq ∧ ∃ cp cm : ℕ → ℂ,
            RootsCong B.iC ((lf w).q : ℝ) (B.b + 1) (fun j => ((j : ℝ) * (j - 1) / 2 - j * B.b)) cp 1 ∧
            RootsCong B.iC ((lf w).q : ℝ) B.b (fun j => ((j : ℝ) * (j + 1) / 2)) cm (-1) ∧
            (∀ j, 1 ≤ j → j ≤ B.b + 1 → GEv (hkJ σ (B.b + 1) χq (ArtinGalois.CyclicBaseChangeInputs.lp j (ar (lf w) Φ))) (cp j) v) ∧
            (∃ cz : ℂ, cz ≠ 0 ∧ GEv (centralBlockOperator σ (B.b + 1) (ar (lf w) Φ)) cz v ∧ ∀ j, 1 ≤ j → j ≤ B.b →
              GEv (hkJ σ (B.b + 1) χq (ArtinGalois.CyclicBaseChangeInputs.lp (B.b + 1) (ar (lf w) Φ) * ArtinGalois.CyclicBaseChangeInputs.lm (B.b + 1) j (ar (lf w) Φ)))
                (cz * cm j) v) ∧ cp 0 = 1 ∧ cm 0 = 1}
          Module.finrank ℂ (Submodule.span ℂ Sel) = 1 →
          ∀ v ∈ Sel, v ≠ 0 → ∀ cp cm : ℕ → ℂ, cp 0 = 1 → cm 0 = 1 →
            (∀ j, 1 ≤ j → j ≤ B.b + 1 → GEv (hkJ σ (B.b + 1) χq (ArtinGalois.CyclicBaseChangeInputs.lp j (ar (lf w) Φ))) (cp j) v) →
            GEv (centralBlockOperator σ (B.b + 1) (ar (lf w) Φ)) (cp (B.b + 1)) v →
            (∀ j, 1 ≤ j → j ≤ B.b →
              GEv (hkJ σ (B.b + 1) χq (ArtinGalois.CyclicBaseChangeInputs.lp (B.b + 1) (ar (lf w) Φ) * ArtinGalois.CyclicBaseChangeInputs.lm (B.b + 1) j (ar (lf w) Φ)))
                (cp (B.b + 1) * cm j) v) →
            (∀ j, j ≤ B.b + 1 → ∀ u ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (o.P ⟨w, hR⟩ j)) u = B.iC.symm (cp j) • u) ∧
            ∀ j, j ≤ B.b → ∀ u ∈ UnitPartEigenspace o D.β,
              cohomologyEndomorphism D.β (cochainMapOfHom D (o.M ⟨w, hR⟩ j)) u = B.iC.symm (cp (B.b + 1) * cm j) • u


def HeckeLineOfLocalGlobal : Prop := LocalParameterTwoBlocks → SelectedLineEigencharacter → HeckeEigenlineAtAuxPlace
end ArtinGalois.Fam
