import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.RationalEulerStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B}

def Cx.HypTr {H : Type} (C : Cx D c H) : Prop :=
  ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → (B.p : 𝓞 D.K) ∉ w.asIdeal → (∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v ∧ D.nn ≤ v.asIdeal) →
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (θ : Fin D.N → (lf w).W → ℂ) (Φ : (lf w).W) (m : Fin D.N → ℤ),
    (∀ j u, LocalCorrespondence.LF.deg u = 0 → B.iC.symm (θ j u) ∈ Oof B c.Ep) → LocalCorrespondence.LF.deg Φ = -1 → StrictAnti m →
    ∃ (h : H) (κ : Ql B.p), κ ≠ 0 ∧ κ ∈ c.Ep ∧ ∀ (n : ℕ) (χ : Arith D) φ (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsOfFinOrder χ.μ → IsForm n χ φ →
      EvF n χ φ f → ∀ V (U : Fin D.N → LocalCorrespondence.WD (lf w) 1), ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → LocalCorrespondence.WD.IsSum U 0 V →
      (∀ j u, LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = θ j u) →
      C.TrOn (f.comp (prT D c n)) h (κ * (C.hdim (f.comp (prT D c n)) D.β : Ql B.p) *
        ∑ s : Equiv.Perm (Fin D.N) with (∀ j u, LocalCorrespondence.LF.deg u = 0 → θ (s j) u = θ j u),
          ∏ j, B.iC.symm ((U (s j)).ρ Φ 0 0) ^ m j)
def CanHypTr [CanP] : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c), D.SatisfiesStandingConditions → Canon 𝔊 →
  ∃ (H : Type) (C : Cx D c H), 𝔊 = C.loci ∧ C.FamilyComplexHypotheses ∧ C.OperatorEigenvalueHypotheses ∧ C.HypTr
def TwistedEulerOfTraceFormula : Prop := ∀ [CanP], Up → CanHypTr → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → TwistedEulerPolynomialRational
end ArtinGalois.Fam
