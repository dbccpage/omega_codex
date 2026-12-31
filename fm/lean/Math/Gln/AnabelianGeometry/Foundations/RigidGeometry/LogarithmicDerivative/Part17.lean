import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def LogDerivativeFirstClause : Prop := L1 → L3 → N3 → R1 → ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S') α w (η : Fin 2 → PolarIndex r' → S.K), T.ComparesIdealsNearOne W α w →
  (∀ i γ, η i γ = -po (W.C.co (W.C.h (T.g W i.castSucc))) γ * S.C.de (T.p i.castSucc).1 * Ring.inverse (2 * (T.p i.castSucc).2)) →
  ∀ γ, η 0 γ = η 1 γ + S.C.de (W.la w γ)
def LogDerivativeSecondClause : Prop := L1 → L3 → N3 → R1 → ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S') α w (η : Fin 2 → PolarIndex r' → S.K), T.ComparesIdealsNearOne W α w →
  (∀ i γ, η i γ = -po (W.C.co (W.C.h (T.g W i.castSucc))) γ * S.C.de (T.p i.castSucc).1 * Ring.inverse (2 * (T.p i.castSucc).2)) →
  ∀ γ, η 1 γ ∈ S.C.B
def LogDerivativeThirdClause : Prop := L1 → L3 → N3 → R1 → ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S') α w (η : Fin 2 → PolarIndex r' → S.K), T.ComparesIdealsNearOne W α w →
  (∀ i γ, η i γ = -po (W.C.co (W.C.h (T.g W i.castSucc))) γ * S.C.de (T.p i.castSucc).1 * Ring.inverse (2 * (T.p i.castSucc).2)) →
  ∀ γ, ∀ x ∈ S.C.A, S.C.re (x * η 0 γ) = 0
def LogDerivativeFourthClause : Prop := L1 → L3 → N3 → R1 → ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S') α w (η : Fin 2 → PolarIndex r' → S.K), T.ComparesIdealsNearOne W α w →
  (∀ i γ, η i γ = -po (W.C.co (W.C.h (T.g W i.castSucc))) γ * S.C.de (T.p i.castSucc).1 * Ring.inverse (2 * (T.p i.castSucc).2)) →
  ∀ γ, ∀ j z, ‖z‖ < 1 → po (S'.C.co (S'.V.L (T.ep j z))) γ = S.C.pi (η 1 γ) j z
theorem logDerivative_of_clauses (ha : LogDerivativeFirstClause) (hb : LogDerivativeSecondClause) (hc : LogDerivativeThirdClause) (hd : LogDerivativeFourthClause) (h1 : L1) (h3 : L3) (n3 : N3) (r1 : R1) : O2 := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W α w η hA hη γ
  exact ⟨ha h1 h3 n3 r1 l f r r' k ρ R Ω κ P b a ε E S S' T W α w η hA hη γ, hb h1 h3 n3 r1 l f r r' k ρ R Ω κ P b a ε E S S' T W α w η hA hη γ,
    hc h1 h3 n3 r1 l f r r' k ρ R Ω κ P b a ε E S S' T W α w η hA hη γ, hd h1 h3 n3 r1 l f r r' k ρ R Ω κ P b a ε E S S' T W α w η hA hη γ⟩
end PadicSections.G.LocalCurveModels
