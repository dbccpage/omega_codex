import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

structure AD (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] where
  p : ℕ
  v : Valuation (PadicAlgCl l) NNReal
  g : ℤ
  K0 : B.HDiv ka K
  om : (B.HPlace ka K → K) →ₗ[ka] ka
  ψ : AddChar ka (PadicAlgCl l)
  pi : B.HPlace ka K → Kˣ
  x0 : B.HPlace ka K
  la : B.HDiv ka K → PadicAlgCl l

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def AD.IsAdmissibleWhittakerData (d : AD l ka K) : Prop :=
  d.p.Prime ∧ l ≠ d.p ∧ d.v (d.p : PadicAlgCl l) < 1 ∧ Finite ka ∧ CharP ka d.p ∧
    B.IsFunField ka K ∧ WeilDifferentialData ka K d.g d.K0 d.om ∧ d.ψ ≠ 1 ∧ (∀ V, B.IsUnif V (d.pi V : K)) ∧
    d.x0.deg = 1 ∧ IsHeckeMultiplicative d.la ∧ HeckeTwistFunctionalEquation d.g d.K0 d.om d.ψ d.pi d.x0 d.la ∧ DivisorPlaceFiniteness ka K ∧ FunctionFieldBasicProperties ka K

variable (ka) in
def dvF (a : K) : B.HDiv ka K :=
  if h : ∃ D : B.HDiv ka K, B.IsDivOf ka K a D then h.choose else 0

def ideleComponentFamily (x : Ide ka K) : B.HPlace ka K → K := fun V => ((x : B.HPlace ka K → Kˣ) V : K)

def WhittakerSum (d : AD l ka K) (D : B.HDiv ka K) (ξ : B.HPlace ka K → K) : PadicAlgCl l :=
  (Nat.card ka : PadicAlgCl l) ^ (-(2 * d.g - 2 - D.deg)) *
    ∑ᶠ (a : K) (_ : a ∈ B.LSp (d.K0 - D) ∧ a ≠ 0), d.la (dvF ka a + d.K0 - D) * d.ψ (d.om (a • ξ))

def ballTriangularMatrix (d : AD l ka K) (D : B.HDiv ka K) (ξ : B.HPlace ka K → K) (V : B.HPlace ka K) :
    Matrix (Fin 2) (Fin 2) K :=
  !![(d.pi V : K) ^ (-(D V)), ξ V; 0, 1]

def ballTriangularMatrixInv (d : AD l ka K) (D : B.HDiv ka K) (ξ : B.HPlace ka K → K) (V : B.HPlace ka K) :
    Matrix (Fin 2) (Fin 2) K :=
  !![(d.pi V : K) ^ (D V), -((d.pi V : K) ^ (D V) * ξ V); 0, 1]

def IsIntegralUnitDetAtPlace (V : B.HPlace ka K) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  (∀ i j, M i j ∈ V.1) ∧ V.1.valuation M.det = 1

def Rel (d : AD l ka K) (ga : Matrix (Fin 2) (Fin 2) K) (D : B.HDiv ka K)
    (ξ : B.HPlace ka K → K) (D' : B.HDiv ka K) (ξ' : B.HPlace ka K → K) : Prop :=
  ∀ V : B.HPlace ka K, ∃ c : Kˣ, IsIntegralUnitDetAtPlace V ((c : K) • (ballTriangularMatrixInv d D' ξ' V * ga * ballTriangularMatrix d D ξ V))

def swapMatrix₅ : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]

def IsRep (D : B.HDiv ka K) (R : Finset (B.HPlace ka K → K)) : Prop :=
  (∀ ξ ∈ R, ξ ∈ PadicSections.K.RepartitionSpace ka K) ∧ ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K,
    ∃! ρ, ρ ∈ R ∧ ∃ f : K, ξ - ρ - PadicSections.K.PrincipalRepartition ka f ∈ PadicSections.K.RrA D

def A0P (d : AD l ka K) : Prop :=
  ∀ (ga : Matrix (Fin 2) (Fin 2) K) (D D' : B.HDiv ka K) (ξ ξ' : B.HPlace ka K → K),
    ga.det ≠ 0 → ga 1 0 = 0 → ξ ∈ PadicSections.K.RepartitionSpace ka K → ξ' ∈ PadicSections.K.RepartitionSpace ka K →
      Rel d ga D ξ D' ξ' → WhittakerSum d D ξ = WhittakerSum d D' ξ'

def WeylRelatesIdeleBalls (d : AD l ka K) : Prop :=
  (∀ (D Dx : B.HDiv ka K) (x : Ide ka K), IsIdDiv x Dx → 0 ≤ -Dx - D →
      Rel d swapMatrix₅ D (ideleComponentFamily x) (Dx - (-Dx - D)) (ideleComponentFamily x⁻¹)) ∧
    ∀ (D : B.HDiv ka K), ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, ∃ (x : Ide ka K) (Dx : B.HDiv ka K),
      IsIdDiv x Dx ∧ 0 ≤ -Dx - D ∧ ξ - ideleComponentFamily x ∈ PadicSections.K.RrA D

def WeylInvariantOnSquarefreeBalls (d : AD l ka K) : Prop :=
  ∀ (D Dx : B.HDiv ka K) (x : Ide ka K), IsIdDiv x Dx → 0 ≤ -Dx - D →
    (∀ V, (-Dx - D) V ≤ 1) → (-Dx - D) d.x0 = 0 →
      WhittakerSum d D (ideleComponentFamily x) = WhittakerSum d (Dx - (-Dx - D)) (ideleComponentFamily x⁻¹)

def SvP (d : AD l ka K) : Prop :=
  ∀ (Si : Finset (B.HPlace ka K)) (uv : B.HPlace ka K → K) (k : ℤ) (D : B.HDiv ka K),
    (∀ V ∈ Si, D V = 0) → ∃ u : K, u ≠ 0 ∧
      (∀ V ∈ Si, V.1.valuation (u - uv V) ≤ V.1.valuation (d.pi V : K) ^ k) ∧
      ∀ V, V ∉ Si → V.1.valuation u ≤ V.1.valuation (d.pi V : K) ^ (-(D V) - 1) ∧
        V.1.valuation (d.pi V : K) ^ (-(D V) + 1) ≤ V.1.valuation u

def WhittakerSumInvariant (d : AD l ka K) : Prop :=
  ∀ (ga : Matrix (Fin 2) (Fin 2) K) (D D' : B.HDiv ka K) (ξ ξ' : B.HPlace ka K → K),
    ga.det ≠ 0 → ξ ∈ PadicSections.K.RepartitionSpace ka K → ξ' ∈ PadicSections.K.RepartitionSpace ka K →
      Rel d ga D ξ D' ξ' → WhittakerSum d D ξ = WhittakerSum d D' ξ'

def PhFin (d : AD l ka K) : Prop :=
  ∃ S : Finset (PadicAlgCl l), ∀ (D : B.HDiv ka K), ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, WhittakerSum d D ξ ∈ S

def WhittakerInversionFormula (d : AD l ka K) : Prop :=
  ∀ E : B.HDiv ka K, 0 ≤ E → 2 * d.g - 2 < E.deg →
    (∃ R, IsRep (d.K0 - E) R) ∧ ∀ R, IsRep (d.K0 - E) R →
      (∑ ξ ∈ R, WhittakerSum d (d.K0 - E) ξ = 0) ∧
      ∀ σ ∈ B.LSp E, σ ≠ 0 → d.la (dvF ka σ + E) =
        (Nat.card ka : PadicAlgCl l) ^ (d.g - 1) *
          ∑ ξ ∈ R, WhittakerSum d (d.K0 - E) ξ * d.ψ (-(d.om (σ • ξ)))

def AlmostAllUnitCoeffConclusion (d : AD l ka K) : Prop :=
  (d.v (d.la (Finsupp.single d.x0 1)) = 1 →
      {x : B.HPlace ka K | d.v (d.la (Finsupp.single x 1)) ≠ 1}.Finite) ∧
    ∃ x : B.HPlace ka K, d.v (d.la (Finsupp.single x 1)) ≠ 1

def A0L : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), d.IsAdmissibleWhittakerData → A0P d
def WeylRelationForWhittakerData : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), d.IsAdmissibleWhittakerData → WeylRelatesIdeleBalls d
def AllWeylInvariantOnSquarefreeBalls : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), d.IsAdmissibleWhittakerData → WeylInvariantOnSquarefreeBalls d
def SvL : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), d.IsAdmissibleWhittakerData → SvP d
def A2L : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), d.IsAdmissibleWhittakerData → A0P d → WeylRelatesIdeleBalls d → WeylInvariantOnSquarefreeBalls d → SvP d → WhittakerSumInvariant d
def A3L : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), d.IsAdmissibleWhittakerData → WhittakerSumInvariant d → PhFin d
def A4L : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), d.IsAdmissibleWhittakerData → WhittakerInversionFormula d
def A5L : Prop := DiffSum → DiffChar → DiffLin →
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), d.IsAdmissibleWhittakerData → PhFin d → WhittakerInversionFormula d → AlmostAllUnitCoeffConclusion d

theorem aOut_of (hF : FunctionFieldDivisorFiniteness) (hB : Base) (h0 : A0L) (h1a : WeylRelationForWhittakerData) (h1b : AllWeylInvariantOnSquarefreeBalls) (hS : SvL)
    (h2 : A2L) (h3 : A3L) (h4 : A4L) (h5 : A5L) (hd1 : DiffSum) (hd2 : DiffChar)
    (hd3 : DiffLin) : OrdinaryAtAlmostAllPlaces := by
  intro l p _ hp hlp v hv ka K _ _ _ _ _ hK g K0 om hW ψ hψ pi hpi x0 hx0 la hla hfe
  let d : AD l ka K := ⟨p, v, g, K0, om, ψ, pi, x0, la⟩
  have hok : d.IsAdmissibleWhittakerData := ⟨hp, hlp, hv, inferInstance, inferInstance, hK, hW, hψ, hpi, hx0, hla, hfe,
    hF ka K hK, hB ka K hK⟩
  have hI := h2 l ka K d hok (h0 l ka K d hok) (h1a l ka K d hok) (h1b l ka K d hok)
    (hS l ka K d hok)
  exact h5 hd1 hd2 hd3 l ka K d hok (h3 l ka K d hok hI) (h4 l ka K d hok)

end FunctionFieldLFunctionRoots
end G
end PadicSections
