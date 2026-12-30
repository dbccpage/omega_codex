import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.AdditiveCharacterFrame
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] (F : AdditiveCharacterFrame ka K Om) {k : ℕ} (x : P ka K)
abbrev ResidueVectorForm (Om : Type) (x : P ka K) (k : ℕ) := Fam ka K (k + 1) → (Fin (k + 1) → Lo.κ x.1) → Om
def red (a : K) : Lo.κ x.1 := if h : a ∈ x.1 then IsLocalRing.residue x.1 ⟨a, h⟩ else 0
def residueAdditiveCharacter (a : Lo.κ x.1) : Om := F.ps x (FunctionFieldLFunctionRoots.resLift x a / F.pi x)
def lc (φ : ResidueVectorForm Om x k) (g : Fam ka K (k + 1)) : GL (Fin (k + 1)) K → (Fin (k + 1) → Lo.κ x.1) → Om := fun h => φ (g * Pi.mulSingle x h)
def FT (s : ℤˣ) (φ : ResidueVectorForm Om x k) : ResidueVectorForm Om x k := fun g y => ∑ᶠ ξ, residueAdditiveCharacter F x (((s : ℤ) : Lo.κ x.1) * (y ⬝ᵥ ξ)) * φ g ξ
def ResidueVectorTransform (φ : ResidueVectorForm Om x k) : ResidueVectorForm Om x k := fun g => if h : ∃ J, Lo.IsResidueFunctionTransform x.1 (F.pi x) (lc x φ g) J then h.choose 1 else 0
def ResidueVectorHeckeSum (n : ℕ) (f : ResidueVectorForm Om x k) : ResidueVectorForm Om x k := fun g y => ∑ᶠ (c : GL (Fin (k + 1)) K ⧸ Kx _ x) (_ : Lo.Len x.1 (F.pi x) (Quotient.out c) n),
  lc x f g (Quotient.out c) (vecMul y ((Quotient.out c).val.map (red x)))
def ResidueFormHeckeOperator (n : ℕ) (φ : ResidueVectorForm Om x k) : ResidueVectorForm Om x k := fun g ξ => ∑ᶠ (c : GL (Fin (k + 1)) K ⧸ Kx _ x) (_ : Lo.Len x.1 (F.pi x) (Quotient.out c)⁻¹ n),
  lc x φ g (Quotient.out c) (mulVec ((Quotient.out c)⁻¹.val.map (red x)) ξ)
def OperatorProductCoeff {Y : Type} [AddCommGroup Y] [Module Om Y] (R : ℕ → Y → Y) : List Om → ℕ → Y → Y
  | [], n, f => if n = 0 then f else 0
  | y :: l, n, f => ∑ i ∈ Finset.range (n + 1), y ^ i • R i (OperatorProductCoeff R l (n - i) f)
def IsLowerResidueVectorForm (A : Sat ka K Om) (η : Om) (φ : ResidueVectorForm Om x k) : Prop := (∀ g, Lo.IsLowerResidueFunction x.1 (lc x φ g)) ∧ ∀ ξ, Dat F {F.v, x} A η fun g => φ g ξ
def IsUpperResidueVectorForm (A : Sat ka K Om) (η : Om) (φ : ResidueVectorForm Om x k) : Prop := (∀ g, Lo.IsUpperResidueFunction x.1 (lc x φ g)) ∧ ∀ ξ, Dat F {F.v, x} A η fun g => φ g ξ
def CaseA (k : ℕ) (A : Sat ka K Om) (η : Om) : Prop := ∀ φ : Fam ka K (k + 1) → Om, Dat F {F.v, x} A η φ → (∀ g, ∀ h ∈ Kx _ x, φ (g * Pi.mulSingle x h) = φ g) → φ = 0
def lvl : B.HDiv ka K := Finsupp.single F.v 2 + Finsupp.single x 1
def EulerPolynomialCoeff (B : Multiset Om) (n : ℤ) : Om := if 0 ≤ n then ((B.map fun b => 1 - Polynomial.C b * Polynomial.X).prod).coeff n.toNat else 0
def wh (φ : Fam ka K (k + 1) → Om) : Fam ka K (k + 1) → Om := if h : ∃ W, IsWhittakerFunction₂ F.om F.ψ⁻¹ φ W then h.choose else 0
def DegreePairing (s : GL (Fin (k + 2)) K) (Wh : Fam ka K (k + 2) → Om) (κ : Fam ka K (k + 1) → Om) (φ : ResidueVectorForm Om x k) (d : ℤ) : Om :=
  DegreeClassIntegral (lvl F x) d fun h => ∑ᶠ ξ : Fin (k + 1) → Lo.κ x.1, WhittakerCosetSum s Wh κ (Pi.mulSingle x (col fun i => FunctionFieldLFunctionRoots.resLift x (ξ i) / F.pi x)) h * φ h ξ
def FiniteSpacesSmallRoots := ForAllCharacterFrames fun _ _ Om _ _ _ _ F k => Nat.Coprime F.v.deg (k + 1) → ∀ x ∉ F.T, F.D x = 0 → ∀ A η, CaseA F x k A η → Module.Finite Om (Submodule.span Om {φ : ResidueVectorForm Om x k | IsLowerResidueVectorForm F x A η φ}) ∧
  (∀ φ : ResidueVectorForm Om x k, IsLowerResidueVectorForm F x A η φ → IsUpperResidueVectorForm F x A η (ResidueVectorTransform F x φ) ∧ (ResidueVectorTransform F x φ = 0 → φ = 0) ∧ (∀ s, IsUpperResidueVectorForm F x A η (FT F x s φ)) ∧ ∀ n, IsLowerResidueVectorForm F x A η (ResidueFormHeckeOperator F x n φ)) ∧
  (∀ f : ResidueVectorForm Om x k, IsUpperResidueVectorForm F x A η f → (∀ s, IsLowerResidueVectorForm F x A η (FT F x s f)) ∧ ∀ n, IsUpperResidueVectorForm F x A η (ResidueVectorHeckeSum F x n f) ∧ ∀ n', ResidueVectorHeckeSum F x n (ResidueVectorHeckeSum F x n' f) = ResidueVectorHeckeSum F x n' (ResidueVectorHeckeSum F x n f)) ∧
  ∃ (Bp Bm : Multiset Om) (n₀ : ℕ), (∀ io : Om →+* ℂ, ∀ b ∈ Bp + Bm, ‖io b‖ < ‖io F.sq‖ ^ ((k + 1) * x.deg)) ∧ ∀ n, n₀ ≤ n →
    (∀ f : ResidueVectorForm Om x k, IsUpperResidueVectorForm F x A η f → ∑ i ∈ Finset.range (n + 1), EulerPolynomialCoeff Bp i • ResidueVectorHeckeSum F x (n - i) f = 0) ∧ ∀ φ : ResidueVectorForm Om x k, IsLowerResidueVectorForm F x A η φ → ∑ i ∈ Finset.range (n + 1), EulerPolynomialCoeff Bm i • ResidueFormHeckeOperator F x (n - i) φ = 0
def GodementJacquetCoefficient := ForAllCharacterFrames fun ka K Om _ _ _ _ F₀ k => ∃ ε₀ : Om, ε₀ ≠ 0 ∧ ∀ ch, let F : AdditiveCharacterFrame ka K Om := { F₀ with ch := ch }
  let ε : Om := ε₀ * (ch (FunctionFieldLFunctionRoots.piE F.pi ((k + 1) • F.D + Finsupp.single F.v (k + 2 : ℤ))) : Om); F.IsAdmissibleAdditiveCharacterFrame →
  (∀ A η (φ : Fam ka K (k + 1) → Om), φ ≠ 0 → Dat F {F.v} A η φ → LFunctionFunctionalEquation F k F.v F.T A (chS F.pi F.ch) η ε 1 1) ∧
  ∀ x ∉ F.T, F.D x = 0 → ∀ A η B B', CaseA F x k A η → (A.mul (chS F.pi F.ch)).IsPartialLFunction₄ (pl (insert x F.T)) B 0 → (A.mul (chS F.pi F.ch)).inv.IsPartialLFunction₄ (pl (insert x F.T)) B' 0 →
    ∀ c ∈ chS F.pi F.ch x, ∀ φ : ResidueVectorForm Om x k, IsLowerResidueVectorForm F x A η φ → ∀ e : ℤ, ∑ᶠ n : ℕ, (EulerPolynomialCoeff B (e - n * x.deg) * (c / F.sq ^ (k * x.deg)) ^ n) • ResidueVectorHeckeSum F x n (FT F x 1 φ) =
      ∑ᶠ n : ℕ, (let i : ℤ := (k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg + x.deg - n * x.deg - e
        ε * η * EulerPolynomialCoeff B' i / F.sq ^ (2 * i) * c * F.sq ^ ((k + 2) * x.deg) * (c * F.sq ^ ((k + 2) * x.deg))⁻¹ ^ n) • ResidueVectorTransform F x (ResidueFormHeckeOperator F x n fun g ξ => φ g (-ξ))
def WhittakerUnfolding := ForAllCharacterFrames fun ka K Om _ _ _ _ F k => ∀ w (Wh : Fam ka K (k + 2) → Om) (s : ℤˣ), HasRankAndHeckeDeterminant F (k + 2) w → Sph F w Wh → ∃ (t t' g₀ : Fam ka K (k + 1)) (κ κ' : Fam ka K (k + 1) → Om) (d₀ : ℤ),
  Kap F t κ ∧ Kap F t' κ' ∧ IsAdelicFamily g₀ ∧ ∀ x ∉ F.T, F.D x = 0 → g₀ x = 1 ∧ ∃ c₁ : Om, c₁ ≠ 0 ∧ ∀ A η B B' (φ : ResidueVectorForm Om x k) (d : ℤ), (∀ ξ, Dat F {F.v, x} A η fun g => φ g ξ) →
    (∀ g (h : GL (Fin (k + 1)) x.1) ξ, lc x φ g (GeneralLinearGroup.map x.1.subtype h) ξ = φ g ((h.val.map (IsLocalRing.residue x.1)).mulVec ξ)) →
    (A.mul w).IsPartialLFunction₄ (pl (insert x F.T)) B 0 → (A.mul w).inv.IsPartialLFunction₄ (pl (insert x F.T)) B' 0 → let a : ℤ := (k + 2) * ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)
    F.sq ^ (d - d₀) * DegreePairing F x 1 Wh κ φ d = c₁ * ∑ᶠ n : ℕ, EulerPolynomialCoeff B (d - d₀ - n * x.deg) *
      wh F (fun g => OperatorProductCoeff (ResidueVectorHeckeSum F x) ((w x).map (· / F.sq ^ (k * x.deg))).toList n (FT F x 1 φ) g (Pi.single (Fin.last k) 1)) g₀ ∧
    ((∀ g ξ, ξ ≠ 0 → φ g ξ = 0) → F.sq ^ (d₀ + a - d) * DegreePairing F x (cy (k + 2) K) Wh κ' φ d = c₁ * η ^ (k + 2) * ∑ᶠ n : ℕ, EulerPolynomialCoeff B' (d₀ + a - d - n * x.deg) *
      wh F (fun g => OperatorProductCoeff (ResidueFormHeckeOperator F x) ((w x).map (fun y => (y * F.sq ^ (k * x.deg))⁻¹)).toList n φ g 0) g₀) ∧
    ((∀ g, φ g 0 = 0) → F.sq ^ (d₀ + a + (k + 2) * x.deg - d) * DegreePairing F x (cy (k + 2) K) Wh κ' φ d = c₁ * η ^ (k + 2) * (w x).prod * ∑ᶠ n : ℕ, EulerPolynomialCoeff B' (d₀ + a + (k + 2) * x.deg - d - n * x.deg) *
      wh F (fun g => OperatorProductCoeff (ResidueFormHeckeOperator F x) ((w x).map (fun y => (y * F.sq ^ (k * x.deg))⁻¹)).toList n (FT F x (-1) (ResidueVectorTransform F x φ)) (g * Pi.mulSingle x (Lo.pw (F.pi x) 1)) (Pi.single 0 ((s : ℤ) : Lo.κ x.1))) g₀)
def W8 := ForAllCharacterFrames fun _ _ Om _ _ _ _ F k => ∀ x ∉ F.T, ∀ D : ResidueVectorForm Om x k, (∀ ξ, IsCuspFormWithoutCentralCharacter (lvl F x) fun g => D g ξ) → (∀ g, Lo.IsLowerResidueFunction x.1 (lc x D g)) →
  (∀ g h ξ, Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) h → D (g * Pi.mulSingle F.v h) ξ = F.ps F.v (Lo.sd h / F.pi F.v + (h.val - 1) (Fin.last k) 0 / F.pi F.v ^ 2) * D g ξ) →
  (∀ A η φ d, IsLowerResidueVectorForm F x A η φ → DegreeClassIntegral (lvl F x) d (fun h => ∑ᶠ ξ, D h ξ * φ h ξ) = 0) → ∀ g, IsAdelicFamily g → D g = 0
end PadicSections.G.FunctionFieldLanglands.Cv
