import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGalois.PrincipalSeriesJacquet
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
section gen
variable {x : LocalCorrespondence.LF} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) x.K) V)
def UnipotentCoinvariantKernel (i : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk n i → x.K) (a : V), c = π (RamanujanSelberg.uni u) a - a}
abbrev JacquetModuleOfRep (i : ℕ) : Type := V ⧸ UnipotentCoinvariantKernel π i
def JacquetEigenspaceOfRep (i : ℕ) (χ : x.K →*₀ ℂ) : Submodule ℂ (JacquetModuleOfRep π i) := Submodule.span ℂ
  {y | ∃ a : V, Submodule.Quotient.mk a = y ∧
    ∀ l ∈ IntegralLeviSubgroup (x := x) (n := n) i, (Submodule.Quotient.mk (π l a) : JacquetModuleOfRep π i) = χ (secondBlockDet i l) • Submodule.Quotient.mk a}
def hkG (i : ℕ) (χ : x.K →*₀ ℂ) (l : GL (Fin n) x.K) (a : V) : JacquetModuleOfRep π i :=
  ∑ᶠ h ∈ MulAction.orbit (IntegralLeviSubgroup (x := x) (n := n) i) (l : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i),
    (χ (secondBlockDet i (Quotient.out h)))⁻¹ • (Submodule.Quotient.mk (π (Quotient.out h) a) : JacquetModuleOfRep π i)
def heckeOnJacquetQuotientRep (i : ℕ) (χ : x.K →*₀ ℂ) (l : GL (Fin n) x.K) (y : JacquetModuleOfRep π i) : JacquetModuleOfRep π i := hkG π i χ l (Quotient.out y)
def JacquetGenEigenspaceOfRep (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) (i : ℕ) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) :
    Submodule ℂ (JacquetModuleOfRep π i) := Submodule.span ℂ {y | y ∈ JacquetEigenspaceOfRep π i χ ∧
  (∀ j, 1 ≤ j → j ≤ i → GEv (heckeOnJacquetQuotientRep π i χ (lp j ϖ)) (chP (n := n) ϖ i A j) y) ∧
  (∀ j, 1 ≤ j → j ≤ n - i → GEv (heckeOnJacquetQuotientRep π i χ (lm i j ϖ)) (chM ϖ i B j) y)}
end gen
section res
variable {x : LocalCorrespondence.LF} {n : ℕ}
def restrictedRightTranslation (W : Submodule ℂ (GL (Fin n) x.K → ℂ)) (h : Stab W) : Representation ℂ (GL (Fin n) x.K) W where
  toFun g := (rr g).restrict fun f hf => h g f hf
  map_one' := LinearMap.ext fun f => Subtype.ext (by simp)
  map_mul' g g' := LinearMap.ext fun f => Subtype.ext (by simp)
end res
def PrincipalSeriesStable : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (C : Fin n → (x.Kˣ →* ℂˣ)), Stab (PS C)
def PrincipalSeriesFiniteLength : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (C : Fin n → (x.Kˣ →* ℂˣ)), ∃ (m : ℕ) (τ : Fin m → LocalCorrespondence.Irr x n), Comp C m τ
def PrincipalSeriesEigenspaceDim : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (C : Fin n → (x.Kˣ →* ℂˣ)) (h : Stab (PS C)) (i c : ℕ) (ϖ : x.Kˣ)
  (χ : x.K →*₀ ℂ), i ≤ n → 1 ≤ c → IsChi c ϖ χ → ∀ (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ), IsPair χ i A B →
    Module.finrank ℂ (JacquetGenEigenspaceOfRep (restrictedRightTranslation (PS C) h) ϖ χ i A B) = ShuffleCount C A B
def GenEigenspaceDimAdditive : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (C : Fin n → (x.Kˣ →* ℂˣ)) (m : ℕ) (τ : Fin m → LocalCorrespondence.Irr x n), Comp C m τ →
  ∀ (h : Stab (PS C)) (i c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ), i ≤ n → 1 ≤ c → IsChi c ϖ χ →
    ∀ (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ), IsPair χ i A B →
      FiniteDimensional ℂ (JacquetGenEigenspaceOfRep (restrictedRightTranslation (PS C) h) ϖ χ i A B) →
        ∑ k, Module.finrank ℂ (JacquetGenEigenspace (τ k) ϖ χ i A B) = Module.finrank ℂ (JacquetGenEigenspaceOfRep (restrictedRightTranslation (PS C) h) ϖ χ i A B)
def PrincipalSeriesEigenspaceFinite : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (C : Fin n → (x.Kˣ →* ℂˣ)) (h : Stab (PS C)) (i c : ℕ) (ϖ : x.Kˣ)
  (χ : x.K →*₀ ℂ), i ≤ n → 1 ≤ c → IsChi c ϖ χ → ∀ (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ),
    FiniteDimensional ℂ (JacquetGenEigenspaceOfRep (restrictedRightTranslation (PS C) h) ϖ χ i A B)
def CompositionCountOfFiniteLength : Prop := PrincipalSeriesStable → PrincipalSeriesFiniteLength → PrincipalSeriesEigenspaceDim → GenEigenspaceDimAdditive → PrincipalSeriesEigenspaceFinite → PrincipalSeriesCompositionCount
end ArtinGalois.PrincipalSeriesJacquet
