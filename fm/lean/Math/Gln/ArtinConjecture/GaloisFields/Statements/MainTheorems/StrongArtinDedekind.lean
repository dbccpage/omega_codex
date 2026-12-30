import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix Pointwise
noncomputable section
namespace ArtinGalois.Top
open DworkFamily.St ArtinGalois.Aut
open LocalCorrespondence (lf)

section artin2
variable {n : ℕ}
def StrongArtin (F : Fld) [NumberField F] (d : ℕ) : Prop := ∀ (n : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ), n ≤ d →
  ArtinRep F ρ → ArtinIrr F ρ → ∃ φ : RamanujanSelberg.G F n → ℂ, RamanujanSelberg.IsCuspForm φ ∧ ArtinExact F ρ φ
end artin2


def ArtinAll : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L]
  (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ), Continuous ρ → (ArtinSatoTate.rep ρ).IsIrreducible → ρ ≠ 1 →
  ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ
def DedekindAll : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K s = g s * dedekindZeta F s
def C5all (F : Type) [Field F] [NumberField F] : Prop := ∀ (N : ℕ)
  (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin N) ℂ), Continuous ρ → 0 < N →
  (∀ W : Submodule ℂ (Fin N → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) →
  ∃ f : RamanujanSelberg.Form F, f.n = N ∧
    (∀ (v : RamanujanSelberg.Pl F) (P : Ideal (𝓞 (AlgebraicClosure F))) σ, P.IsPrime → P.under (𝓞 F) = v.asIdeal →
      (∀ s, (∀ x, s • x - x ∈ P) → ρ s = 1) → (∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) →
      RamanujanSelberg.Sat v f.φ (ρ σ).val.charpoly.roots) ∧
    ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ (Multiset.replicate N 0)
def MainHead : Prop := ArtinAll ∧ DedekindAll ∧
  (∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], C5all F) ∧
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois ℚ F] [IsGalois ℚ K],
    RamanujanSelberg.C1 F K ∧ RamanujanSelberg.BaseChangeExists F K

abbrev alg {F K : Fld} (h : F ≤ K) : Algebra F K := (IntermediateField.inclusion h).toRingHom.toAlgebra
def GalQ (F : Fld) : Prop := CharactersWithLocalConditions.GalOver ⊥ F
def HasBaseChangeAndInduction (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) : Prop :=
  letI := alg h
  (∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, IsExactBaseChange f S) ∧ ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, ExInd f S
def StrongArtinOverGaloisFields : Prop := ∀ (F : Fld) [NumberField F], GalQ F → ∀ d, StrongArtin F d
def ArtinAndDedekind : Prop := ArtinAll ∧ DedekindAll
def BaseChangeInductionGaloisFields : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), GalQ F → GalQ K → HasBaseChangeAndInduction F K h
def ExactHead : Prop := StrongArtinOverGaloisFields ∧ ArtinAndDedekind ∧ BaseChangeInductionGaloisFields

def W : Prop := ∀ (K : Fld) [NumberField K], Layer K → Inducible K
def StrongArtinOfInducible : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), Inducible F →
  (∀ d, StrongArtin F d) ∧ (Inducible K → HasBaseChangeAndInduction F K h) ∧
  letI := alg h
  (∀ f : RamanujanSelberg.Form K, Sph f.φ → f.n = 1 → ∃ S : RamanujanSelberg.RealIsobaricSum F, ExInd f S) ∧
  (∀ f : RamanujanSelberg.Form F, Sph f.φ → f.n ≤ 3 → ∃ S : RamanujanSelberg.RealIsobaricSum K, IsExactBaseChange f S)
def StrongArtinTotallyRealOrCM : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), IsTotallyReal F ∨ IsCMField F →
  (∀ d, StrongArtin F d) ∧ (Inducible K → HasBaseChangeAndInduction F K h) ∧
  letI := alg h
  (∀ f : RamanujanSelberg.Form K, Sph f.φ → f.n = 1 → ∃ S : RamanujanSelberg.RealIsobaricSum F, ExInd f S) ∧
  (∀ f : RamanujanSelberg.Form F, Sph f.φ → f.n ≤ 3 → ∃ S : RamanujanSelberg.RealIsobaricSum K, IsExactBaseChange f S)
def ArtinDedekindConclusions : Prop := ArtinAll ∧ DedekindAll ∧ ∀ (F : Fld) [NumberField F], StrongArtin F 3
def IsGaloisInvariantForm (F L : Fld) [NumberField L] (P0 : RamanujanSelberg.Form L) : Prop :=
  ∀ g ∈ Gal F, ∀ᶠ v in Filter.cofinite, ∀ (P : Ideal Zb) (v' : RamanujanSelberg.Pl L) (a : Multiset ℂ), P.IsMaximal →
    v.asIdeal = P.under (𝓞 L) → v'.asIdeal = (g • P).under (𝓞 L) → RamanujanSelberg.Sat v P0.φ a → RamanujanSelberg.Sat v' P0.φ a
def one {L : Type} [Field L] [NumberField L] {n : ℕ} (hn : 0 < n) (φ : RamanujanSelberg.G L n → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ) :
  RamanujanSelberg.RealIsobaricSum L := ⟨1, fun _ => ⟨n, hn, φ, hφ⟩, fun _ => 0⟩
def LayerConclusions : Prop := ∀ (F L : Fld) [NumberField F] [NumberField L] (h : F ≤ L), Layer L → CharactersWithLocalConditions.GalOver F L →
  Inducible F → ∀ P0 : RamanujanSelberg.Form L, Sph P0.φ → IsGaloisInvariantForm F L P0 → ∃ χ : RamanujanSelberg.Form L, χ.n = 1 ∧ Sph χ.φ ∧ IsGaloisInvariantForm F L χ ∧
    ∃ (hψ : RamanujanSelberg.IsCuspForm fun g => P0.φ g * χ.φ (RamanujanSelberg.blockScalarDiagonal 1 (Matrix.GeneralLinearGroup.det g))) (f : RamanujanSelberg.Form F),
      letI := alg h
      IsExactBaseChange f (one P0.pos _ hψ)

def HasLFactorsOf {n : ℕ} (ρ : AbsGaloisRat → GL (Fin n) ℂ) (φ : RamanujanSelberg.G ℚ n → ℂ) : Prop := Sph φ ∧ ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (v : RamanujanSelberg.Pl ℚ) (σ : LocalCorrespondence.Irr (lf v) n)
    (i : Qb →+* (lf v).Kb), Loc v φ σ → (∀ q : ℚ, i (algebraMap ℚ Qb q) = algebraMap (lf v).K _ (algebraMap ℚ (lf v).K q)) →
    ∀ V : LocalCorrespondence.WD (lf v) n, V.N = 0 → (∀ (w : (lf v).W) (g : AbsGaloisRat), (∀ x, i (g x) = w.1.1 (i x)) → V.ρ w = (ρ g).val) →
    ∀ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 → ∀ s, (r _ _ σ).WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ s
def StrongArtinOverRat : Prop := ∀ (n : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ), ArtinRep ⊥ ρ → ArtinIrr ⊥ ρ →
  ∃ φ : RamanujanSelberg.G ℚ n → ℂ, RamanujanSelberg.IsCuspForm φ ∧ HasLFactorsOf ρ φ
def RationalStrongArtinConclusions : Prop := W ∧ StrongArtinOverRat

def RatInducible : Prop := ∀ (K : Fld) [NumberField K], K = ⊥ → Inducible K
def GaloisOverRatIsLayer : Prop := ∀ (F : Fld), FiniteDimensional ℚ F → GalQ F → Layer F
def TrivialCharIsParameter : Prop := ∀ (F : Fld) [NumberField F], ∃ φ : RamanujanSelberg.G F 1 → ℂ, RamanujanSelberg.IsCuspForm φ ∧ ArtinExact F (fun _ => 1) φ
def ExactBaseChangeRefl : Prop := ∀ (F : Fld) [NumberField F] (f : RamanujanSelberg.Form F), Sph f.φ →
  letI := alg (le_refl F); IsExactBaseChange f (one f.pos f.φ f.cusp)
def ExactInductionRefl : Prop := ∀ (F : Fld) [NumberField F] (f : RamanujanSelberg.Form F), Sph f.φ →
  letI := alg (le_refl F); ExInd f (one f.pos f.φ f.cusp)
def GaussianQuadraticCharIsParameter : Prop := ∀ (F : Fld) [NumberField F], F = ⊥ → ∀ z : Qb, z ^ 2 = -1 →
  ∃ φ : RamanujanSelberg.G F 1 → ℂ, RamanujanSelberg.IsCuspForm φ ∧ ArtinExact F (fun g => if g z = z then 1 else -1) φ
def HeckeCharBaseChangeExactImagQuadratic : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), F = ⊥ → Module.finrank ℚ K = 2 →
  ¬ IsTotallyReal K → ∀ f : RamanujanSelberg.Form F, Sph f.φ → f.n = 1 → letI := alg h; ∃ S : RamanujanSelberg.RealIsobaricSum K, IsExactBaseChange f S
def TrivialCharInductionExactImagQuadratic : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), F = ⊥ → Module.finrank ℚ K = 2 →
  ¬ IsTotallyReal K → ∀ f : RamanujanSelberg.Form K, Sph f.φ → f.n = 1 → (∀ g, f.φ g = 1) → letI := alg h; ∃ S : RamanujanSelberg.RealIsobaricSum F, ExInd f S
end ArtinGalois.Top
