import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.PolarisedTori
noncomputable section
namespace HilbertEigenformVarieties
section
open scoped Classical ComplexConjugate NumberField
open NumberField IsDedekindDomain Matrix
abbrev FinitePrime₅ (F : Type) [Field F] := HeightOneSpectrum (𝓞 F)
variable (F : Type) [Field F] [NumberField F]
abbrev 𝔸 := FiniteAdeleRing (𝓞 F) F
abbrev M2 := Matrix (Fin 2) (Fin 2) (𝔸 F)
abbrev G := GL (Fin 2) (𝔸 F)
variable {F}
def residueFieldSize₂ (v : FinitePrime₅ F) : ℕ := Ideal.absNorm v.asIdeal
def ValuationGe (v : FinitePrime₅ F) (k : ℤ) (x : 𝔸 F) : Prop := Valued.v (x v) ≤ WithZero.exp (-k)
def HasOrderAt₃ (v : FinitePrime₅ F) (k : ℤ) (x : 𝔸 F) : Prop := Valued.v (x v) = WithZero.exp (-k)
def Dvd (v : FinitePrime₅ F) (N : ℕ) : Prop := (N : 𝓞 F) ∈ v.asIdeal
def IntAt (v : FinitePrime₅ F) (M : M2 F) : Prop := ∀ i k, ValuationGe v 0 (M i k)
def Sup (v : FinitePrime₅ F) (g : G F) : Prop := ∀ v' ≠ v, ∀ i k, g.1 i k v' = (1 : M2 F) i k v'
def IsAdelicCongruenceAt (v : FinitePrime₅ F) (N : ℕ) (x : 𝔸 F) : Prop := Valued.v (x v) ≤ Valued.v ((N : 𝔸 F) v)
def LevelSubgroupSet (N : ℕ) : Set (G F) := {g | ∀ v, HasOrderAt₃ v 0 g.1.det ∧ ∀ i k, IsAdelicCongruenceAt v N ((g.1 - 1) i k)}
def Odd' (F : Type) [Field F] [NumberField F] : Prop := IsTotallyReal F ∧ Odd (Module.finrank ℚ F) ∧ 1 < Module.finrank ℚ F
end
section
open scoped Classical ComplexConjugate NumberField
open NumberField IsDedekindDomain Matrix
def Fr (V : ValuationSubring Qb) (q : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ x : Qb, ∃ y : Qb, (y : ℂ) = σ x ∧ (x ∈ V ↔ y ∈ V) ∧ (x ∈ V → V.valuation (y - x ^ q) < 1)
end
section
open scoped Classical ComplexConjugate NumberField
open NumberField IsDedekindDomain Matrix
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L] {N : ℕ}
abbrev ArchimedeanComplexPoint (F : Type) [Field F] := (F →+* ℝ) → ℂ
def IsInUpperHalfPlanes (z : ArchimedeanComplexPoint F) : Prop := z ∈ Set.univ.pi fun _ => {w : ℂ | 0 < w.im}
def IsTotallyPositive₂ (x : F) : Prop := Set.range (fun s : F →+* ℝ => s x) ⊆ Set.Ioi 0
def ad : GL (Fin 2) F →* G F := Matrix.GeneralLinearGroup.map (algebraMap F (𝔸 F))
def rw (δ : GL (Fin 2) F) (i : Fin 2) (z : ArchimedeanComplexPoint F) : ArchimedeanComplexPoint F := fun s => (fun k => (s (δ.1 i k) : ℂ)) ⬝ᵥ ![z s, 1]
def mo (δ : GL (Fin 2) F) (z : ArchimedeanComplexPoint F) : ArchimedeanComplexPoint F := rw δ 0 z / rw δ 1 z
def automorphyFactor₂ (δ : GL (Fin 2) F) (z : ArchimedeanComplexPoint F) (s : F →+* ℝ) : ℂ := rw δ 1 z s ^ 2 / s δ.1.det
abbrev HilbertFormFunctions (F : Type) [Field F] [NumberField F] := ArchimedeanComplexPoint F → G F → ℂ
def Bd (f : HilbertFormFunctions F) : Prop := ∃ B : ℝ, ∀ z h, IsInUpperHalfPlanes z → (∏ s, (z s).im) * ‖f z h‖ ≤ B
end
section
open scoped Classical ComplexConjugate NumberField
open NumberField IsDedekindDomain Matrix
variable {F : IntermediateField ℚ Qb} [NumberField F] (W : WeierstrassCurve F)
def ValuationLiesOverPrime (V : ValuationSubring Qb) (v : FinitePrime₅ F) : Prop := ∀ x : 𝓞 F, x ∈ v.asIdeal ↔ V.valuation ((x : F) : Qb) < 1
end
section
open scoped Classical NumberField
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]
def HeckeDoubleCoset₄ (v : FinitePrime₅ K) : Set (G K) := {g | Sup v g ∧ IntAt v g.1 ∧ HasOrderAt₃ v 1 g.1.det}
structure IsParallelWeightTwoEigenform (N : ℕ) (a : FinitePrime₅ K → ℂ) (f : HilbertFormFunctions K) : Prop where
  left : ∀ δ z h, IsTotallyPositive₂ δ.1.det → IsInUpperHalfPlanes z → f (mo δ z) (ad δ * h) = (∏ s, automorphyFactor₂ δ z s) * f z h
  right : ∀ z h u, u ∈ LevelSubgroupSet N ∨ u ∈ Subgroup.center (G K) → f z (h * u) = f z h
  hol : ∀ h, DifferentiableOn ℂ (f · h) {z | IsInUpperHalfPlanes z}
  bd : Bd f
  ne : ∃ z h, IsInUpperHalfPlanes z ∧ f z h ≠ 0
  hk : ∀ v, ¬ Dvd v N → ∀ t : Finset (G K), ↑t ⊆ HeckeDoubleCoset₄ v → (∀ g ∈ HeckeDoubleCoset₄ v, ∃! s, s ∈ t ∧ s⁻¹ * g ∈ LevelSubgroupSet 1) → ∀ z h, IsInUpperHalfPlanes z → ∑ s ∈ t, f z (h * s) = a v * f z h
end
section
open scoped Classical NumberField
open NumberField IsDedekindDomain
namespace AV
variable {F : IntermediateField ℚ Qb} {g g' : ℕ} (A : AV F g)
variable [NumberField F]
def EichlerShimuraRelation (v : FinitePrime₅ F) (t : AddMonoid.End A.Pt) : Prop := ∀ V (σ : ComplexAutomorphismsOver F) (n : ℕ), ValuationLiesOverPrime V v → Fr V (residueFieldSize₂ v) σ.toRingEquiv → ¬ Dvd v n → ∀ x, n • x = 0 → A.α σ (A.α σ x) - t (A.α σ x) + residueFieldSize₂ v • x = 0
structure BelongsToEigensystem (a : FinitePrime₅ F → ℂ) (O : Subring ℂ) (ι : O →+* AddMonoid.End A.Pt) : Prop where
  hom : ∀ x, A.Hom A (ι x)
  es : ∃ B : ℕ, ∀ v, B < residueFieldSize₂ v → ∃ b : O, (b : ℂ) = a v ∧ A.EichlerShimuraRelation v (ι b)
end AV
end
end HilbertEigenformVarieties
