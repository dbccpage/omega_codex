import Gln.GaussianModel.Corollaries.Claims
import Gln.GaussianModel.FiniteCovers.Statement.ClassicalModularForms
import Gln.GaussianModel.Foundations.Statement.HeckeRiemannHypothesis

open NumberField IsDedekindDomain Filter Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed CuspFormAnyRank)
open FiniteCoverTheory.Statement (satake HasExponents IsMaassEigenform IsHolomorphicEigenform)
open GaussianFoundations.Statement (Hecke)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.ST

abbrev NumberFieldPrime (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]

abbrev UnitaryGroupProduct₂ (n : J → ℕ) := ∀ i, unitaryGroup (Fin (n i)) ℂ
abbrev SpecialUnitaryProduct (n : J → ℕ) := ∀ i, specialUnitaryGroup (Fin (n i)) ℂ

section
variable (a b : NumberFieldPrime K → Multiset ℂ)
def tw (t : ℝ) (v : NumberFieldPrime K) : Multiset ℂ := (a v).map (Complex.exp (-(t * Real.log v.asIdeal.absNorm : ℝ) * Complex.I) * ·)
def FiniteDet : Prop := ∃ m : ℕ, 0 < m ∧ ∀ᶠ v in cofinite, (a v).prod ^ m = 1
def Fourth : Prop := HasMean (fun v => (‖(a v).sum‖ : ℂ) ^ 4) 2
def Spread : Prop := (Set.range fun v => ‖(a v).sum‖).Infinite
def Apart : Prop := ∃ᶠ v in cofinite, ‖(a v).sum‖ ≠ ‖(b v).sum‖
def IsTwist (ψ : Hecke K) : Prop := ∀ᶠ v in cofinite, a v = (b v).map (ψ.χ v.asIdeal * ·)
def SelfTwist : Prop := ∃ ψ : Hecke K, (∃ᶠ v : NumberFieldPrime K in cofinite, ψ.χ v.asIdeal ≠ 1) ∧ IsTwist a a ψ
end

section
variable (n : J → ℕ) (α : J → NumberFieldPrime K → Multiset ℂ)
def LawIn (G : Subgroup (UnitaryGroupProduct₂ n)) : Prop := CompactSpace G ∧
  ∃ g : NumberFieldPrime K → G, (∀ᶠ v in cofinite, ∀ i, ((g v).1 i).1.charpoly.roots = α i v) ∧ Equidistributed g
def Full (G : Subgroup (UnitaryGroupProduct₂ n)) : Prop := ∀ s : UnitaryGroupProduct₂ n, (∀ i, (s i).1.det = 1) → s ∈ G
def Test (Φ : (J → Multiset ℂ) → ℂ) : Prop := Continuous fun x : ∀ i, Fin (n i) → ℂ => Φ fun i => Finset.univ.val.map (x i)
def IsHaarEquidistributed : Prop := ∀ [MeasurableSpace (SpecialUnitaryProduct n)] [BorelSpace (SpecialUnitaryProduct n)] (ν : Measure (SpecialUnitaryProduct n)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] Φ, Test n Φ →
  ∀ z : J → NumberFieldPrime K → ℂ, (∀ᶠ v in cofinite, ∀ i, z i v ^ n i = (α i v).prod) →
    HasMean (fun v => Φ (α · v) - ∫ s, Φ (fun i => (s i).1.charpoly.roots.map (z i v * ·)) ∂ν) 0
def SatoTate : Prop := ∃ (t : J → ℝ) (G : Subgroup (UnitaryGroupProduct₂ n)), (∀ i, FiniteDet (α i) → t i = 0) ∧ LawIn n (fun i => tw (α i) (t i)) G ∧
  ((∀ i, Fourth (α i) ∧ Spread (α i)) → Pairwise (fun i j => Apart (α i) (α j)) → Full n G ∧ IsHaarEquidistributed n fun i => tw (α i) (t i))
end

def Arc (b : J → NumberFieldPrime K → ℝ) (l c : ℝ) : Prop := ∀ x y : J → ℝ, (∀ i, l ≤ x i ∧ x i ≤ y i ∧ y i ≤ 2) →
  HasMean (fun v => if ∀ i, b i v ∈ Set.Icc (x i) (y i) then 1 else 0) ((∏ i, c * ∫ t in x i..y i, √(4 - t ^ 2) / (2 * Real.pi) : ℝ) : ℂ)
def Circles (b : J → NumberFieldPrime K → ℂ) (P : Prop) : Prop := Arc (fun i v => ‖b i v‖) 0 2 ∧
  (P → (∀ᶠ v in cofinite, ∀ i, (b i v).im = 0) ∧ Arc (fun i v => (b i v).re) (-2) 1)

variable (K) in
structure RankTwo : Prop where
  law (J : Type) [Fintype J] (f : J → RankTwoForms.Statement.Eigenform K) : SatoTate (fun _ => 2) fun i => satake (f i)
  fourth (f : RankTwoForms.Statement.Eigenform K) : ¬SelfTwist (satake f) → Fourth (satake f)
  spread (f : RankTwoForms.Statement.Eigenform K) (s t : (K →+* ℂ) → ℂ) : (∀ σ, HasExponents f.φ σ (s σ) (t σ)) → (Spread (satake f) ↔ s ≠ t)
  apart (f g : RankTwoForms.Statement.Eigenform K) : ¬SelfTwist (satake f) → (¬∃ ψ, IsTwist (satake f) (satake g) ψ) → Apart (satake f) (satake g)
  circles (J : Type) [Fintype J] (f : J → RankTwoForms.Statement.Eigenform K) : (∀ i, ¬SelfTwist (satake (f i)) ∧ Spread (satake (f i))) →
    Pairwise (fun i j => ¬∃ ψ, IsTwist (satake (f i)) (satake (f j)) ψ) →
      Circles (fun i v => (satake (f i) v).sum) (∀ᶠ v in cofinite, ∀ i, (satake (f i) v).prod = 1)

def Dihedral (a : ℕ → ℂ) : Prop := ∃ m > 0, ∃ η : DirichletCharacter ℂ m, η ≠ 1 ∧ ∀ᶠ p : ℕ in atTop, p.Prime → η p * a p = a p

structure HalfPlane : Prop where
  maass : ∀ N > 0, ∀ (χ : DirichletCharacter ℂ N) μ f a, IsMaassEigenform χ μ f a → (N = 1 ∨ μ ≠ 1 / 4 ∧ ¬Dihedral a) →
    Circles (fun (_ : Unit) (v : NumberFieldPrime ℚ) => a v.asIdeal.absNorm) (χ = 1)
  holomorphic : ∀ N > 0, ∀ (χ : DirichletCharacter ℂ N) (w : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma1 N) (w + 1)) a, IsHolomorphicEigenform χ f a →
    (N = 1 ∨ w ≠ 0 ∧ ¬Dihedral a) → Circles (fun (_ : Unit) (v : NumberFieldPrime ℚ) => a v.asIdeal.absNorm / (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w) (χ = 1)

def JoinTwo : Prop := HalfPlane ∧ ∀ (K : Type) [Field K] [NumberField K], RankTwo K

variable (K) in
structure AllRanks : Prop where
  corollaryC : ModelCorollaries.Statement.SatoTateLawCuspForms K
  law (J : Type) [Fintype J] (π : J → CuspFormAnyRank K) : SatoTate (fun i => (π i).n) fun i => (π i).params
  fourth (π Ad : CuspFormAnyRank K) : (∀ᶠ v in cofinite, (Ad.params v).sum = (‖(π.params v).sum‖ : ℂ) ^ 2 - 1) → Fourth π.params

end GeneralLinearForms.Link.ST
