import Mathlib
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.ClassesOfSets

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical LabelledCurveModuli B FrattiniFrame

abbrev FamilyCyclicGroup (Φ : Fa) : Type := Multiplicative (ZMod (Φ.l ^ Φ.b))
def IsKummerCharacter₃ (Φ : Fa) {i : Φ.I} (f : (Φ.X i).L) (χ : (Φ.X i).G →* FamilyCyclicGroup Φ) : Prop := ∃ y : (Φ.X i).A, y ^ Φ.l ^ Φ.b = algebraMap _ _ f ∧
  ∀ σ, σ y = (Φ.X i).c (Φ.ζ i) ^ (Multiplicative.toAdd (χ σ)).val * y
def ForAllKummerCoverClasses (P : ∀ (Φ : Fa) (c : CA Φ) (d : ℕ) (_ : ∀ i, (Φ.X i).L) (C : Sp c.amb) (_ : ∀ i, PointedCover Φ (FamilyCyclicGroup Φ) d 0 Fin.elim0 i → C.Y i), Prop) : Prop :=
  ForAllValidFamilies fun Φ c => ∀ d f, Fn Φ d f → ∀ C cl, IsCoverClassSpace c C cl → P Φ c d f C cl
def H9 : Prop := ForAllKummerCoverClasses fun Φ c d f C cl => ∀ i, (∃! y, y ∈ cl i '' {q | IsKummerCharacter₃ Φ (f i) q.μ}) ∧ (∀ a (ξ : Φ.FrobeniusExponentPair i), Φ.y i a ^ Φ.p ^ ξ.1.2 = Φ.y i a) ∧
  (∀ (ξ : Φ.FrobeniusExponentPair i) u, valAt (labelledOrUnlabelledPlace (c.pl.fr ξ u)) (f i) = valAt (labelledOrUnlabelledPlace u) (f i) ^ Φ.p ^ ξ.1.2) ∧
  ∀ t : Φ.k, ∃! D : Sym (c.pl.Y i) d, ∀ u ∈ D, u ≠ .inl 0 ∧ valAt (labelledOrUnlabelledPlace u) (f i) = t ∧
    OrdIs (labelledOrUnlabelledPlace u) (f i - algebraMap Φ.k _ t) ((D : Multiset _).count u)
def H5 : Prop := ForAllKummerCoverClasses fun Φ _ _ f C cl => Ind C Φ.p fun i => cl i '' {q | IsKummerCharacter₃ Φ (f i) q.μ}
def H6 : Prop := ForAllKummerCoverClasses fun Φ c _ f C cl => ∃ w : ∀ i, Φ.FrobeniusExponentPair i → (C.prod c.pl).Y i → ZMod (Φ.l ^ Φ.b), IsCodeCocycleWeight (C.prod c.pl) w ∧
  ∀ i (ξ : Φ.FrobeniusExponentPair i) q u a, IsKummerCharacter₃ Φ (f i) q.μ → valAt (labelledOrUnlabelledPlace u) (f i) ≠ 0 → 1 ≤ a → (c.pl.fr ξ ^ a) u = u →
    Φ.ζ i ^ (∑ s ∈ Finset.range a, w i ξ (cl i q, (c.pl.fr ξ ^ s) u)).val =
      valAt (labelledOrUnlabelledPlace u) (f i) ^ (((Φ.p ^ ξ.1.2) ^ a - 1) / Φ.l ^ Φ.b)
abbrev FamilyPolynomialRing (Φ : Fa) (M : ℕ) : Type := MvPolynomial (Fin M) (MvPolynomial (Option (CanonicalBasisIndex Φ.g Φ.n)) ℤ)
def LocallyClosedZeroSet (Φ : Fa) {M : ℕ} (Ps : Finset (FamilyPolynomialRing Φ M)) (G : FamilyPolynomialRing Φ M) (i : Φ.I) : Set (Fin M → Φ.k) :=
  {t | (∀ P ∈ Ps, P.eval₂ (evF Φ i) t = 0) ∧ G.eval₂ (evF Φ i) t ≠ 0}
def H7 : Prop := ForAllValidFamilies fun Φ c => ∀ M (Ps : Finset (FamilyPolynomialRing Φ M)) G, ∃ (S : Sp c.amb) (w : ∀ i, Φ.FrobeniusExponentPair i → S.Y i → ZMod (Φ.l ^ Φ.b))
  (κ : ∀ i, (Fin M → Φ.k) → S.Y i), S.IsValidSpace ∧ IsCodeCocycleWeight S w ∧ Ind S Φ.p (fun i => κ i '' LocallyClosedZeroSet Φ Ps G i) ∧ ∀ i, Function.Injective (κ i) ∧
    ∀ (ξ : Φ.FrobeniusExponentPair i) t, S.fr ξ (κ i t) = κ i (fun a => t a ^ Φ.p ^ ξ.1.2) ∧ ∀ a, 1 ≤ a → t ∈ LocallyClosedZeroSet Φ Ps G i → (S.fr ξ ^ a) (κ i t) = κ i t →
      Φ.ζ i ^ (∑ s ∈ Finset.range a, w i ξ ((S.fr ξ ^ s) (κ i t))).val = G.eval₂ (evF Φ i) t ^ (((Φ.p ^ ξ.1.2) ^ a - 1) / Φ.l ^ Φ.b)
def EqualOrbitProductsEqualSeries : Prop := ∀ (k A B : Type) [Field k] (α : Equiv.Perm A) (β : Equiv.Perm B) (κ : A → B) (u : A → k) (w : B → k), HasFinitePeriodicPoints β →
  Function.Injective κ → (∀ x, κ (α x) = β (κ x)) → (∀ y ∉ Set.range κ, w y = 0) → (∀ a x, 1 ≤ a → (α ^ a) x = x →
    ∏ s ∈ Finset.range a, u ((α ^ s) x) = ∏ s ∈ Finset.range a, w ((β ^ s) (κ x))) → weightedOrbitZeta α u = weightedOrbitZeta β w
open Classical in
def UniversalFamilyStatement : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ M (Ps : Finset (FamilyPolynomialRing Φ M)) G,
  (∀ e : ℕ, ∃ (ι : Type) (_ : Fintype ι) (τ : ι → TestDatum Φ.l (Φ.n + 1)) (ε : ι → ℤ), (∀ ν, (τ ν).b = Φ.b) ∧ ∀ i (ξ : Φ.FrobeniusExponentPair i),
    ({t | (∀ a, t a ^ Φ.p ^ ξ.1.2 = t a) ∧ t ∈ LocallyClosedZeroSet Φ Ps G i}.ncard : ℤ) ≡ ∑ ν, ε ν * cnt (Φ.X i) (τ ν) (Φ.ζ i) ξ.1.1 [ZMOD Φ.p ^ e]) ∧
  ∃ (ι : Type) (_ : Fintype ι) (τ : ι → TestDatum Φ.l (Φ.n + 1)) (T : Finset ι), (∀ ν, (τ ν).b = Φ.b) ∧ ∀ i (ξ : Φ.FrobeniusExponentPair i) (s : Φ.k ≃+* Φ.k)
    (fr : Equiv.Perm (Fin M → Φ.k)), (∀ t a, fr t a = t a ^ Φ.p ^ ξ.1.2) → ∃ z : ι → PowerSeries Φ.k,
    (∀ ν, IsHurwitzOrbitEulerProduct (Φ.X i) (τ ν) (Φ.ζ i) (s (Φ.ζ i)) ξ.1.1 (z ν)) ∧ weightedOrbitZeta fr (fun t => if t ∈ LocallyClosedZeroSet Φ Ps G i then
      s (G.eval₂ (evF Φ i) t ^ ((Φ.p ^ ξ.1.2 - 1) / Φ.l ^ Φ.b)) else 0) * ∏ ν ∈ Tᶜ, z ν = ∏ ν ∈ T, z ν
def SetClauseOfModularity : Prop := ForAllCurveSystems (fun _ _ => True) fun _ l _ _ _ _ Β X ph _ y => Mod Β X ph l → SymbolSetClause Β y l


end FixedPointSeriesCongruence
end G
end PadicSections
