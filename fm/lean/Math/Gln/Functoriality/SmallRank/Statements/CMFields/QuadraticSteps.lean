import Gln.Functoriality.SmallRank.Statements.CMFields.ConverseTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section
variable {k : Fld} [NumberField k]
def dbl (χ : Hecke k) (U : Isob k) : Isob k := U + twI χ U
def doubleByTwist (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) (t : Multiset ℂ) : Multiset ℂ := t + t.map ((lch χ v (SymplecticTransfer.unif v) : ℂ) * ·)
def Pair (B : Finset (AutomorphicTensorProduct.Pl k)) (χ₁ χ₂ : Hecke k) : Prop := (∀ a, χ₁.χ a ^ 2 = 1 ∧ χ₂.χ a ^ 2 = 1) ∧
  (∀ v ∈ B, TrivAt χ₁ v ∧ TrivAt χ₂ v) ∧ ∃ p₁ ∉ B, ∃ p₂ ∉ B, ¬ χ₁.Unr p₁ ∧ χ₂.Unr p₁ ∧ χ₁.Unr p₂ ∧ ¬ χ₂.Unr p₂
end
def Quartering : Prop := ∀ (k : Fld) [NumberField k] (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (P : Finset (AutomorphicTensorProduct.Pl k) → Isob k → Prop),
  (∀ B B' X, B ⊆ B' → P B' X → P B X) →
  (∀ B : Finset (AutomorphicTensorProduct.Pl k), ∃ χ₁ χ₂ X, Pair B χ₁ χ₂ ∧ P B X ∧ ∀ᶠ v in cofinite, satI X v = doubleByTwist χ₁ v (doubleByTwist χ₂ v (t v))) →
  ∃ U : Isob k, ∀ B : Finset (AutomorphicTensorProduct.Pl k), ∃ χ₁ χ₂, Pair B χ₁ χ₂ ∧ P B (dbl χ₁ (dbl χ₂ U))
def IsTotallyRealOrCM₂ (F : Fld) [NumberField F] : Prop := IsTotallyReal F ∨ IsCMField F
structure QuadraticTowerSquare (F : Fld) [NumberField F] where
  E : Fld
  k : Fld
  [nE : NumberField E]
  [nk : NumberField k]
  [cE : IsCMField E]
  [ck : IsCMField k]
  s₁ : G
  σ₁ : E ≃+* E
  χ₁ : Hecke F
  χ₂ : Hecke F
  C₁ : CycExt F E 2 s₁ σ₁ χ₁
  s₂ : G
  σ₂ : k ≃+* k
  C₂ : CycExt E k 2 s₂ σ₂ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C₁.le χ₂)
  base : Base k
attribute [instance] QuadraticTowerSquare.nE QuadraticTowerSquare.nk QuadraticTowerSquare.cE QuadraticTowerSquare.ck
def QuadraticTowerSquare.le {F : Fld} [NumberField F] (Q : QuadraticTowerSquare F) : F ≤ Q.k := Q.C₁.le.trans Q.C₂.le
def QuadraticTowerSquare.Spl {F : Fld} [NumberField F] (Q : QuadraticTowerSquare F) (B : Finset (AutomorphicTensorProduct.Pl F)) : Prop := ∀ v ∈ B, SplitIn Q.C₁.le v ∧
  (∀ w, und Q.C₁.le w = v → SplitIn Q.C₂.le w) ∧ ∀ x, und Q.le x = v → Split x
def V4 : Prop := ∀ (F : Fld) [NumberField F] (B : Finset (AutomorphicTensorProduct.Pl F)), IsTotallyRealOrCM₂ F → ∃ Q : QuadraticTowerSquare F, Q.Spl B ∧ Pair B Q.χ₁ Q.χ₂
def gP {k : Type} [Field k] [NumberField k] {n m : ℕ} (e : RP k → Fin n → ℕ) (u : RP k → Fin n → ℂ) (l : CP k → Fin n → ℤ)
    (z : CP k → Fin n → ℂ) (e' : RP k → Fin m → ℕ) (u' : RP k → Fin m → ℂ) (l' : CP k → Fin m → ℤ) (z' : CP k → Fin m → ℂ) (s : ℂ) : ℂ :=
  (∏ w, ∏ i, ∏ j, gR (e w i + e' w j) (u w i + u' w j) s) * ∏ w, ∏ i, ∏ j, gC (l w i + l' w j) (z w i + z' w j) s
def MbX : Prop := ∀ (k : Fld) [NumberField k] (n m : ℕ) (ρ : Cusp k (Fin n)) (π : Cusp k (Fin m)) e u l z e' u' l' z' a b,
  0 < n → 0 < m → ρ.Unitary → π.Unitary → RankinSelbergTheory.Ind ρ e u l z → RankinSelbergTheory.Ind π e' u' l' z' → RankinSelbergTheory.Gam ρ π a b →
  MeromorphicEq (a / b) (gP e u l z e' u' l' z')
def TpA {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) : Prop :=
  (∀ w φ, HasRealParameter (jR w) π.1 φ → ∀ a ∈ φ, a.2 = 0) ∧ ∀ w φ, HasComplexParameter (jC w) π.1 φ → ∀ a ∈ φ, a.2.re = 0
def ComplexPrincipalSeriesFamily : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (l : CP k → Fin (n + 1) → ℤ)
  (z : CP k → Fin (n + 1) → ℂ) (α : ℝ) (ω : Hecke k), 0 < n → UH ω → (∀ w i, |(z w i).re| ≤ α) → α < 1 / 2 →
  (∀ w x, (ω.co w x : ℂ) = chC (∑ i, l w i) (∑ i, z w i) x) → ∃ (𝒲 : _) (c : ℂ), c ≠ 0 ∧ WhittakerFamily (n := n) ω 𝒲 ∧
  ∀ (ρ : Cusp k (Fin n)) e' u' l' z', ρ.Unitary → TpA ρ → RankinSelbergTheory.Ind ρ e' u' l' z' →
    ArchFE 𝒲 ρ α fun s => c * ∏ w, ∏ i, ∏ j, gC (l w i + l' w j) (z w i + z' w j) s
def RealInducedFamily : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (m n : ℕ) (l : RP k → Fin m → ℤ) (z : RP k → Fin m → ℂ)
  (α : ℝ) (ω : Hecke k), 0 < n → n + 1 = 2 * m → UH ω → (∀ w i, |(z w i).re| ≤ α) → α < 1 / 2 →
  (∀ w x, (ω.re w x : ℂ) = chR (∑ i, ((l w i).natAbs + 1)) (2 * ∑ i, z w i) x) → ∃ (𝒲 : _) (c : ℂ), c ≠ 0 ∧ WhittakerFamily (n := n) ω 𝒲 ∧
  ∀ (ρ : Cusp k (Fin n)) e' u' l' z', ρ.Unitary → TpA ρ → RankinSelbergTheory.Ind ρ e' u' l' z' →
    ArchFE 𝒲 ρ α fun s => c * ∏ w, ∏ i, ∏ j, gC (l w i) (z w i + u' w j) s
def Q2 (P : ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k'] s σ η, CycExt k k' 2 s σ η → Prop) : Prop :=
  ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k'] s σ η (C : CycExt k k' 2 s σ η), IsTotallyRealOrCM₂ k → P k k' s σ η C
def InfinitesimalCharBaseChange : Prop := Q2 fun k k' _ _ _ _ _ _ C => IsTotallyReal k → ∀ (n : ℕ) (hn : 0 < n) (ρ : Cusp k (Fin n)) (T : Cusp k' (Fin n))
  e u l₀ z₀ e' u' l z, ρ.Unitary → T.Unitary → WBC C.le {cf ρ hn} {cf T hn} → RankinSelbergTheory.Ind ρ e u l₀ z₀ → RankinSelbergTheory.Ind T e' u' l z →
  ∀ (v : RP k) (w : CP k'), w.1.comap (incl C.le) = v.1 →
    (Finset.univ.val.map fun j => z w j + (l w j : ℂ) / 2) = Finset.univ.val.map (u v) ∧
    (Finset.univ.val.map fun j => z w j - (l w j : ℂ) / 2) = Finset.univ.val.map (u v)
def TemperedAtInfinityOfSimpleSupercuspidal : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (ρ : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (l : ℂ), IsTotallyRealOrCM₂ k →
  Odd n → ρ.Unitary → t.In (ρ.loc v) l → TpA ρ
def AIq : Prop := Q2 fun _ k' _ _ _ _ _ _ C => ∀ b : CF k', b.f.Unitary → HasAutomorphicInduction C.le {b}
def BiquadraticBaseChangeExists : Prop := ∀ (F : Fld) [NumberField F] (Q : QuadraticTowerSquare F) (B : Finset (AutomorphicTensorProduct.Pl F)) (a : CF F), IsTotallyRealOrCM₂ F → Q.Spl B → a.f.Unitary →
  (∀ v ∉ B, (a.f.loc v).Sph) → HasBaseChange Q.le {a}
def SatakeTensorOverCMFields : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (X Z : Isob k), AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z →
  ∃ B, AutomorphicTensorProduct.IsSatakeTensor (fun v => SphI (X + Z) (cv v)) X Z B
end TotallyRealFunctoriality
