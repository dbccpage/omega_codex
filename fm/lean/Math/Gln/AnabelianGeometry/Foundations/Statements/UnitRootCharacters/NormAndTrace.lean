import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.LocalIdeles

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {O : Type} [CommRing O] {k : Type} [Field k]
def LargeDegreeSumCondition (Z : Finset (B.HPlace ka K)) (la : B.HDiv ka K → O) : Prop := ∀ n : ℕ, ∃ m : ℤ, ∀ (E : B.HDiv ka K) (r : K), m ≤ E.deg →
  ∑ᶠ (s : K) (_ : s ∈ B.LSp E ∧ s ≠ 0 ∧ ∀ z ∈ Z, Og z (s - r) (n - E z)), la (dvF ka s + E) = 0
def UCb (p : ℕ) (Z : Finset (B.HPlace ka K)) (U : Ide ka K →* Oˣ) : Prop := ∃ b : ℕ, ∀ j : ℕ, ∀ u ∈ UnitIdelesOneModDivisor ((b * p ^ j) • fD Z), (p : O) ^ j ∣ (U u : O) - 1
def VCb (p : ℕ) (V : (PowerSeries ka)ˣ →* Oˣ) : Prop := ∃ b : ℕ, ∀ (j : ℕ) (u : (PowerSeries ka)ˣ), PowerSeries.X ^ (b * p ^ j) ∣ (u : PowerSeries ka) - 1 → (p : O) ^ j ∣ (V u : O) - 1
def LcV (z : B.HPlace ka K) (ex : z.1 →+* PowerSeries ka) (U : Ide ka K →* Oˣ) (V : (PowerSeries ka)ˣ →* Oˣ) : Prop :=
  (∀ c, ex ⟨algebraMap ka K c, z.2.1 c⟩ = PowerSeries.C c) ∧ (∃ t : z.1, B.IsUnif z (t : K) ∧ ex t = PowerSeries.X) ∧
  ∀ u (a : z.1) (w : (PowerSeries ka)ˣ), IsLocU z u → ideleComponentFamily u z = a → ex a = w → V w = (U u)⁻¹
def OrP (p f : ℕ) (e : ℚ) (Ψ : HahnSeries ℚ k →ₗ[k] k) : Prop := ∀ j ≥ f, ∃ n : ℕ, e / 2 < n / (p : ℚ) ^ j ∧ n / (p : ℚ) ^ j ≤ e ∧ Ψ (HahnSeries.single (n / (p : ℚ) ^ j) 1) ≠ 0 ∧
  ∀ x : HahnSeries ℚ k, (∀ r ∈ x.support, ∃ m : ℕ, n < m ∧ r = m / (p : ℚ) ^ j) → Ψ x = 0
def D1 (r₀ : O →+* k) (ψ : AddChar ka O) (V : (PowerSeries ka)ˣ →* Oˣ) (kk : ℕ) (γ : O) (hb : ℕ → PowerSeries ka → k) : Prop :=
  ∀ (W : Submodule ka (PowerSeries ka)) [Fintype W] (r r' : (PowerSeries ka)ˣ) (μ : Module.Dual ka W) (u : W → (PowerSeries ka)ˣ), (∀ w ∈ W, PowerSeries.X ^ kk ∣ w) →
    PowerSeries.X ^ kk ∣ (r' : PowerSeries ka) - (r : PowerSeries ka) → (∀ w, (u w : PowerSeries ka) = r' + w) → ∃ y : O,
      ∑ w : W, (V (u w / r) : O) * ψ (μ w) = (Fintype.card W : O) * ((if μ = 0 then 1 else 0) + γ * y) ∧ r₀ y = if μ = 0 then 0 else
        hb (Module.finrank ka W) ((∏ w : W with μ w = 1, (w : PowerSeries ka)) * ((r⁻¹ : (PowerSeries ka)ˣ) : PowerSeries ka) ^ Nat.card ka ^ (Module.finrank ka W - 1))
def hS [Algebra ka k] (a : PowerSeries ka) : HahnSeries ℚ k := HahnSeries.ofPowerSeries ℚ k (a.map (algebraMap ka k))
def D2 [Algebra ka k] (p kk io : ℕ) (hb : ℕ → PowerSeries ka → k) (Ψ : HahnSeries ℚ k →ₗ[k] k) : Prop := ∀ M ≥ 1, ∀ (a : PowerSeries ka) (x : HahnSeries ℚ k),
  x ^ Nat.card ka ^ (M - 1) = hS a → -∑ᶠ c : kaˣ, (algebraMap ka k (c : ka) ^ p ^ io)⁻¹ * hb M ((c : ka) • (PowerSeries.X ^ (kk * Nat.card ka ^ (M - 1)) * a)) = Ψ x ^ p ^ io
def IsNormTraceLift {ka' : Type} [Field ka'] [Algebra ka ka'] (V : (PowerSeries ka)ˣ →* Oˣ) (V' : (PowerSeries ka')ˣ →* Oˣ) : Prop := ∀ (u : (PowerSeries ka')ˣ) (w : (PowerSeries ka)ˣ),
  (w : PowerSeries ka).map (algebraMap ka ka') = ∏ᶠ σ : ka' ≃ₐ[ka] ka', (u : PowerSeries ka').map (σ : ka' →+* ka') → V' u = V w
end
def ForAllPowerSeriesUnitCharacters (P : ∀ (_ : ℕ) (O : Type) [CommRing O] (_ : O) (ka k : Type) [Field ka] [Field k] (_ : O →+* k) (_ : (PowerSeries ka)ˣ →* Oˣ), Prop) : Prop := EulerProductAndPowerSums.ForallFiniteResidueDomain fun p O _ π =>
  ∀ (ka k : Type) [Field ka] [Finite ka] [CharP ka p] [Field k] [IsAlgClosed k] [CharP k p] (r₀ : O →+* k) V, r₀ π = 0 → VCb p V → P p O π ka k r₀ V
def D3 : Prop := ForAllPowerSeriesUnitCharacters fun _ O _ _ ka _ _ _ r₀ V => ∀ γ : O, γ ≠ 0 → ∃ k' ≥ 1, ∀ (ka' : Type) [Field ka'] [Finite ka'] [Algebra ka ka'] V' (ψ : AddChar ka' O), IsNormTraceLift V V' → ψ ≠ 1 →
  D1 r₀ ψ V' k' γ fun _ _ => 0
def InfiniteOrderUnitCharacterProperty : Prop := ForAllPowerSeriesUnitCharacters fun p O _ π ka k _ _ r₀ V => (∀ N ≥ 1, ∃ u, V u ^ N ≠ 1) → (∃ ζ : O, IsPrimitiveRoot ζ p) → ∀ k₀ : ℕ, ∃ kk ≥ k₀, ∃ (e : ℚ) (γ : O) (f₀ : ℕ), 0 < e ∧ e ≤ 1 ∧ γ ≠ 0 ∧ π ∣ γ ∧
  ∀ (ka' : Type) [Field ka'] [Finite ka'] [Algebra ka ka'] [Algebra ka' k] (f : ℕ) V' (ψ : AddChar ka' O), Nat.card ka' = p ^ f → f₀ ≤ f → IsNormTraceLift V V' → ψ ≠ 1 →
    ∃ hb io Ψ, OrP p f e Ψ ∧ D1 r₀ ψ V' kk γ hb ∧ D2 p kk io hb Ψ
def UnitRootCharacterConclusion : Prop := ForAllCharacterPlaceData fun p _ _ π _ _ _ _ _ ψ Z => ∀ α U, (∀ z ∈ Z, z.deg = 1) → V1 π ψ (uD Z α) → IsIdeleClassCharacterWithValues π Z α U → UCb p Z U
def LcE : Prop := ForAllCharacterPlaceData fun p _ _ π _ _ _ _ _ _ Z => ∀ z ∈ Z, z.deg = 1 → ∃ ex, ∀ α U, IsIdeleClassCharacterWithValues π Z α U → UCb p Z U → ∃ V, LcV z ex U V ∧ VCb p V
def NormTraceProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) S t n Z, OkZ d S t → CuspidalityCondition d S n → S ⊆ Z → LargeDegreeSumCondition Z (divisorCoeffOffPlaces Z t)
def RamifiedAtNonOrdinaryPlace : Prop := ForAllCharacterPlaceData fun p _ _ π _ _ _ _ _ ψ Z => ∀ t α U z, z ∉ Z → (∀ x ∈ insert z Z, x.deg = 1) → ¬ IsUnit (t z) → V1 π ψ (divisorCoeffOffPlaces Z t) → LargeDegreeSumCondition Z (divisorCoeffOffPlaces Z t) → IsHeckePolynomialUnitRoot (insert z Z) t α →
  IsIdeleClassCharacterWithValues π (insert z Z) α U → UCb p (insert z Z) U → ∀ N ≥ 1, ∃ u, IsLocU z u ∧ U u ^ N ≠ 1
def ElementaryAbelianFourierImplication : Prop := ElementaryAbelianFourierProperty → UnitRootCharacterConclusion
def RamifiedAtNonOrdinaryPlaceOf : Prop := ElementaryAbelianFourierProperty → CoeffConditionMonotoneInPlaces → CoeffConditionPassesToUnitRoot → LcE → D3 → RamifiedAtNonOrdinaryPlace

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
