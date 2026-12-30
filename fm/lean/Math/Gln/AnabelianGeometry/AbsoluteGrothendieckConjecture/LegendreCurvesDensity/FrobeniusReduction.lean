import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LegendreCurvesDensity.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualSections.Defs

namespace AbsoluteGrothendieck.LegendreCurvesDensity
open AbsoluteGrothendieck.VirtualCharacterLemmas AbsoluteGrothendieck.LocalPointsOfSections AbsoluteGrothendieck.VirtualSectionRetraction NumberField IsDedekindDomain Pointwise
noncomputable section
section
variable {k : Type} [Field k] [NumberField k]
def LiesOverPoint (v : HeightOneSpectrum (𝓞 k)) (a : 𝓞 k) (y : BB k →+* ResidueFieldAlgClosure v) : Prop :=
  (∀ (x : 𝓞 k) h, y ⟨algebraMap k (RatFuncAlgebraicClosure k) x, h⟩ = red v x) ∧ ∀ h, y ⟨tt k, h⟩ = red v a
def Frb (v : HeightOneSpectrum (𝓞 k)) (y : BB k →+* ResidueFieldAlgClosure v) (d : PP k) : Prop :=
  ∀ (b : BB k) h, y ⟨d b, h⟩ = y b ^ nq v
def GeneratedSubringOverLine (S : Set (RatFuncAlgebraicClosure k)) : Subring (RatFuncAlgebraicClosure k) :=
  Subring.closure (Set.range (fun x : 𝓞 k => algebraMap k (RatFuncAlgebraicClosure k) x) ∪ {tt k} ∪ S)
end
def cA {F : Type} [Field F] (a B : F) : ℕ :=
  Nat.card {z : F × F // z.2 ^ 2 = z.1 * (z.1 + a ^ 2) * (z.1 + B)}
structure TwoIsogenyChain {R : Type} [CommRing R] (n : ℕ) (a s B X : ℕ → R) (Y : R) : Prop where
  two : IsUnit (2 : R)
  unit : ∀ i ≤ n, IsUnit (a i) ∧ IsUnit (s i) ∧ IsUnit (B i)
  sq : ∀ i ≤ n, s i ^ 2 = a i ^ 2 - B i
  step : ∀ i < n, a (i + 1) = a i + s i ∧ B (i + 1) = (a i - s i) ^ 2
  x1 : X 1 = 0
  ovr : ∀ i, 1 ≤ i → i < n → (X (i + 1) - B i) ^ 2 = 4 * X (i + 1) * X i
  pt : Y ^ 2 = X n * (X n + a n ^ 2) * (X n + B n)
def Chain {R : Type} [CommRing R] (n : ℕ) (μ : R) : Prop :=
  ∃ (a s B X : ℕ → R) (Y : R), a 0 = 1 ∧ B 0 = μ ∧ TwoIsogenyChain n a s B X Y

def AE_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k],
  (∀ Q Q' : HeightOneSpectrum (𝓞 k) → Prop, HoldsForDensityOnePrimes Q → (∀ v, Q v → Q' v) → HoldsForDensityOnePrimes Q') ∧
  (∀ Q Q' : HeightOneSpectrum (𝓞 k) → Prop, HoldsForDensityOnePrimes Q → HoldsForDensityOnePrimes Q' → HoldsForDensityOnePrimes fun v => Q v ∧ Q' v) ∧
  (∀ Q : HeightOneSpectrum (𝓞 k) → Prop, {v | ¬ Q v}.Finite → HoldsForDensityOnePrimes Q) ∧
  (∀ (ι : Type) (T : Set ι) (Q : ι → HeightOneSpectrum (𝓞 k) → Prop), T.Finite → (∀ i ∈ T, HoldsForDensityOnePrimes (Q i)) →
    HoldsForDensityOnePrimes fun v => ∀ i ∈ T, Q i v) ∧
  ∀ Q : HeightOneSpectrum (𝓞 k) → Prop, HoldsForDensityOnePrimes Q → {v | Q v}.Infinite
def FrobeniusElementsExist : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (a : 𝓞 k),
  (∃ y, LiesOverPoint v a y) ∧ (∀ y, LiesOverPoint v a y → ∃ d, Frb v y d) ∧
    ∀ y y', LiesOverPoint v a y → LiesOverPoint v a y' → ∃ e : PP k, ∀ (b : BB k) h, y' b = y ⟨e b, h⟩
def InertiaInSubgroupOffZeros : Prop := ∀ (k : Type) [Field k] [NumberField k] (U : Subgroup (PP k)), U.Normal →
  IsOpen (U : Set (PP k)) → ∃ Δ : Polynomial (𝓞 k), Δ ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 k)) (a : 𝓞 k) y,
    Δ.eval a ∉ v.asIdeal → LiesOverPoint v a y → ∀ γ : PP k, (∀ (b : BB k) h, y ⟨γ b, h⟩ = y b) → γ ∈ U
def FrobeniusSingleClassOffZeros : Prop := ∀ (k : Type) [Field k] [NumberField k] (U : Subgroup (PP k)), U.Normal →
  IsOpen (U : Set (PP k)) → ∃ Δ : Polynomial (𝓞 k), Δ ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 k)) (a : 𝓞 k),
    Δ.eval a ∉ v.asIdeal → ∀ d d', FrobAt v a d → FrobAt v a d' → ∃ e, d⁻¹ * (e * d' * e⁻¹) ∈ U
def FrobeniusPowersDense : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k), IsRes res →
  ∀ Q : HeightOneSpectrum (𝓞 k) → Prop, HoldsForDensityOnePrimes Q → ∀ N0 : Subgroup (GG k), N0.Normal → IsOpen (N0 : Set (GG k)) →
    ∀ g : GG k, ∃ v, Q v ∧ ∀ a : 𝓞 k, ∃ (d : PP k) (j : ℕ), 0 < j ∧ FrobAt v a d ∧ g⁻¹ * res d ^ j ∈ N0
def ReductionProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Set (RatFuncAlgebraicClosure k)), S.Finite →
  ∃ Δ : Polynomial (𝓞 k), Δ ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 k)) (a : 𝓞 k), Δ.eval a ∉ v.asIdeal →
    ∀ d, FrobAt v a d → ∀ e : PP k, ∃ ψ : GeneratedSubringOverLine S →+* ResidueFieldAlgClosure v,
      (∀ (x : 𝓞 k) h, ψ ⟨algebraMap k (RatFuncAlgebraicClosure k) x, h⟩ = red v x) ∧ (∀ h, ψ ⟨tt k, h⟩ = red v a) ∧
        ∀ (w : GeneratedSubringOverLine S) (j : ℕ), (d ^ j) (e w) = e w → ψ w ^ (nq v ^ j) = ψ w
def PT_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k), IsRes res →
  ∀ O y, Geo O y → (∀ g, ∃ e, res e = g ∧ InDec res O y e) → ∃ α β γ δ : 𝓞 k, α * δ ≠ β * γ ∧
    HasFiniteValue O y ((algebraMap k (RatFuncAlgebraicClosure k) α * tt k + algebraMap k (RatFuncAlgebraicClosure k) β) /
      (algebraMap k (RatFuncAlgebraicClosure k) γ * tt k + algebraMap k (RatFuncAlgebraicClosure k) δ)) 0
def AGMChainsFixedByDecomposition : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k), IsRes res →
  ∀ O y, Geo O y → ∀ μ : RatFuncAlgebraicClosure k, μ ≠ 0 → HasFiniteValue O y μ 0 → (∀ e, InDec res O y e → e μ = μ) → ∀ n : ℕ, 1 ≤ n →
    ∃ S : Set (RatFuncAlgebraicClosure k), S.Finite ∧ (∀ w ∈ S, ∀ e, InDec res O y e → e w = w) ∧
      ∀ R : Subring (RatFuncAlgebraicClosure k), S ⊆ R → ∃ h : μ ∈ R, Chain n (⟨μ, h⟩ : R)
def OrderProperty : Prop := ∀ (F : Type) [Field F] [Finite F] (n : ℕ) (a s B X : ℕ → F) (Y : F), 1 ≤ n →
  TwoIsogenyChain n a s B X Y → 2 ^ n ∣ 1 + cA (a n) (B n)
def CountStatement : Prop := ∀ (F : Type) [Field F] [Finite F] (a s : F), (2 : F) ≠ 0 → a ^ 2 ≠ s ^ 2 →
  cA (a + s) ((a - s) ^ 2) = cA a (a ^ 2 - s ^ 2)
def AuxiliaryFinalStatement : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (j n : ℕ)
  (R : Type) [CommRing R] (ψ : R →+* ResidueFieldAlgClosure v) (μ : R), 0 < j → 1 ≤ n → Chain n μ →
  (∀ w, ψ w ^ (nq v ^ j) = ψ w) → 2 ^ n ∣ cntE v (1 - ψ μ) j
end
end AbsoluteGrothendieck.LegendreCurvesDensity
