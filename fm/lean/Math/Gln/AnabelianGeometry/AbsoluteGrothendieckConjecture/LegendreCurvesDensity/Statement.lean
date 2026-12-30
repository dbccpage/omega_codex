import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualSections.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalPoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.CharacterDefs
namespace AbsoluteGrothendieck.LegendreCurvesDensity
open AbsoluteGrothendieck.VirtualCharacterLemmas AbsoluteGrothendieck.LocalPointsOfSections AbsoluteGrothendieck.VirtualSectionRetraction NumberField IsDedekindDomain Pointwise
noncomputable section
section
variable {k : Type} [Field k] [NumberField k]
def HoldsForDensityOnePrimes (Q : HeightOneSpectrum (𝓞 k) → Prop) : Prop := NumberField.Set.HasDirichletDensity {v | Q v} 1
def nq (v : HeightOneSpectrum (𝓞 k)) : ℕ := Ideal.absNorm v.asIdeal
abbrev ResidueFieldAlgClosure (v : HeightOneSpectrum (𝓞 k)) : Type := AlgebraicClosure (FractionRing (𝓞 k ⧸ v.asIdeal))
def red (v : HeightOneSpectrum (𝓞 k)) : 𝓞 k →+* ResidueFieldAlgClosure v :=
  (algebraMap (𝓞 k ⧸ v.asIdeal) (ResidueFieldAlgClosure v)).comp (Ideal.Quotient.mk _)
def BB (k : Type) [Field k] [NumberField k] : Subring (RatFuncAlgebraicClosure k) :=
  (integralClosure (Subring.closure (Set.range (fun x : 𝓞 k => algebraMap k (RatFuncAlgebraicClosure k) x) ∪ {tt k})) (RatFuncAlgebraicClosure k)).toSubring
def FrobAt (v : HeightOneSpectrum (𝓞 k)) (a : 𝓞 k) (d : PP k) : Prop := ∃ y : BB k →+* ResidueFieldAlgClosure v,
  (∀ (x : 𝓞 k) h, y ⟨algebraMap k (RatFuncAlgebraicClosure k) x, h⟩ = red v x) ∧ (∀ h, y ⟨tt k, h⟩ = red v a) ∧
    ∀ (b : BB k) h, y ⟨d b, h⟩ = y b ^ nq v
def cnt (v : HeightOneSpectrum (𝓞 k)) (a : 𝓞 k) (f : Polynomial (Polynomial (𝓞 k))) (j : ℕ) : ℕ :=
  Nat.card {x : ResidueFieldAlgClosure v // x ^ (nq v ^ j) = x ∧
    Polynomial.eval₂ (Polynomial.eval₂RingHom (red v) (red v a)) x f = 0}
def cntE (v : HeightOneSpectrum (𝓞 k)) (l : ResidueFieldAlgClosure v) (j : ℕ) : ℕ := 1 + Nat.card {z : ResidueFieldAlgClosure v × ResidueFieldAlgClosure v //
  z.1 ^ (nq v ^ j) = z.1 ∧ z.2 ^ (nq v ^ j) = z.2 ∧ z.2 ^ 2 = z.1 * (z.1 - 1) * (z.1 - l)}
variable (res : PP k →* GG k) (a : HeightOneSpectrum (𝓞 k) → 𝓞 k)
def IsMotivicQuasiFinite : Prop := ∀ f : Polynomial (Polynomial (𝓞 k)),
  (f.Monic ∨ ∃ Δ, f = Polynomial.C Δ * Polynomial.X - 1) → ∃ ν, VCh ν ∧ HoldsForDensityOnePrimes fun v =>
    ∀ d, FrobAt v (a v) d → ∀ j, 0 < j → (cnt v (a v) f j : ℂ) = ν (res d ^ j)
def Leg : Prop := ∀ α β γ δ : 𝓞 k, α * δ ≠ β * γ → ∃ (D : Polynomial ℤ) (θ : GG k → PadicAlgCl 2), D ≠ 0 ∧
  Continuous θ ∧ HoldsForDensityOnePrimes fun v => ∀ l : ResidueFieldAlgClosure v, l * red v (γ * a v + δ) = red v (α * a v + β) → l ≠ 0 → l ≠ 1 →
    red v (γ * a v + δ) ≠ 0 → ∀ d, FrobAt v (a v) d → ∀ j, 0 < j →
      θ (res d ^ j) = ((D.eval ((nq v : ℤ) ^ j) * cntE v l j : ℤ) : PadicAlgCl 2)
def Gen : Prop := ∀ Δ : Polynomial (𝓞 k), Δ ≠ 0 → HoldsForDensityOnePrimes fun v => Δ.eval (a v) ∉ v.asIdeal
def IsMotivicForCharacters : Prop := ∀ χ, IsOpenKernelCharacter χ → ∃ θ, VCh θ ∧ HoldsForDensityOnePrimes fun v =>
  ∀ d, FrobAt v (a v) d → ∀ j, 0 < j → χ (d ^ j) = θ (res d ^ j)
def IsPt : Prop := ∃ α β : 𝓞 k, β ≠ 0 ∧ HoldsForDensityOnePrimes fun v => β * a v - α ∈ v.asIdeal
def Exotic (s : GG k →* PP k) : Prop := Continuous s ∧ (∀ g, res (s g) = g) ∧
  (∀ U : Subgroup (PP k), U.Normal → IsOpen (U : Set (PP k)) → HoldsForDensityOnePrimes fun v => ∀ d, FrobAt v (a v) d →
    ∃ e, d⁻¹ * (e * s (res d) * e⁻¹) ∈ U) ∧ ¬ ∃ O y, Geo O y ∧ ∀ g, InDec res O y (s g)
def BirationalSectionConjecture : Prop := ∀ s : GG k →* PP k, Continuous s → (∀ g, res (s g) = g) →
  ∃ O y, Geo O y ∧ ∀ g, InDec res O y (s g)
end

def MotivicQuasiFiniteConsequence : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (a : HeightOneSpectrum (𝓞 k) → 𝓞 k), IsRes res → IsMotivicQuasiFinite res a → IsPt a ∨ (Gen a ∧ IsMotivicForCharacters res a)
def ClassMapOfMotivicFamily : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (a : HeightOneSpectrum (𝓞 k) → 𝓞 k), IsRes res → Gen a → IsMotivicForCharacters res a → ∃ C0, IsVirtualSection res C0 ∧
  ∀ U : Subgroup (PP k), U.Normal → IsOpen (U : Set (PP k)) → HoldsForDensityOnePrimes fun v => ∀ d, FrobAt v (a v) d →
    d ∈ C0 (res d) * (U : Set (PP k))
def ThirdPartStatement : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (a : HeightOneSpectrum (𝓞 k) → 𝓞 k), IsRes res → Gen a → IsMotivicForCharacters res a → Leg res a → ∃ s, Exotic res a s
def AffineLineQuasiFiniteTheorem : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (a : HeightOneSpectrum (𝓞 k) → 𝓞 k), IsRes res → IsMotivicQuasiFinite res a → Leg res a →
  (IsPt a ∨ ∃ s, Exotic res a s) ∧ (BirationalSectionConjecture res → IsPt a)
def BrauerInduction : Prop := ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (χ : G → ℂ), IsMatrixRepCharacter χ →
  ∃ (n : ℕ) (H : Fin n → Subgroup G) (lam : ∀ i, H i →* ℂ) (m : Fin n → ℤ), ∀ g, χ g = ∑ i, (m i : ℂ) *
    ((Nat.card (H i) : ℂ)⁻¹ * ∑ x : G, haveI := Classical.dec (x⁻¹ * g * x ∈ H i)
      if h : x⁻¹ * g * x ∈ H i then lam i ⟨_, h⟩ else 0)
end
end AbsoluteGrothendieck.LegendreCurvesDensity
