import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.OrderBounds.AtPoint

namespace PadicSections.G.RamifiedWittVectors

noncomputable section

open PadicSections.G.OrderBoundAtPoint TensorProduct

variable (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ)
def Eis : Prop := E.Monic ∧ 1 ≤ E.natDegree ∧ E.IsEisensteinAt (Ideal.span {(p : ℤ)})
abbrev RamifiedWittVector (k : Type) [CommRing k] : Type := WittVector p k ⊗[ℤ] AdjoinRoot E
def pw (k : Type) [CommRing k] : RamifiedWittVector p E k := (1 : WittVector p k) ⊗ₜ[ℤ] AdjoinRoot.root E
def tc {k : Type} [CommRing k] (a : k) : RamifiedWittVector p E k := WittVector.teichmuller p a ⊗ₜ[ℤ] (1 : AdjoinRoot E)
def wm {k k' : Type} [CommRing k] [CommRing k'] (f : k →+* k') : RamifiedWittVector p E k →+* RamifiedWittVector p E k' :=
  (Algebra.TensorProduct.map (WittVector.map (p := p) f).toIntAlgHom (AlgHom.id ℤ (AdjoinRoot E))).toRingHom
def fr (k : Type) [CommRing k] [CharP k p] (a : ℕ) : RamifiedWittVector p E k →+* RamifiedWittVector p E k := wm p E (iterateFrobenius k p a)
variable {Ω : Type} [Field Ω] [CharP Ω p]
def TeichmullerGeneratedSubring (F : Subfield Ω) (y : Ω) : Subring (RamifiedWittVector p E Ω) := ⨅ n : ℕ, Subring.closure
  ({pw p E Ω, tc p E y} ∪ {x | ∃ a ∈ F, x = tc p E a ^ p ^ n} ∪ {x | pw p E Ω ^ (n + 1) ∣ x})
def IsPBasis₂ (F : Subfield Ω) (y : Ω) : Prop := y ∈ F ∧ ∀ x ∈ F, ∃! c : Fin p → F, x = ∑ i, ((c i : F) : Ω) ^ p * y ^ (i : ℕ)
def IsWittFrame (F : Subfield Ω) (y : Ω) (a : ℕ) (A : FrobeniusPsiRing) (ι : A.Γ →+* RamifiedWittVector p E Ω) : Prop := A.IsAdmissibleFrobeniusRing ∧ A.p = p ∧ A.Q = p ^ a ∧ Function.Injective ι ∧
  ι.range = TeichmullerGeneratedSubring p E F y ∧ ι A.π = pw p E Ω ∧ ι A.y = tc p E y ∧ ∀ x, ι (A.φ x) = fr p E Ω a (ι x)
def DigitsInValuationSubring {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E Ω) (w : ValuationSubring Ω) : Subring A.Γ := (wm p E w.subtype).range.comap ι
def IsIntegralPBasis (F : Subfield Ω) (y : Ω) (w : ValuationSubring Ω) : Prop :=
  y ∈ w ∧ ∀ x ∈ F, x ∈ w → ∃ c : Fin p → F, (∀ i, ((c i : F) : Ω) ∈ w) ∧ x = ∑ i, ((c i : F) : Ω) ^ p * y ^ (i : ℕ)
def IsUniformiserOfSubfield (F : Subfield Ω) (w : ValuationSubring Ω) (t : Ω) : Prop :=
  t ∈ F ∧ t ≠ 0 ∧ w.valuation t < 1 ∧ ∀ x ∈ F, x ≠ 0 → ∃ m : ℤ, w.valuation x = w.valuation t ^ m
def ForallCharPRingAndPolynomial (P : ∀ (p : ℕ) [Fact p.Prime] (_ : Polynomial ℤ) (k : Type) [CommRing k] [CharP k p], Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (k : Type) [CommRing k] [CharP k p] [PerfectRing k p], Eis p E → P p E k
def W1 : Prop := ForallCharPRingAndPolynomial fun p _ E k _ _ => (∀ x, pw p E k * x = 0 → x = 0) ∧ IsAdicComplete (Ideal.span {pw p E k}) (RamifiedWittVector p E k) ∧
  (∀ x, ∃! a : k, pw p E k ∣ x - tc p E a) ∧ (∀ a b : k, pw p E k ∣ tc p E (a + b) - tc p E a - tc p E b) ∧
  ∃ u : (RamifiedWittVector p E k)ˣ, (p : RamifiedWittVector p E k) = u * pw p E k ^ E.natDegree
def W2 : Prop := ForallCharPRingAndPolynomial fun p _ E k _ _ => ∀ (k₀ : Type) [CommRing k₀] [CharP k₀ p] [PerfectRing k₀ p] (f : k₀ →+* k), Function.Injective f →
  Function.Injective (wm p E f) ∧ (∀ x, pw p E k * x ∈ (wm p E f).range → x ∈ (wm p E f).range) ∧
  (∀ x, (∀ n : ℕ, ∃ z, pw p E k ^ n ∣ x - wm p E f z) → x ∈ (wm p E f).range) ∧
  ∀ T : Set (k →+* k), (∀ c, (∀ s ∈ T, s c = c) → c ∈ f.range) → ∀ x, (∀ s ∈ T, wm p E s x = x) → x ∈ (wm p E f).range
def W3 : Prop := ForallCharPRingAndPolynomial fun p _ E k _ _ => ∀ a : ℕ, 1 ≤ a → (∀ b : kˣ, ∃ c : kˣ, c ^ (p ^ a - 1) * b = 1) → (∀ c : k, ∃ x : k, x ^ p ^ a - x = c) →
  ∀ b : (RamifiedWittVector p E k)ˣ, ∃ α : (RamifiedWittVector p E k)ˣ, fr p E k a α * b = α
def WittFrameOverPerfectField : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (Ω : Type) [Field Ω] [CharP Ω p] [PerfectRing Ω p] (F : Subfield Ω) (y : Ω) (a : ℕ),
  Eis p E → IsPBasis₂ p F y → 1 ≤ a → (∃ A ι, IsWittFrame p E F y a A ι) ∧ (∀ c : Ω, c ∈ F ↔ ∃ x ∈ TeichmullerGeneratedSubring p E F y, pw p E Ω ∣ x - tc p E c) ∧
    (∀ x, pw p E Ω * x ∈ TeichmullerGeneratedSubring p E F y → x ∈ TeichmullerGeneratedSubring p E F y) ∧ ∀ c ∈ F, ∀ n : ℕ, 1 ≤ n → c ^ p ^ n = c → tc p E c ∈ TeichmullerGeneratedSubring p E F y
def ForallWittFrame (P : ∀ (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (Ω : Type) [Field Ω] [CharP Ω p] (_ : Subfield Ω) (_ : Ω) (_ : ℕ) (A : FrobeniusPsiRing)
    (_ : A.Γ →+* RamifiedWittVector p E Ω), Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (Ω : Type) [Field Ω] [CharP Ω p] [PerfectRing Ω p]
  (F : Subfield Ω) (y : Ω) (a : ℕ) A ι, Eis p E → IsPBasis₂ p F y → IsWittFrame p E F y a A ι → P p E Ω F y a A ι
def WittFrameIntegralLift : Prop := ForallWittFrame fun p _ E Ω _ _ F y _ A ι => ∀ w t₀, IsIntegralPBasis p F y w → IsUniformiserOfSubfield F w t₀ → (∀ c ∈ F, c ∈ w → ∃ x ∈ DigitsInValuationSubring p E ι w, pw p E Ω ∣ ι x - tc p E c) ∧
  ∀ t ∈ DigitsInValuationSubring p E ι w, pw p E Ω ∣ ι t - tc p E t₀ → IsLocalSubringWithParameter A (DigitsInValuationSubring p E ι w) t
def WittFrameAtRationalPlace : Prop := ForallWittFrame fun p _ E Ω _ _ F y a A ι => ∀ (w : ValuationSubring Ω) (y₀ : Ω) (t : A.Γ), IsIntegralPBasis p F y w → IsUniformiserOfSubfield F w (y - y₀) → y₀ ^ p ^ a = y₀ →
  ι t = tc p E y - tc p E y₀ → (∀ x ∈ F, x ∈ w → ∃ c ∈ F, c ^ p ^ a = c ∧ w.valuation (x - c) < 1) →
  (∀ x : ℕ → F, (∀ n, w.valuation ((x (n + 1) : Ω) - x n) ≤ w.valuation (y - y₀) ^ n) →
    ∃ z ∈ F, ∀ n, w.valuation (z - x n) ≤ w.valuation (y - y₀) ^ n) → Lc A (DigitsInValuationSubring p E ι w) t
def WittFrameFieldChange : Prop := ForallWittFrame fun p _ E Ω _ _ F y a A ι => ∀ (Ω' : Type) [Field Ω'] [CharP Ω' p] [PerfectRing Ω' p] (F' : Subfield Ω') (y' : Ω') (a' m : ℕ) A' ι'
  (j : Ω →+* Ω'), IsPBasis₂ p F' y' → IsWittFrame p E F' y' a' A' ι' → F.map j ≤ F' → ¬ p ∣ m → j y = y' ^ m → ∃ h : A.Γ →+* A'.Γ,
    (∀ x, ι' (h x) = wm p E j (ι x)) ∧ (a' = a → ∀ x, h (A.ψ x) = A'.ψ (h x)) ∧ (m = 1 → ∀ d d', IsFrobeniusCompatibleDerivation A d → IsFrobeniusCompatibleDerivation A' d' → ∀ x, h (d x) = d' (h x))
def WittFramePurelyInseparableSubfield : Prop := ForallWittFrame fun p _ E Ω _ _ F _ a A ι => ∀ (F₁ : Subfield Ω) (x : RamifiedWittVector p E F₁) (u : A.Γˣ), (∀ c ∈ F₁, ∃ n : ℕ, c ^ p ^ n ∈ F) →
  (∀ c : Ω, c ^ p ∈ F₁ → c ∈ F₁) → F ≤ F₁ → fr p E Ω a (wm p E F₁.subtype x) = ι u * wm p E F₁.subtype x → wm p E F₁.subtype x ∈ ι.range
def WittFrameFrobeniusLift : Prop := ForallWittFrame fun p _ E Ω _ _ _ _ _ A ι => ∃ σ : A.Γ →+* A.Γ, (∀ x, ι (σ x) = fr p E Ω 1 (ι x)) ∧
  ∀ d, IsFrobeniusCompatibleDerivation A d → ∀ x, d (σ x) = (p : A.Γ) * A.y ^ (p - 1) * σ (d x)
def WittDigitNormalFormExists : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ Φ P b c B, IsTriangularForm A Φ P b c B → ∃ P' B', IsNormalTriangularForm A Φ P' b c B'
def WittDigitFirstReduction : Prop := W1 → W2
def WittDigitSecondReduction : Prop := W1 → W3
def WittDigitThirdReduction : Prop := W1 → WittFrameOverPerfectField
def WittFramePropertiesReduction : Prop := W1 → W2 → WittFrameOverPerfectField → D1 → WittFrameIntegralLift ∧ WittFrameAtRationalPlace ∧ WittFrameFieldChange ∧ WittFramePurelyInseparableSubfield ∧ WittFrameFrobeniusLift


end

end PadicSections.G.RamifiedWittVectors
