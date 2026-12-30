import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Statements.CanonicalModel.Basic
noncomputable section
open Classical IntermediateField IsLocalRing
namespace PadicSections.G.ShimuraCanonicalModel
open PadicSections.B PadicSections.V
open ArtinSchreierPicard (Val)
structure Gd (p : ℕ) (O : ValuationSubring ℂ) (F : Type) [Field F] [Algebra ℂ F] where
  Fb : Type
  fi : Field Fb
  ag : Algebra (ResidueField O) Fb
  G : GoodRed ℂ O F Fb
  rd : HPlace ℂ F → HPlace (ResidueField O) Fb
  x : F
  ok : IsPadicPlaceOfComplex p O ∧ (∀ V W, G.RedAt V W ↔ rd V = W) ∧ x ∈ G.A ∧ Transcendental (ResidueField O) (G.red x) ∧
    0 < Module.finrank ℂ⟮x⟯ F ∧ Module.finrank ℂ⟮x⟯ F = Module.finrank (ResidueField O)⟮G.red x⟯ Fb
attribute [instance] Gd.fi Gd.ag
section D
variable {p : ℕ} {O : ValuationSubring ℂ} {F F₁ F' : Type} [Field F] [Algebra ℂ F] [Field F₁] [Algebra ℂ F₁] [Field F'] [Algebra ℂ F']
def dg (i : F →ₐ[ℂ] F') : ℕ := Module.finrank i.fieldRange F'
def ValuationSubringLiesOverAlong (i : F →ₐ[ℂ] F') (A : ValuationSubring F) (w : ValuationSubring F') : Prop := ∀ a, i a ∈ w ↔ a ∈ A
def IsUnramifiedEmbedding (i : F →ₐ[ℂ] F') : Prop := ∀ (V : HPlace ℂ F) (V' : HPlace ℂ F') t, ValuationSubringLiesOverAlong i V.1 V'.1 → IsUnif V t → IsUnif V' (i t)
def fw (i : F →ₐ[ℂ] F') (w : ValuationSubring F') : ℕ := Module.finrank (Subfield.closure {r | ∃ a h, r = residue w ⟨i a, h⟩}) (ResidueField w)
def HasConstantValueGroup (w : ValuationSubring F') : Prop := ∀ a ≠ (0 : F'), ∃ c : ℂ, w.valuation (c • a) = 1
variable (M : Gd p O F) (M₁ : Gd p O F₁) (i : F →ₐ[ℂ] F') (i₁ : F₁ →ₐ[ℂ] F')
def DegreeLtPrime : Prop := Module.finrank ℂ⟮M.x⟯ F < p
def IsRegularOverResidueDisc (W : HPlace (ResidueField O) M.Fb) (b : F') : Prop := ∀ V (V' : HPlace ℂ F'), M.rd V = W → ValuationSubringLiesOverAlong i V.1 V'.1 → b ∈ V'.1
def IsDiscParameter₃ (V : HPlace ℂ F) (u : F) : Prop := u ∈ M.G.A ∧ (∀ P, M.rd P = M.rd V → u ∈ P.1) ∧ IsUnif (M.rd V) (M.G.red u) ∧ Val V u 0
def ResidueFieldBelowIsPowers (q : ℕ) (w : ValuationSubring F') : Prop := ValuationSubringLiesOverAlong i M.G.A w ∧ (∀ a ∈ w, ∃ b ∈ M.G.A, w.valuation (a ^ q - i b) < 1) ∧ ∀ b ∈ M.G.A, ∃ a ∈ w, w.valuation (a ^ q - i b) < 1
def IsSmallDegreeUnramifiedCover : Prop := DegreeLtPrime M ∧ IsUnramifiedEmbedding i ∧ 0 < dg i ∧ dg i ≤ p + 1 ∧ dg i ≠ p
def IsCompatibleUnramifiedCoverPair : Prop := IsSmallDegreeUnramifiedCover M i ∧ IsSmallDegreeUnramifiedCover M₁ i₁ ∧ ∀ w, ValuationSubringLiesOverAlong i M.G.A w ↔ ValuationSubringLiesOverAlong i₁ M₁.G.A w
def IsDiscParameterRatio (V' : HPlace ℂ F') (c : ℂ) : Prop := ∃ V V₁ u u₁, ValuationSubringLiesOverAlong i V.1 V'.1 ∧ ValuationSubringLiesOverAlong i₁ V₁.1 V'.1 ∧ IsDiscParameter₃ M V u ∧ IsDiscParameter₃ M₁ V₁ u₁ ∧ Val V' (i₁ u₁ / i u) c
def IsFrobeniusSemilinear (ρ : M.Fb ≃+* M₁.Fb) : Prop := ∀ k : ResidueField O, ρ (algebraMap _ _ k) = algebraMap _ _ (k ^ p)
def MatchesReducedPlaces (ρ : M.Fb ≃+* M₁.Fb) (V : HPlace ℂ F) (V₁ : HPlace ℂ F₁) : Prop := ∀ a, ρ a ∈ (M₁.rd V₁).1 ↔ a ∈ (M.rd V).1
def IsUnramifiedGaloisLExtension₃ (l : ℕ) : Prop := 0 < dg i ∧ IsUnramifiedEmbedding i ∧ IsGalois i.fieldRange F' ∧ IsPGroup l (F' ≃ₐ[i.fieldRange] F')
end D
def P0 : Prop := ∀ p O, IsPadicPlaceOfComplex p O → ClosedRk1 ℂ O ∧ CharP (ResidueField O) p
def A1 : Prop := ∀ (F : Type) [Field F] [Algebra ℂ F], IsFunField ℂ F → ∃ x : F, ∀ Φ : Finset F, 0 ∉ Φ → ∃ T : Finset ℂ, ∀ p O, IsPadicPlaceOfComplex p O → (∀ a ∈ T, a ∈ O) →
  ∃ M : Gd p O F, M.x = x ∧ DegreeLtPrime M ∧ ∀ f ∈ Φ, M.G.A.valuation f = 1
def AA : Prop := ∀ (F : Type) [Field F] [Algebra ℂ F] (Φ : Finset F) (Y : Finset (HPlace ℂ F)), IsFunField ℂ F → ∃ T : Finset ℂ, ∀ p O, IsPadicPlaceOfComplex p O → (∀ a ∈ T, a ∈ O) →
  ∃ M : Gd p O F, DegreeLtPrime M ∧ (∀ f ∈ Φ, f ∈ M.G.A) ∧ Set.InjOn M.rd Y
def R1 : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F : Type) [Field F] [Algebra ℂ F] (M : Gd p O F), Function.Surjective M.rd ∧ Infinite (HPlace (ResidueField O) M.Fb) ∧
  (∀ V, ∀ a ∈ M.G.A, (∀ P, M.rd P = M.rd V → a ∈ P.1) → ∃ c : O, Val V a c.1 ∧ Val (M.rd V) (M.G.red a) (residue O c)) ∧
  ∀ V (n : ℕ), (∀ a ∈ M.G.A, a ∈ LSp (Finsupp.single V (n : ℤ)) → M.G.red a ∈ LSp (Finsupp.single (M.rd V) (n : ℤ))) ∧
    (2 * M.G.genus ≤ n → ∀ b ∈ LSp (Finsupp.single (M.rd V) (n : ℤ)), ∃ a ∈ M.G.A, a ∈ LSp (Finsupp.single V (n : ℤ)) ∧ M.G.red a = b)
def R2 : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F : Type) [Field F] [Algebra ℂ F] (M : Gd p O F), ∀ V, (∀ Q, M.rd Q ≠ M.rd V → ∃ u, IsDiscParameter₃ M V u ∧ ∀ P : HPlace ℂ F, P ≠ Q → u ∈ P.1) ∧ ∀ u, IsDiscParameter₃ M V u →
  (∀ P, M.rd P = M.rd V → ∃ c, O.valuation c < 1 ∧ IsUnif P (u - algebraMap ℂ F c)) ∧ IsUnif V u ∧ ∀ u', IsDiscParameter₃ M V u' → ∃ c, O.valuation c = 1 ∧ Val V (u' / u) c
def N1 : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F F' : Type) [Field F] [Algebra ℂ F] [Field F'] [Algebra ℂ F'] (M : Gd p O F) (i : F →ₐ[ℂ] F'), 0 < dg i → IsFunField ℂ F' ∧
  ∃ s : Finset (ValuationSubring F'), (∀ w, w ∈ s ↔ ValuationSubringLiesOverAlong i M.G.A w) ∧ ∑ w ∈ s, fw i w = dg i ∧ ∀ w ∈ s, 0 < fw i w ∧ HasConstantValueGroup w
def N2 : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F F' : Type) [Field F] [Algebra ℂ F] [Field F'] [Algebra ℂ F'] (M : Gd p O F) (i : F →ₐ[ℂ] F'), 0 < dg i → ∀ S : Set F', (∀ a, a ∈ S ↔ ∀ w, ValuationSubringLiesOverAlong i M.G.A w → a ∈ w) →
  (∃ e : Fin (dg i) → F', (∀ s, e s ∈ S) ∧ ∀ a ∈ S, ∃ b : Fin (dg i) → F, (∀ s, b s ∈ M.G.A) ∧ a = ∑ s, i (b s) * e s) ∧
  (∀ a ∈ S, ∃ b : Fin (dg i) → F, (∀ s, b s ∈ M.G.A) ∧ a ^ dg i = ∑ s, i (b s) * a ^ (s : ℕ)) ∧
  ∀ w, ValuationSubringLiesOverAlong i M.G.A w → ∀ a ∈ w, (∃ s ∈ S, w.valuation s = 1 ∧ s * a ∈ S) ∧
    ∃ s ∈ S, w.valuation (s - a) < 1 ∧ ∀ w', ValuationSubringLiesOverAlong i M.G.A w' → w' ≠ w → w'.valuation s < w'.valuation (p : F')
def GaussRingCoverStatement : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F F' : Type) [Field F] [Algebra ℂ F] [Field F'] [Algebra ℂ F'] (M : Gd p O F) (i : F →ₐ[ℂ] F'), 0 < dg i → ∀ V (V' : HPlace ℂ F') b c, ValuationSubringLiesOverAlong i V.1 V'.1 → IsRegularOverResidueDisc M i (M.rd V) b → Val V' b c →
  ((∀ w, ValuationSubringLiesOverAlong i M.G.A w → b ∈ w) → c ∈ O) ∧ ((∀ w, ValuationSubringLiesOverAlong i M.G.A w → w.valuation b < 1) → O.valuation c < 1)
def DerivationValuationBound₂ : Prop := ∀ (F : Type) [Field F] [Algebra ℂ F] (w : ValuationSubring F) (D : Derivation ℂ F F) (A : Subring F) (n : ℕ) (e : Fin n → F), HasConstantValueGroup w →
  (∀ a ∈ A, a ∈ w ∧ D a ∈ w) → (∀ a ∈ w, ∃ b b' : Fin n → A, w.valuation (∑ s, b s * e s) = 1 ∧ a * ∑ s, b s * e s = ∑ s, b' s * e s) →
  (∀ s, e s ∈ w ∧ ∃ Q : Polynomial A, w.valuation (Polynomial.aeval (e s) Q) < 1 ∧ w.valuation (Polynomial.aeval (e s) Q.derivative) = 1) → ∀ a ∈ w, D a ∈ w
def DlogOfTateClassProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k K K' : Type) [Field k] [Field K] [Algebra k K] [Field K'] [Algebra K K'] [CharP K' p], IsAlgClosed k → IsFunField k K →
  FiniteDimensional K K' → Module.finrank (frobenius K' p).fieldRange K' = p
def GaussRingDivisorStatement : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F F' : Type) [Field F] [Algebra ℂ F] [Field F'] [Algebra ℂ F'] (M : Gd p O F) (i : F →ₐ[ℂ] F'), 0 < dg i → dg i ≤ p + 1 → dg i ≠ p → ∀ D : Derivation ℂ F' F', (∀ a ∈ M.G.A, ∃ b ∈ M.G.A, D (i a) = i b) →
  ∀ w, ValuationSubringLiesOverAlong i M.G.A w → (∀ a ∈ w, (p : F') * D a ∈ w) ∧ ((∀ a ∈ w, D a ∈ w) ∨
    dg i = p + 1 ∧ ResidueFieldBelowIsPowers M i p w ∧ ∃ w' ≠ w, ResidueFieldBelowIsPowers M i 1 w' ∧ ∀ w'', ValuationSubringLiesOverAlong i M.G.A w'' → w'' = w ∨ w'' = w')
def GaussRingDerivationStatement : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F F' : Type) [Field F] [Algebra ℂ F] [Field F'] [Algebra ℂ F'] (M : Gd p O F) (i : F →ₐ[ℂ] F'), 0 < dg i → DegreeLtPrime M → ∃ D : Derivation ℂ F' F', D (i M.x) = 1 ∧ (∀ D' : Derivation ℂ F' F', D' = D' (i M.x) • D) ∧
  (∀ a ∈ M.G.A, ∃ b ∈ M.G.A, D (i a) = i b) ∧ ∀ V u, IsDiscParameter₃ M V u → ∃ b, M.G.A.valuation b = 1 ∧ D (i u) = i b
def DerivationAtUniformizer : Prop := ∀ (F : Type) [Field F] [Algebra ℂ F] (D : Derivation ℂ F F) (V : HPlace ℂ F) (t : F), IsFunField ℂ F → D ≠ 0 → IsUnif V t →
  D t ≠ 0 ∧ ∀ a ∈ V.1, D a / D t ∈ V.1
def K1 : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F : Type) [Field F] [Algebra ℂ F] (M : Gd p O F) (B : ValuationSubring F) (l : ℕ) (f : F) (D : HDiv ℂ F), (∀ c, algebraMap ℂ F c ∈ B ↔ c ∈ O) → B ≠ M.G.A →
  l ≠ 0 → f ≠ 0 → IsDivOf ℂ F f (l • D) → ∃ g, B.valuation (f / g ^ l - 1) < 1
def GaussRingExtensionProperty : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F F' : Type) [Field F] [Algebra ℂ F] [Field F'] [Algebra ℂ F'] (M : Gd p O F) (i : F →ₐ[ℂ] F'), 0 < dg i → ∀ l : ℕ, l.Prime → l ≠ p → IsUnramifiedGaloisLExtension₃ i l → ∃ M' : Gd p O F', (∀ w, ValuationSubringLiesOverAlong i M.G.A w ↔ w = M'.G.A) ∧
  ∀ B : ValuationSubring F', (∀ c, algebraMap ℂ F' c ∈ B ↔ c ∈ O) → B ≠ M'.G.A → ∀ s : F' ≃ₐ[i.fieldRange] F', (∀ a, s a ∈ B ↔ a ∈ B) → s = 1
def L7 : Prop := ∀ (p l : ℕ) (O : ValuationSubring ℂ) (F F₁ K K₁ E : Type) [Field F] [Algebra ℂ F] [Field F₁] [Algebra ℂ F₁] [Field K] [Algebra ℂ K] [Field K₁] [Algebra ℂ K₁]
  [Field E] [Algebra ℂ E] (M : Gd p O F) (M₁ : Gd p O F₁) (i : F →ₐ[ℂ] K) (i₁ : F₁ →ₐ[ℂ] K₁) (j : K →ₐ[ℂ] E) (j₁ : K₁ →ₐ[ℂ] E) (P : Subgroup (E ≃ₐ[ℂ] E)),
  l.Prime → l ≠ p → IsUnramifiedGaloisLExtension₃ i l → IsUnramifiedGaloisLExtension₃ i₁ l → 0 < dg j → dg j < Nat.card P → (∀ s ∈ P, (∀ a, s (j (i a)) = j (i a)) ∧ (∀ a, s (j₁ (i₁ a)) = j₁ (i₁ a)) ∧ ((∀ a, s (j₁ a) = j₁ a) → s = 1)) →
  ∀ w, ValuationSubringLiesOverAlong (j.comp i) M.G.A w → ValuationSubringLiesOverAlong (j₁.comp i₁) M₁.G.A w
def GaussRingCorrespondenceProperty : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F F₁ F' : Type) [Field F] [Algebra ℂ F] [Field F₁] [Algebra ℂ F₁] [Field F'] [Algebra ℂ F'] (M : Gd p O F) (M₁ : Gd p O F₁) (i : F →ₐ[ℂ] F') (i₁ : F₁ →ₐ[ℂ] F'), IsCompatibleUnramifiedCoverPair M M₁ i i₁ → ∀ W₁, {W | ∃ V V₁, ∃ V' : HPlace ℂ F', ValuationSubringLiesOverAlong i V.1 V'.1 ∧ ValuationSubringLiesOverAlong i₁ V₁.1 V'.1 ∧ M.rd V = W ∧ M₁.rd V₁ = W₁}.Finite
def E1 : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F F₁ F' : Type) [Field F] [Algebra ℂ F] [Field F₁] [Algebra ℂ F₁] [Field F'] [Algebra ℂ F'] (M : Gd p O F) (M₁ : Gd p O F₁) (i : F →ₐ[ℂ] F') (i₁ : F₁ →ₐ[ℂ] F'), IsCompatibleUnramifiedCoverPair M M₁ i i₁ → ∀ V' c, IsDiscParameterRatio M M₁ i i₁ V' c → O.valuation (p : ℂ) ≤ O.valuation c ∧
  (O.valuation c < 1 → dg i₁ = p + 1 ∧ ∃ w, ValuationSubringLiesOverAlong i₁ M₁.G.A w ∧ ∀ D : Derivation ℂ F' F', D (i₁ M₁.x) = 1 → D (i M.x) ∉ w)
def E2 : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F F₁ F' : Type) [Field F] [Algebra ℂ F] [Field F₁] [Algebra ℂ F₁] [Field F'] [Algebra ℂ F'] (M : Gd p O F) (M₁ : Gd p O F₁) (i : F →ₐ[ℂ] F') (i₁ : F₁ →ₐ[ℂ] F'), IsCompatibleUnramifiedCoverPair M M₁ i i₁ → (∃ V' c, IsDiscParameterRatio M M₁ i i₁ V' c ∧ O.valuation c < 1) → (∃ V' c, IsDiscParameterRatio M M₁ i i₁ V' c ∧ 1 < O.valuation c) →
  ∃ ρ, IsFrobeniusSemilinear M M₁ ρ ∧ ∀ V V₁ V' c, ValuationSubringLiesOverAlong i V.1 V'.1 → ValuationSubringLiesOverAlong i₁ V₁.1 V'.1 → IsDiscParameterRatio M M₁ i i₁ V' c → c ∈ O → MatchesReducedPlaces M M₁ ρ V V₁
def LF : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F : Type) [Field F] [Algebra ℂ F] (M : Gd p O F) (F₁ : Type) [Field F₁] [Algebra ℂ F₁] (M₁ : Gd p O F₁) ρ V V₁ (n : ℕ), IsFrobeniusSemilinear M M₁ ρ → MatchesReducedPlaces M M₁ ρ V V₁ → 2 * M₁.G.genus ≤ n →
  ∀ a ∈ M.G.A, a ∈ LSp (Finsupp.single V (n : ℤ)) → ∃ a₁ ∈ LSp (Finsupp.single V₁ (n : ℤ)), ∀ P P₁ c, MatchesReducedPlaces M M₁ ρ P P₁ → M.rd P ≠ M.rd V → Val P a c →
    P₁ ≠ V₁ ∧ ∃ c₁ ∈ O, Val P₁ a₁ c₁ ∧ O.valuation (c₁ - c ^ p) < 1
def GaussRingBaseImplication : Prop := P0 → A1
def GaussRingFirstImplication : Prop := P0 → A1 → R1 → AA
def ReductionFirstImplication : Prop := P0 → R1
def ReductionSecondImplication : Prop := P0 → R1 → R2
def GaussRingSixthImplication : Prop := LocalCurveModels.M0 → LocalCurveModels.NoDefect₂ → LocalCurveModels.M1 → N1
def GaussRingSeventhImplication : Prop := P0 → N1 → N2
def GaussRingCoverImplication : Prop := R1 → N1 → GaussRingCoverStatement
def GaussRingDivisorImplication : Prop := P0 → N1 → N2 → DerivationValuationBound₂ → DlogOfTateClassProperty → GaussRingDivisorStatement
def GaussRingThirdImplication : Prop := P0 → DerivationValuationBound₂ → DlogOfTateClassProperty → GaussRingDerivationStatement
def GaussRingEighthImplication : Prop := P0 → R1 → R2 → K1
def GaussRingFourthImplication : Prop := P0 → N1 → K1 → GaussRingExtensionProperty
def GaussRingNinthImplication : Prop := N1 → GaussRingExtensionProperty → L7
def GaussRingFifthImplication : Prop := R1 → R2 → N1 → GaussRingCoverStatement → GaussRingCorrespondenceProperty
def GaussRingTenthImplication : Prop := R1 → R2 → N1 → GaussRingCoverStatement → GaussRingDivisorStatement → GaussRingDerivationStatement → DerivationAtUniformizer → GaussRingCorrespondenceProperty → E1
def GaussRingEleventhImplication : Prop := P0 → R1 → R2 → N1 → GaussRingCoverStatement → GaussRingDivisorStatement → GaussRingDerivationStatement → DerivationAtUniformizer → GaussRingCorrespondenceProperty → E1 → E2
def GaussRingTwelfthImplication : Prop := R1 → LF
end PadicSections.G.ShimuraCanonicalModel
