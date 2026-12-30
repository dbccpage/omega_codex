import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
def vf {A : Type} [CommRing A] (p : ℕ) (γ : A) : A[X] := (X - X ^ p) ^ 2 + X ^ (2 * p + 1) + C γ
def IsOrdinaryHyperellipticPolynomial {p : ℕ} [Fact p.Prime] (g : ℕ) (f : (unitBallValuationSubring₂ p)[X]) : Prop := ∀ (k : Type) [Field k] (φ : unitBallValuationSubring₂ p →+* k) f', Function.Surjective φ → f' = f.map φ → f'.Separable ∧ f'.eval 0 ≠ 0 ∧
  ∀ P Q c : k[X], c ≠ 0 → P.natDegree < g → 2 * P * c ^ p = 2 * derivative Q * f' + Q * derivative f' → P = 0
def V1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ γ : unitBallValuationSubring₂ p, R.PadicElementCondition γ.1 ∧ IsOrdinaryHyperellipticPolynomial p (vf p γ)
def V2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (g : ℕ) (f : (unitBallValuationSubring₂ p)[X]) (x w s : F) L, p ≠ 2 → g ≠ 0 → f.IsMonicOfDegree (2 * g + 1) → IsOrdinaryHyperellipticPolynomial g f → Transcendental (Qb p) x → Algebra.IsAlgebraic (Qb p)⟮x⟯ F →
  w ^ 2 = aeval x (f.map (unitBallValuationSubring₂ p).subtype) → L = (Qb p)⟮x, w⟯ → s = w * x⁻¹ ^ (g + 1) → ∃ (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F), IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) ∧ D x = 1 ∧ Gd v D L x ∧ G.HasNoExactRegularForm v D L ∧
    ReducesToRegularForm v D L w⁻¹ ∧ (∀ N : Subfield (Qb p), (∀ i, (f.coeff i).1 ∈ N) → ∀ z ∈ N⟮x, w⟯, ∃ c ∈ N, v z = ‖c‖) ∧ ∃ W, IsSpecialFibrePoint₂ p v W ∧ s ∈ ModelLocalRing L x W ∧ IsParameterAt L W s ∧ IsCanonicalMapRamifiedAt v D L W s ∧ W.valuation (w⁻¹ / D s) = W.valuation s ^ (2 * g - 2)
def V3 : Prop := G.ForAllValuedTowersWithCoordinate fun p _ _ T v D x => IsTowerFrame T v D x ⊤ → ∀ u ∈ fx (Qb p) T.af ⊤, ReducesToRegularForm v D (fx _ T.af ⊤) (D u / u) → ∃ y, y ^ p ∈ fx (Qb p) T.af ⊤ ∧ v (p * D y / y - D u / u) < 1
def V4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (f : (unitBallValuationSubring₂ p)[X]) (b : Qb p), p ≠ 2 → f.Monic → IsOrdinaryHyperellipticPolynomial g f → (∀ i, (f.coeff i).1 ∈ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.maxUnramified p) → aeval b f = 0 → b ∈ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.maxUnramified p
def OfT : Prop := V1 → V2 → V3 → V4 → CurveMembersStatement
end ProPGrothendieck.CurveTowers.V
