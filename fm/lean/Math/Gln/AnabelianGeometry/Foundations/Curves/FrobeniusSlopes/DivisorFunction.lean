import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.Model
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.SlopeFiniteness
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.UnramifiedGeometricCurve
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Part06

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂

section
variable {ka K k L O B : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra k L] [CommRing O] [CommRing B] [Algebra O B] (U : Set (PadicSections.B.HPlace k L)) (c : GeometricCurveData ka K k L)
def onD (T : Finset U) (E : PadicSections.B.HDiv ka K) (F : (U → ℕ) → O) (s : PadicSections.B.LSp E) : O :=
  if (s : K) ≠ 0 ∧ ∀ x, (dvF ka (s : K) + E) (c.bl x) ≠ 0 → ∃ h : x ∈ U, (⟨x, h⟩ : U) ∉ T then F fun z => ((dvF ka (s : K) + E) (c.bl z)).toNat else 0
def HasFlatPowerSumsAndTwist (M : TwistedRootModel O U B) (tw : U → O) (n : ℕ) : Prop := ∀ (η : ℚ) (T₁ : Finset U), 0 < η → (∀ z ∈ T₁, M.pe z ∣ n) → ∃ b : ℕ, ∀ (X : Finset U) (E : PadicSections.B.HDiv ka K), 0 ≤ E.deg →
  (X = ∅ ∨ ∃ z, ∀ y, y ∈ X ↔ ∃ i, M.fr^[n * i] z = y) → IsIntegralCharacterCombination M.π b (onD U c ∅ E fun D => ∏ᶠ z, (∏ i ∈ Finset.range n, tw (M.fr^[i] z)) ^ D z) ∧
  ∀ h (e d m j : ℕ), (∀ z ∉ T₁ ∪ X, h ∈ M.rg z) → M.HasLinearDegreeGrowthModUniformizer e d h → d + e ≤ (M.p ^ M.f) ^ m → j ≤ M.N * n * E.deg.toNat → ∃ g, IsIntegralCharacterCombination M.π (M.N * (m + n * X.card) + 2 * j + ⌈η * E.deg⌉₊ + b) g ∧
    ∀ s, M.π ^ j ∣ g s - onD U c (T₁ ∪ X) E (fun D => ∑ᶠ z, (D z : O) * M.ev z h) s
end
def MdX : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (S : Finset (PadicSections.B.HPlace ka K)) (p f N : ℕ) (O K₀ k₁ : Type) [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Field K₀] [Algebra O K₀]
  [Field k₁] [IsAlgClosed k₁] [Algebra k k₁] (π ζ : O) [IsAdicComplete (Ideal.span {π}) O] (r : O →+* k₁) (y : k₁), p.Prime → Nat.card ka = p ^ f → Irreducible π → r π = 0 → Function.Surjective r →
  IsPrimitiveRoot ζ p → Associated ((p : O) ^ f) (π ^ N) → Transcendental k y → ∃ (S' : Finset (PadicSections.B.HPlace ka K)) (t : K) (U : Set (PadicSections.B.HPlace k L)) (B : Type) (_ : CommRing B) (_ : Algebra O B)
    (M : TwistedRootModel O U B) (tw : U → O), S ⊆ S' ∧ U = {x | c.bl x ∉ S'} ∧ Transcendental ka t ∧ M.π = π ∧ M.p = p ∧ M.f = f ∧ M.N = N ∧ M.ModelRingsAndDegrees K₀ ∧ (∀ z : U, (M.fr z : PadicSections.B.HPlace k L) = c.fr z ∧ M.ev z 1 = 1 ∧
      algebraMap K L t ∈ z.1.1 ∧ r (tw z) = algebraMap k k₁ (vl z.1 (algebraMap K L t)) - y ∧ (∀ h ∈ M.rg z, ∀ h' ∈ M.rg z, M.ev z (h * h') = M.ev z h * M.ev z h') ∧
      ∀ h ∈ M.rg (M.fr z), M.F h ∈ M.rg z ∧ M.ev z (M.F h) = M.ev (M.fr z) h) ∧ (∀ h, ∃ e d, M.HasLinearDegreeGrowthModUniformizer e d h) ∧
    ∀ (n : ℕ) (ka' K' : Type) [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka' k] [Algebra K' L] (c' : GeometricCurveData ka' K' k L) g' K0' om', 0 < n → Nat.card ka' = p ^ (f * n) → PadicSections.B.IsFunField ka' K' →
      c'.IsGeometricCurve g' K0' om' → (∀ x, c'.φ x = c.φ^[n] x) → HasFlatPowerSumsAndTwist U c' M tw n
def E1 : Prop := ∀ (I R : Type) [CommRing R] (dg : I → ℕ) (α β u v : I → R), EulerProductAndPowerSums.Adm dg → ∀ (S : ((I →₀ ℕ) → R) → PowerSeries R) (T : (I → R) → (ℕ → R) → PowerSeries R),
  (∀ F n, PowerSeries.coeff n (S F) = ∑ᶠ D ∈ {D : I →₀ ℕ | (D.sum fun i m => m * dg i) = n}, (D.prod fun i m => AffineCurveCorrespondences.hs (α i + β i) (α i * β i) m) * F D) →
  (∀ w a n, PowerSeries.coeff n (T w a) = ∑ᶠ (i : I) (_ : 0 < n ∧ dg i ∣ n), a (n / dg i) * (α i ^ (n / dg i) + β i ^ (n / dg i)) * w i) →
  (S fun D => D.sum fun i m => m * u i) = S 1 * T u 1 ∧ (S fun D => (D.sum fun i m => m * u i) * D.sum fun i m => m * v i) = S 1 * (T u 1 * T v 1 + T (u * v) Nat.cast)
def ScGOf : Prop := Aut → V1N → CoeffConditionMonotoneInPlaces → BC0 → BCw → CzE → CzU → MdX → E1 → SlopeModelStatement → ScG

end FrobeniusSlopes
end G
end PadicSections
