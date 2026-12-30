import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.TestData

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

structure GeometricCurveData (ka K k L : Type) [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra k L] where
  (φ : L →ₐ[k] L) (fr : B.HPlace k L → B.HPlace k L) (bl : B.HPlace k L → B.HPlace ka K) (K0 : B.HDiv k L) (om : (B.HPlace k L → L) →ₗ[k] k) (C : L →ₗ[k] L)
section
variable {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] (c : GeometricCurveData ka K k L)
def GeometricCurveData.IsGeometricCurve (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka) : Prop := B.IsFunField k L ∧ (∀ a, algebraMap K L (algebraMap ka K a) = algebraMap k L (algebraMap ka k a)) ∧
  Subfield.closure (Set.range (algebraMap K L) ∪ Set.range (algebraMap k L)) = ⊤ ∧ (∀ f, c.φ (algebraMap K L f) = algebraMap K L f ^ Nat.card ka) ∧
  (∀ x, (c.fr x).1 = x.1.comap (c.φ : L →+* L) ∧ (c.bl x).1 = x.1.comap (algebraMap K L) ∧ c.K0 x = K0 (c.bl x)) ∧ Function.Bijective c.fr ∧ WeilDifferentialData k L g c.K0 c.om ∧
  (∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, c.om (fun x => algebraMap K L (ξ (c.bl x))) = algebraMap ka k (om ξ)) ∧
  ∀ f, ∀ ξ ∈ PadicSections.K.RepartitionSpace k L, c.om (c.C f • ξ) = c.om (f • fun x => c.φ (ξ (c.fr x)))
def vl (x : B.HPlace k L) (f : L) : k := Classical.epsilon fun a => x.1.valuation (f - algebraMap k L a) < 1
def GeometricCurveData.SectionNormAtPlace (pi : B.HPlace ka K → Kˣ) (E : B.HDiv k L) {R J : Type} [CommRing R] [Algebra k R] [Fintype J] (r : J → R) (h : J → L) (v : B.HPlace ka K) : R :=
  ∏ᶠ (x : B.HPlace k L) (_ : c.bl x = v), ∑ j, vl x (h j * algebraMap K L (pi v : K) ^ (E x - Nat.card ka * E (c.fr x))) • r j
end
def ForAllGeometricCurves (P : ∀ (ka K k L : Type) [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] (_ : GeometricCurveData ka K k L) (_ : ℤ) (_ : B.HPlace ka K → Kˣ), Prop) : Prop :=
  ∀ (ka K k L : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k] [IsAlgClosed k] [Field L] [Algebra ka k] [Algebra.IsAlgebraic ka k] [Algebra k L] [Algebra K L] c g K0 om pi,
    B.IsFunField ka K → WeilDifferentialData ka K g K0 om → (∀ V, B.IsUnif V (pi V : K)) → GeometricCurveData.IsGeometricCurve c g K0 om → P ka K k L c g pi
def CzE : Prop := ∀ (ka K k : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k] [IsAlgClosed k] [Algebra ka k] [Algebra.IsAlgebraic ka k] g K0 om,
  B.IsFunField ka K → WeilDifferentialData ka K g K0 om → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra K L) (c : GeometricCurveData ka K k L), c.IsGeometricCurve g K0 om
def CzL : Prop := ForAllGeometricCurves fun ka _ k L _ _ _ _ _ _ _ _ c _ _ => (∀ h f, c.C (c.φ h * f) = h * c.C f) ∧ ∀ (x : B.HPlace k L) (f : L) (n : ℤ), Og x f (-c.K0 x - Nat.card ka * n) → Og (c.fr x) (c.C f) (-c.K0 (c.fr x) - n)
def TraceFormulaModP : Prop := ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ pi => ∀ (Bd : Finset (B.HPlace ka K)) (E D : B.HDiv k L) (R J : Type) [CommRing R] [Algebra k R] [Fintype J] (r : J → R) (h : J → L) (n : ℕ)
  (b : Module.Basis (Fin n) k (B.LSp (c.K0 + D))) (M : J → Matrix (Fin n) (Fin n) k), Bd.Nonempty → (∀ x, c.bl x ∉ Bd → D x = -E x ∧ ∀ j, Og x (h j) (Nat.card ka * E (c.fr x) - E x)) →
  (∀ x, c.bl x ∈ Bd → ∀ j, Og x (h j) (D x + 1 - Nat.card ka * D (c.fr x))) → 0 < D.deg → (∀ j i, c.C (h j * b i) = ∑ a, M j a i • (b a : L)) → ∀ m : ℕ,
  (∑ j, r j • (M j).map (algebraMap k R)).charpolyRev.coeff m = ∑ᶠ (d : B.HDiv ka K) (_ : 0 ≤ d ∧ d.deg = m ∧ ∀ v ∈ Bd, d v = 0), ∏ v ∈ d.support, c.SectionNormAtPlace pi E r h v ^ (d v).toNat
def G0 : Prop := ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ pi => ∀ (M : Finset (B.HPlace ka K)) (χ : Ide ka K →* kˣ), IsHecke M χ → (∀ v ∈ M, v.deg = 1) → ∃ (H : L) (E : B.HDiv k L), H ≠ 0 ∧
  (∀ x, (c.bl x ∈ M → E x = 0 ∧ 0 ≤ dvF k H x ∧ dvF k H x < max 1 (Nat.card ka - 1 : ℤ) ∧ ∀ u, IsLocU (c.bl x) u → (χ u : k) * vl x (algebraMap K L (ideleComponentFamily u (c.bl x))) ^ dvF k H x = 1) ∧
    (c.bl x ∉ M → dvF k H x = Nat.card ka * E (c.fr x) - E x)) ∧ ∀ v ∉ M, c.SectionNormAtPlace pi E (fun _ : Unit => (1 : k)) (fun _ => H) v = χ (piE pi (Finsupp.single v 1))

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
