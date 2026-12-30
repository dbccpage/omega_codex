import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.UnconditionalSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.Statement

open MeasureTheory Topology Matrix Polynomial
open scoped ComplexConjugate ENNReal NNReal Classical Pointwise

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.NoTransfers (nrm)

section
variable {G G' Λ M : Type} [Group G] [Group G'] [Group Λ] [Zero M] [SMul ℝ≥0 M] (e : G →* G') (τ : G' →* G') (r : ℕ)
def M0 (f : G → M) (f' : G' → M) (γ : G) : Prop := (∀ x, f (x⁻¹ * γ * x) = 0) ∧ ∀ y, IsConj (e γ) (nrm τ y r) → f' y = 0
def M1 (C : Set G') (a : G' → ℝ≥0) (f : G → M) (f' : G' → M) (γ : G) (p : G') : Prop := Commute p (e γ) ∧ nrm τ p r = e γ ∧
  (∀ x, ∀ c ∈ C, f' ((e x * c)⁻¹ * p * τ (e x * c)) = a c • f (x⁻¹ * γ * x)) ∧ ∀ g, f' (g⁻¹ * p * τ g) ≠ 0 → ∃ x, ∃ c ∈ C, g = e x * c
def TestFunctionsMatchAt (Q : G' → Prop) (C : Set G') (a : G' → ℝ≥0) (f : G → M) (f' : G' → M) (γ : G) : Prop :=
  M0 e τ r f f' γ ∨ ∃ p, Q p ∧ M1 e τ r C a f f' γ p
structure Cell [TopologicalSpace G'] (C : Set G') (a : G' → ℝ≥0) : Prop where
  one : 1 ∈ C
  cpt : IsCompact C
  cl : ∀ x, ∀ c ∈ C, ∀ c' ∈ C, e x * c ∈ C → e x * c' ∈ C
  inv : ∀ x, ∀ c ∈ C, a (e x * c) = a c
  cont : ContinuousOn a (Set.range e * C)
  pos : a 1 ≠ 0
  nhd : Set.range e * C ∈ 𝓝 1
variable [MeasurableSpace G]
def kf (j : Λ →* G) (m : Measure G) (h l : G → ℂ) (x x' : G) : ℂ := ∫ g, h g * ker j l (x * g⁻¹) x' ∂m
def trc (j : Λ →* G) (m : Measure G) (D : Set G) (s : G → G) (h l : G → ℂ) (p : G) : ℂ := ∫ x in D, kf j m h l x (s x * p) ∂m
def HasKernelTypes (j : Λ →* G) (h w : G → ℂ) : Prop := ∀ κ c, (∀ x y, ker j h (x * κ) y = conj c * ker j h x y) → ∀ g, w (g * κ) = c * w g
end

def St_orb : Prop := ∀ (G G' : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LocallyCompactBorelGroup G']
  (m : Measure G) (m' : Measure G') (e : G →* G') (C : Set G') (a : G' → ℝ≥0), m.IsHaarMeasure → m.IsMulRightInvariant → m'.IsHaarMeasure →
  IsClosedEmbedding e → Cell e C a → ∃ c₀ : ℝ≥0, c₀ ≠ 0 ∧ ∀ (Λ Λ' X X' I : Type) [Group Λ] [Group Λ'] [Countable Λ] [Countable Λ'] [Countable X] [Countable X']
    [MulAction Λ X] [MulAction Λ' X'] (j : Λ →* G) (j' : Λ' →* G') (D : Set G) (D' : Set G') (i : Λ →* Λ') (b : I → X) (b' : I → X')
    (Φ : X → G → ℝ≥0∞) (Φ' : X' → G' → ℝ≥0∞), Exact j D → Exact j' D' → (∀ l, j' (i l) = e (j l)) → (∀ y, Measurable (Φ y)) → (∀ y, Measurable (Φ' y)) →
    (∀ l y x, Φ (l • y) (j l * x) = Φ y x) → (∀ l y x, Φ' (l • y) (j' l * x) = Φ' y x) →
    (∀ p q (l : Λ), l • b p = b q → p = q) → (∀ p q (l : Λ'), l • b' p = b' q → p = q) →
    (∀ y x, Φ y x ≠ 0 → ∃ (p : I) (l : Λ), l • b p = y) → (∀ y x, Φ' y x ≠ 0 → ∃ (p : I) (l : Λ'), l • b' p = y) →
    (∀ p (l' : Λ'), l' • b' p = b' p ↔ ∃ l, l • b p = b p ∧ i l = l') →
    (∀ p, ∃ t : G', (∀ l, l • b p = b p → Commute t (e (j l))) ∧ (∀ x, ∀ c ∈ C, Φ' (b' p) (t * (e x * c)) = a c • Φ (b p) x) ∧
      ∀ g, Φ' (b' p) (t * g) ≠ 0 → ∃ x, ∃ c ∈ C, g = e x * c) →
    ∫⁻ g in D', ∑' y, Φ' y g ∂m' = c₀ * ∫⁻ x in D, ∑' y, Φ y x ∂m

def St_spec : Prop := Two fun G G' _ _ _ _ _ _ _ _ _ _ j j' m D => ∀ (H : Type) [Group H] (ι : H →* G) (ι' : H →* G') (τ : Monoid.End G') (r n : ℕ) m' D' h
  (h' l' : Fin n → G' → ℂ) (P : G) (P' : G') (φ : G → ℂ) (ζ c : ℂ), 0 < r → τ ^ r = 1 → Continuous τ → (∀ δ, ∃ δ', τ (j' δ) = j' δ') →
  Side j m D h → (∀ i, Side j' m' D' (h' i) ∧ Side j' m' D' (l' i)) → Splits ι φ ι h →
  (∀ i, ∀ a < r, Splits ι φ (MonoidHom.comp (τ ^ a) ι') (h' i) ∧ Splits ι φ (MonoidHom.comp (τ ^ a) ι') (l' i)) →
  (∀ a < r, ∀ y, Commute P' ((τ ^ a) (ι' y)) ∧ (0 < a → ∀ y', Commute (ι' y') ((τ ^ a) (ι' y)))) →
  (∀ y, h (P * y * P⁻¹) = h y) → Auto j φ → (∃ g, ∫ y, h y * φ (g * y) ∂m ≠ 0) → ζ ≠ 0 → c ≠ 0 →
  (∀ w, Auto j w → HasKernelTypes j h w → Like ι φ ι w → ∀ g, w (g * P) = ζ * w g) →
  (∀ y, ∫ x in D', ∑ i, kf j' m' (h' i) (l' i) x (τ x * (P' * ι' y)) ∂m' = c * trc j m D id h h (P * ι y)) →
  ∃ w ≠ 0, Auto j' w ∧ (∃ i, HasKernelTypes j' (h' i) w) ∧ ∀ a < r, Like ι φ (MonoidHom.comp (τ ^ a) ι') w

def Comp {R : Type} [CommRing R] {m : ℕ} (γ : Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ a b : Fin m, b.val + 1 < m → γ a b = if a.val = b.val + 1 then 1 else 0
structure St_comp : Prop where
  memAdjoinOfCommute : ∀ (R : Type) [CommRing R] (m : ℕ) (γ x : Matrix (Fin m) (Fin m) R), Comp γ → Commute x γ → x ∈ Algebra.adjoin R {γ}
  last : ∀ (R : Type) [CommRing R] (m : ℕ) (γ : Matrix (Fin m) (Fin m) R), Comp γ → ∀ a b : Fin m, b.val + 1 = m → γ a b = -γ.charpoly.coeff a
  conjugation₂ : ∀ (K : Type) [Field K] (m : ℕ) (x : GL (Fin m) K), Irreducible x.val.charpoly → ∃ g, Comp (g⁻¹ * x * g).val

end GeneralLinearForms.TwistedTrace
