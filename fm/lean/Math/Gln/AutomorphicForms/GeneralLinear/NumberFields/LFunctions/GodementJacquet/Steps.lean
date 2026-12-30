import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.LocalEquationUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.IwahoriConstants

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
open GeneralLinearForms.EpsilonFactors₂ (eul')

section
variable {K : Type} [Field K] [NumberField K] (v : Pl K)
def SmallRoots (β : Multiset ℂ) : Prop := ∀ z ∈ β, z ≠ 0 ∧ ‖z‖ ^ 2 < q v
structure LaurentRingRules : Prop where
  mem F : F ∈ laurent v ↔ ∃ (N : ℕ) (P : ℂ[X]), ∀ s, qs v s ^ N * F s = P.eval (qs v s)
  mul : ∀ F ∈ laurent v, ∀ F' ∈ laurent v, F * F' ∈ laurent v
  bar : ∀ F ∈ laurent v, (fun s => conj (F (conj s))) ∈ laurent v ∧ (fun s => F (1 - s)) ∈ laurent v
  euler β : (fun s => eulerFactorPolynomial β (qs v s)) ∈ laurent v ∧ (fun s => eul' v β (qs v s)) ∈ laurent v
  same (σ : ℝ) : ∀ F ∈ laurent v, ∀ F' ∈ laurent v, (∀ s : ℂ, σ < s.re → F s = F' s) → F = F'
  bezout β : SmallRoots v β → ∃ A ∈ laurent v, ∃ B ∈ laurent v, ∀ s, A s * eulerFactorPolynomial β (qs v s) + B s * eul' v β (qs v s) = 1
  dvd (β β' : Multiset ℂ) : (0 : ℂ) ∉ β → ∀ F ∈ laurent v, (∀ s, eulerFactorPolynomial β' (qs v s) = F s * eulerFactorPolynomial β (qs v s)) → β ≤ β'

variable {v} {n : ℕ} (μ : Measure (v.adicCompletion K))
def BoundedLevel (c : GLv v n → ℂ) : Prop := (∃ t ≠ 0, HasLevelAlong v (MonoidHom.id _) t c) ∧ ∃ C, ∀ h, ‖c h‖ ≤ C
def shell (Φ : Mx n (v.adicCompletion K) → ℂ) (c : GLv v n → ℂ) (e : ℤ) : ℂ := LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e Φ) c 1
structure ZetaSeriesRules (Φ : Mx n (v.adicCompletion K) → ℂ) (c : GLv v n → ℂ) : Prop where
  ex (β : Multiset ℂ) : (∀ᶠ e : ℤ in atTop, ∑ i ∈ Finset.range (β.card + 1), (eulerPolynomial₃ β).coeff i * qe v n 0 (-(i : ℤ)) * shell μ Φ c (e - i) = 0) → ∃ F, IsQuotient μ β Φ c F
  rep β F (N : ℕ) (P : ℂ[X]) : IsQuotient μ β Φ c F → (∀ s, qs v s ^ N * F s = P.eval (qs v s)) → LocalZetaFunction.Rep v n (shell μ Φ c) P (X ^ N * eulerPolynomial₃ β)
  val β F (P Q : ℂ[X]) : IsQuotient μ β Φ c F → LocalZetaFunction.Rep v n (shell μ Φ c) P Q → ∀ s, Q.eval (qs v s) * F s = P.eval (qs v s) * eulerFactorPolynomial β (qs v s)
structure ZetaQuotientRules (β : Multiset ℂ) (Φ : Mx n (v.adicCompletion K) → ℂ) (c : GLv v n → ℂ) (F : ℂ → ℂ) : Prop where
  uniq F' : IsQuotient μ β Φ c F' → F' = F
  add c' F' : IsQuotient μ β Φ c' F' → IsQuotient μ β Φ (c + c') (F + F')
  smul (a : ℂ) : IsQuotient μ β Φ (a • c) (a • F) ∧ IsQuotient μ β (a • Φ) c (a • F)
  bar : IsQuotient μ (β.map conj) (star Φ) (star c) fun s => conj (F (conj s))
  move (h : GLv v n) (j : ℤ) : ‖h.val.det‖ = q v ^ j →
    IsQuotient μ β (fun x => Φ (of.symm (of x * h.val))) (fun g => c (g * h)) fun s => qs v (((n : ℂ) - 1) / 2) ^ j * qs v s ^ j * F s
def ballVolume (n : ℕ) (r : ℝ) : ℝ := (r * μ.real {x | ‖x‖ ≤ 1}) ^ (n * n)
structure MatrixFourierRules (n : ℕ) (D : (Ad K)ˣ) (t : v.adicCompletion K) : Prop where
  mean (H : Type) [Group H] (j : GLv v n →* H) φ : HasLevelAlong v j t φ → ∀ (e : ℤ) g, LocalMatrixIntegral μ j (restrictToDetValuation e (BallIndicator v t (of.symm 1))) φ g = if e = 0 then ballVolume μ n ‖t‖ * φ g else 0
  small : ConjTransposeFourierTransform v μ (BallIndicator v t (of.symm 1)) = fun y => ballVolume μ n ‖t‖ * TruncatedTraceCharacter₂ v n (‖pv v D.val‖ / ‖t‖) y
  large : ConjTransposeFourierTransform v μ (TruncatedTraceCharacter₂ v n (‖pv v D.val‖ / ‖t‖)) = fun y => if ‖y - of.symm 1‖ ≤ ‖t‖ then (ballVolume μ n (‖pv v D.val‖ / ‖t‖) : ℂ) else 0
  flat (Φ : Mx n (v.adicCompletion K) → ℂ) y : transform μ Φ y = conj (ConjTransposeFourierTransform v μ Φ (-y))

variable [AdeleTopologyProperties K] {V : Type} [AddCommGroup V] [Module ℂ V] (f : Form K) (π : Representation ℂ (GLv v f.n) V) (i : V →ₗ[ℂ] G K f.n → ℂ)
def coef (x y : V) (h : GLv v f.n) : ℂ := TranslatedInnerProduct (i (π h x)) (i y) 1
structure LocalModelRules : Prop where
  inj : Function.Injective i
  range x : x ≠ 0 → LinearMap.range i = spn {v} (i x)
  level x (t : v.adicCompletion K) : x ≠ 0 → t ≠ 0 → ∃ (S : Finset (Pl K)) (M : (Ad K)ˣ), IsModulus₂ S M ∧ Lev Set.univ M (i x) ∧ ‖pv v M.val‖ < 1 ∧ ‖pv v M.val‖ ≤ ‖t‖ ∧ IsSimpleVector v M (i x)
  basis : ∀ U ∈ 𝓝 (1 : GLv v f.n), ∃ M : (Ad K)ˣ, PrincipalCongruenceSubgroup₉ v f.n (pv v M.val) ⊆ U
  adm : IsAdmissible π
structure MatrixCoefficientRules : Prop where
  form : ∃ b : InnerProductSpace.Core ℂ V, (∀ x y, b.inner y x = TranslatedInnerProduct (i x) (i y) 1) ∧ ∀ h x y, b.inner (π h x) (π h y) = b.inner x y
  riesz (l : Module.Dual ℂ V) : SmoothVector π.dual l ↔ ∃ y, ∀ x, l x = TranslatedInnerProduct (i x) (i y) 1
  mem c : c ∈ coeffs π ↔ ∃ x y, c = coef f π i x y
  bounded x y : BoundedLevel (coef f π i x y)
  inv x y h : coef f π i x y h⁻¹ = conj (coef f π i y x h)
  shells (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] x e : ∀ Φ ∈ TsF (v.adicCompletion K) f.n,
    ∃ x', i x' = LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Φ) (i x) ∧ ∀ y, shell μ Φ (coef f π i x y) e = TranslatedInnerProduct (i x') (i y) 1
def HasGamma (j : ℤ) (C : ℂ) : Prop := ∃ c P Q, HasScalarZetaCoefficients v μ f c ∧ LocalZetaFunction.Rep v f.n c P Q ∧ EpsilonFactors₂.Loc.Rel v P Q (Local.lr (FunctorialLifts₂.sat f) v) j C
structure FactorProperties (β : Multiset ℂ) : Prop where
  factor : IsLFactor (coeffs π) β
  test (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] j C D (t : v.adicCompletion K) x y : HasGamma μ f j C → IsDif D → t ≠ 0 → ‖t‖ < 1 → x ≠ 0 → HasLevelAlong v (finitePlaceEmbedding v) t (i x) →
    IsQuotient μ β (BallIndicator v t (of.symm 1)) (coef f π i x y) (fun s => TranslatedInnerProduct (i x) (i y) 1 * ballVolume μ f.n ‖t‖ * eulerFactorPolynomial β (qs v s)) ∧
    IsQuotient μ β (TruncatedTraceCharacter₂ v f.n (‖pv v D.val‖ / ‖t‖)) (coef f π i x y) fun s => TranslatedInnerProduct (i x) (i y) 1 * C * qs v s ^ j * eul' v β (qs v s)
def Diagonal (β : Multiset ℂ) : Prop := ∀ (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] j C D, HasGamma μ f j C → IsDif D →
  ‖C‖ ^ 2 = overSelfDual μ D f.n ^ 2 * q v ^ j ∧ ∀ x, x ≠ 0 → ∀ Φ ∈ TsF (v.adicCompletion K) f.n, ∀ F F', IsQuotient μ β Φ (coef f π i x x) F →
    IsQuotient μ β (ConjTransposeFourierTransform v μ Φ) (coef f π i x x) F' → ∀ s, (overSelfDual μ D f.n : ℂ) ^ 2 * F s = C * qs v s ^ j * conj (F' (1 - conj s))
end

variable (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K]
def St_laurent : Prop := ∀ v : Pl K, LaurentRingRules v
def St_series : Prop := ∀ (v : Pl K) (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] n, ∀ Φ ∈ TsF (v.adicCompletion K) n, ∀ c, BoundedLevel c → ZetaSeriesRules μ Φ c
def St_quotient : Prop := ∀ (v : Pl K) n, (∀ (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] β Φ (c : GLv v n → ℂ) F, IsQuotient μ β Φ c F → ZetaQuotientRules μ β Φ c F) ∧
  ∀ (C : Set (GLv v n → ℂ)) β, IsLFactor C β → (∀ β', IsLFactor C β' → β' = β) ∧ IsLFactor {c | star c ∈ C} (β.map conj)
def St_fourier : Prop := ∀ (v : Pl K) (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] n D t, IsDif D → t ≠ 0 → ‖t‖ < 1 → MatrixFourierRules μ n D t
def St_model : Prop := ∀ (f : Form K) (v : Pl K) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v f.n) V) i, IsComponent f π i → Eigen f ∧ LocalModelRules f π i
def St_coeffs : Prop := ∀ (f : Form K) (v : Pl K) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v f.n) V) i, IsComponent f π i → MatrixCoefficientRules f π i
def St_components : Prop := Components K
def St_roots : Prop := ∀ v : Pl K, (∀ (Y : RealIsobaricSum K) γ, Local.Has Y γ → Local.lr γ v = ∑ i, Local.lr (FunctorialLifts₂.sat (Y.f i)) v) ∧ ∀ f : Form K, Eigen f →
  SmallRoots v (Local.lr (FunctorialLifts₂.sat f) v) ∧ (∃ o, HasRationalZetaIntegral v f o ∧ ∀ z ≠ 0, o z ≤ (Local.lr (FunctorialLifts₂.sat f) v).count z) ∧
  ∀ (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure], ∃ j, ∃ C ≠ 0, HasGamma μ f j C
def St_factor : Prop := GodementJacquetLFactors K ∧ ∀ (f : Form K) (v : Pl K) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v f.n) V) i, IsComponent f π i →
  FactorProperties f π i (Local.lr (FunctorialLifts₂.sat f) v)
def St_diagonal : Prop := ∀ (f : Form K) (v : Pl K) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v f.n) V) i, IsComponent f π i →
  Diagonal f π i (Local.lr (FunctorialLifts₂.sat f) v)
def St_epsilon : Prop := EpsilonFactors₂.LocalDataRules K → EpsilonFactors K

end GeneralLinearForms.GodementJacquetLocalFactors
