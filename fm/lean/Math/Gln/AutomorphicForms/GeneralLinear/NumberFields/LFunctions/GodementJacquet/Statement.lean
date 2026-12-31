import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Statement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet

variable {K : Type} [Field K] [NumberField K]
abbrev GLv (v : Pl K) (n : ℕ) : Type := GL (Fin n) (v.adicCompletion K)
def laurent (v : Pl K) : Submodule ℂ (ℂ → ℂ) := Submodule.span ℂ (Set.range fun (j : ℤ) (s : ℂ) => qs v s ^ j)

section
variable {v : Pl K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
structure IsComponent (f : Form K) (π : Representation ℂ (GLv v f.n) V) (i : V →ₗ[ℂ] G K f.n → ℂ) : Prop where
  irr : π.IsIrreducible
  comm : ∀ h x g, i (π h x) g = i x (g * finitePlaceEmbedding v h)
  cl : ∀ x, x ≠ 0 → InCuspidalClass f (i x)

def SmoothVector (π : Representation ℂ (GLv v n) V) (x : V) : Prop := IsOpen {h | π h x = x}
def IsAdmissible (π : Representation ℂ (GLv v n) V) : Prop :=
  (∀ x, SmoothVector π x) ∧ ∀ U : OpenSubgroup (GLv v n), FiniteDimensional ℂ (Submodule.span ℂ {x | ∀ h ∈ U, π h x = x})
def IsUnitarizable (π : Representation ℂ (GLv v n) V) : Prop := ∃ b : InnerProductSpace.Core ℂ V, ∀ h x y, b.inner (π h x) (π h y) = b.inner x y
def coeffs (π : Representation ℂ (GLv v n) V) : Set (GLv v n → ℂ) := {c | ∃ (x : V) (l : Module.Dual ℂ V), SmoothVector π.dual l ∧ c = fun h => l (π h x)}
def dualCoeffs (π : Representation ℂ (GLv v n) V) : Set (GLv v n → ℂ) := {c | (fun h => c h⁻¹) ∈ coeffs π}

def integrand (Φ : Mx n (v.adicCompletion K) → ℂ) (c : GLv v n → ℂ) (s : ℂ) (x : Mx n (v.adicCompletion K)) : ℂ :=
  ex0 c x * Φ x * exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)
def IsQuotient (μ : Measure (v.adicCompletion K)) (β : Multiset ℂ) (Φ : Mx n (v.adicCompletion K) → ℂ) (c : GLv v n → ℂ) (F : ℂ → ℂ) : Prop :=
  F ∈ laurent v ∧ ∀ s : ℂ, ((n : ℝ) + 1) / 2 ≤ s.re → Integrable (integrand Φ c s) (muM μ n n) ∧ F s = eulerFactorPolynomial β (qs v s) * ∫ x, integrand Φ c s x ∂muM μ n n
def IsLFactor (C : Set (GLv v n → ℂ)) (β : Multiset ℂ) : Prop := (0 : ℂ) ∉ β ∧ ∀ (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure],
  (∀ Φ ∈ TsF (v.adicCompletion K) n, ∀ c ∈ C, ∃ F, IsQuotient μ β Φ c F) ∧
  Submodule.span ℂ {F | ∃ Φ ∈ TsF (v.adicCompletion K) n, ∃ c ∈ C, IsQuotient μ β Φ c F} = laurent v

def transform (μ : Measure (v.adicCompletion K)) (Φ : Mx n (v.adicCompletion K) → ℂ) (y : Mx n (v.adicCompletion K)) : ℂ :=
  ∫ x, Φ x * psi (ev v (of x * of y).trace) ∂muM μ n n
def overSelfDual (μ : Measure (v.adicCompletion K)) (D : (Ad K)ˣ) (n : ℕ) : ℝ := (μ.real {x | ‖x‖ ≤ 1} * √‖pv v D.val‖) ^ (n * n)
def IsEpsilon (C : Set (GLv v n → ℂ)) (β : Multiset ℂ) (a : ℤ) (w : ℂ) : Prop := ∀ (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] D, IsDif D →
  ∀ Φ ∈ TsF (v.adicCompletion K) n, ∀ c ∈ C, ∃ F F', IsQuotient μ β Φ c F ∧ IsQuotient μ (β.map conj) (transform μ Φ) (fun h => c h⁻¹) F' ∧
    ∀ s : ℂ, F' (1 - s) = overSelfDual μ D n * w * ((q v ^ a * ‖pv v D.val‖ ^ n : ℝ) : ℂ) ^ (1 / 2 - s) * F s
end

variable (K)
structure Components : Prop where
  ne (f : Form K) : Eigen f → ∃ φ, InCuspidalClass f φ
  ex (f : Form K) (v : Pl K) φ : InCuspidalClass f φ → ∃ V : Submodule ℂ (G K f.n → ℂ), V ≤ spn {v} φ ∧ ∃ π : Representation ℂ (GLv v f.n) V, IsComponent f π V.subtype
  adm (f : Form K) (v : Pl K) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v f.n) V) i : IsComponent f π i → IsAdmissible π ∧ IsUnitarizable π
  uniq (f : Form K) (v : Pl K) (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (π : Representation ℂ (GLv v f.n) V)
    (π' : Representation ℂ (GLv v f.n) V') i i' : IsComponent f π i → IsComponent f π' i' → Nonempty (π.Equiv π')
structure GodementJacquetLFactors : Prop where
  cusp (f : Form K) (v : Pl K) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v f.n) V) i : IsComponent f π i → ∀ β,
    (IsLFactor (coeffs π) β ↔ β = lr (FunctorialLifts₂.sat f) v) ∧ (IsLFactor (dualCoeffs π) β ↔ β = (lr (FunctorialLifts₂.sat f) v).map conj)
  sum (Y : RealIsobaricSum K) γ v : Has Y γ → lr γ v = ∑ i, lr (FunctorialLifts₂.sat (Y.f i)) v
def EpsilonFactors [AdeleTopologyProperties K] : Prop := ∀ (f : Form K) (v : Pl K) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v f.n) V) i, IsComponent f π i →
  ∀ a w, IsEpsilon (coeffs π) (lr (FunctorialLifts₂.sat f) v) a w ↔ (a, w) = EpsilonFactors₂.epsilonExponentAndRootNumber v f

def Free : Prop := ∀ (K : Type) [Field K] [NumberField K], Components K ∧ GodementJacquetLFactors K
def Result : Prop := Free ∧ ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K], EpsilonFactors K

end GeneralLinearForms.GodementJacquetLocalFactors
