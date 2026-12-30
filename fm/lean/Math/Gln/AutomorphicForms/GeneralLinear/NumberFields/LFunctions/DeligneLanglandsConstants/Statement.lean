import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.InjectivityStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] {p : Nat.Primes}
def Weil (t : K →+* PadicAlgCl p) : Subgroup (WeilGroup p) := ⨅ x, MulAction.stabilizer (WeilGroup p) (t x)
def onWeil (t : K →+* PadicAlgCl p) (F : LG p → ℂ) (w : Weil t) : ℂ := F (w.1, 1)
def normPow (t : K →+* PadicAlgCl p) (y : ℝ) (w : Weil t) : ℂ := exp (-(y * WeilGroup.deg w.1 * Real.log (p : ℕ) : ℝ) * I)
def induce (t' : E →+* PadicAlgCl p) (t : K →+* PadicAlgCl p) (σ : Weil t' → ℂ) : Weil t → ℂ :=
  Automorphic.ind (H := (Weil t').subgroupOf (Weil t)) fun w => σ ⟨w.1.1, w.2⟩

def Corresponds [Algebra K E] (l : Gal(E/K) →* ℂ) (χ : (Ad K)ˣ →* ℂ) : Prop :=
  IsChar χ ∧ ∀ᶠ Q : Pl E in cofinite, ∀ σ, IsFr Q (Ideal.absNorm (Q.under (𝓞 K)).asIdeal) σ → IsUnramifiedWithValueAt χ (Q.under (𝓞 K)) (l σ)
def IsArtinMap (t : K →+* PadicAlgCl p) (v : Pl K) (a : Weil t →ₜ* (kv v)ˣ) : Prop := PlaceOf t v ∧
  ∀ (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (l : Gal(N/K) →* ℂ) χ (e : N →+* PadicAlgCl p) (w : Weil t) (σ : Gal(N/K)),
    Corresponds l χ → e.comp (algebraMap K N) = t → (∀ x, e (σ x) = w.1 • e x) → cu χ v (a w) = l σ
def IsTate {v : Pl K} (ξ : (kv v)ˣ →ₜ* Circle) (z : Circle) : Prop := ∃ (μ : Measure (kv v)) (D : (Ad K)ˣ) (c : (kv v)ˣ), μ.IsAddHaarMeasure ∧ IsDif D ∧
  ((∀ x : (kv v)ˣ, ‖x.val‖ = 1 → ξ x = 1) → ‖c.val‖ = ‖pv v D.val‖) ∧
  ∃ r > (0 : ℝ), ∫ x in {x : kv v | ‖x‖ = ‖c.val‖}, (if h : x = 0 then 0 else conj (ξ (Units.mk0 x h) : ℂ)) * psi (ev v x) ∂μ = r * (z : ℂ)

abbrev Constants : Type 1 := ∀ {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (t : K →+* PadicAlgCl p), AddChar (Weil t → ℂ) Circle
structure IsDeligneLanglands (ε : Constants) : Prop where
  tate : ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (t : K →+* PadicAlgCl p) v a (ξ : (kv v)ˣ →ₜ* Circle) z,
    IsArtinMap t v a → (IsTate ξ z ↔ z = ε t fun w => ξ (a w))
  ind : ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] (p : Nat.Primes) (t : K →+* PadicAlgCl p) (t' : E →+* PadicAlgCl p) d (σ σ' : Weil t' → ℂ),
    Weil t' ≤ Weil t → Automorphic.IsChar d σ → Automorphic.IsChar d σ' → ε t (induce t' t (σ - σ')) = ε t' (σ - σ')
def monodromy (Q : ℝ) (β : Multiset ℂ) : ℂ := (β.map fun z : ℂ => (-z / ‖z‖) ^ ⌊-2 * Real.logb Q ‖z‖⌋₊).prod
def factor (ε : Constants) (t : K →+* PadicAlgCl p) (v : Pl K) (F : LG p → ℂ) (β : Multiset ℂ) (y : ℝ) : ℂ :=
  ε t (onWeil t F * normPow t y) * monodromy (q v) (β.map (· * qs v (y * I)))

variable (K)
def ClassField : Prop := ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v, PlaceOf t v → (∃! a, IsArtinMap t v a) ∧ ∀ a, IsArtinMap t v a →
  Function.Surjective a ∧ (∀ w, ‖(a w).val‖ = ((p : ℕ) : ℝ) ^ (-WeilGroup.deg w.1)) ∧ ∀ l : Weil t →ₜ* Circle, ∃ ξ : (kv v)ˣ →ₜ* Circle, ξ.comp a = l
def Compatible (R : Family) : Prop := ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v a (f : Form K) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v f.n) V) i,
  IsArtinMap t v a → IsComponent f π i →
  (∀ ρ : Param (CompletionLanglandsSubgroup t) f.n, (∀ g, (ρ g).val.trace = R t (FunctorialLifts₂.sat f) g) → ∀ g : CompletionLanglandsSubgroup t, π (blockScalarDiagonal f.n (a ⟨g.1.1, g.2⟩)) = (ρ g).val.det • 1) ∧
  (∀ ξ : (kv v)ˣ →ₜ* Circle, ∃ φ hφ, ∃ (π' : Representation ℂ (GLv v f.n) V) (i' : _), IsComponent (⟨f.n, f.pos, φ, hφ⟩ : Form K) π' i' ∧
    (∀ h, π' h = (ξ (GeneralLinearGroup.det h) : ℂ) • π h) ∧ ∀ (w : Weil t) c, R t (FunctorialLifts₂.sat ⟨f.n, f.pos, φ, hφ⟩) (w.1, c) = R t (FunctorialLifts₂.sat f) (w.1, c) * ξ (a w)) ∧
  ∃ φ hφ, ∃ (V' : Submodule ℂ (G K f.n → ℂ)) (π' : Representation ℂ (GLv v f.n) V'), IsComponent (⟨f.n, f.pos, φ, hφ⟩ : Form K) π' V'.subtype ∧
    coeffs π' = dualCoeffs π ∧ ∀ g ∈ CompletionLanglandsSubgroup t, R t (FunctorialLifts₂.sat ⟨f.n, f.pos, φ, hφ⟩) g = R t (FunctorialLifts₂.sat f) g⁻¹
def GodementJacquetIsobaricEpsilonFactors [AdeleTopologyProperties K] (R : Family) (ε : Constants) : Prop := ∀ (Y : RealIsobaricSum K) γ D (p : Nat.Primes) (t : K →+* PadicAlgCl p) v (y : ℝ), Has Y γ → IsDif D → PlaceOf t v →
  Pairs.epsilon Y D v (1 / 2 + y * I) = factor ε t v (R t γ) (lr γ v) y
def OfPairs (R : Family) (ε : Constants) : Prop := ∀ (f f' : Form K) (le : f'.n ≤ f.n) (p : Nat.Primes) (t : K →+* PadicAlgCl p) v μ ψ ϖ (V V' : Type)
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (π : Representation ℂ (GLv v f.n) V) (π' : Representation ℂ (GLv v f'.n) V') i i',
  PlaceOf t v → IsStandard μ ψ → Unif v ϖ → IsComponent f π i → IsComponent f' π' i' → let F := R t (FunctorialLifts₂.sat f) * R t (FunctorialLifts₂.sat f')
  ∃ (e : ℂ) (β : Multiset ℂ), ∃ P ∈ laurent v, π' (-1) = e • 1 ∧ HasArtinLFactor t v F β ∧ (∀ y : ℝ, P (1 / 2 + y * I) = factor ε t v F β y) ∧
    Pairs.HasFactors μ ψ ϖ le (Pairs.rankinSelbergData (Pairs.whittakerModel π ψ) (Pairs.whittakerModel π' ψ⁻¹)) β fun s => e ^ (f.n - 1) * P s
def Rigid (ε : Constants) : Prop := ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v d (σ : Weil t → ℂ), PlaceOf t v → Automorphic.IsChar d σ →
  (∀ ε' : Constants, IsDeligneLanglands ε' → ε' t σ = ε t σ) ∧ ∃ k : ℤ, ∀ y : ℝ, (ε t (σ * normPow t y) : ℂ) = qs v (y * I) ^ k * ε t σ

def EndClass : Prop := (∀ (p : Nat.Primes) (H : Subgroup (WeilGroup p)), IsOpen (H : Set (WeilGroup p)) → H.FiniteIndex →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (t : E →+* PadicAlgCl p), Weil t = H) ∧
  ∀ (K : Type) [Field K] [NumberField K], ClassField K ∧ ∀ R : Family, GoodFieldModel.GoodField K → GoodFieldModel.IsRecAt K R → Compatible K R
def EndConstants : Prop := ∃ ε : Constants, IsDeligneLanglands ε ∧ ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K], Rigid K ε ∧
  ∀ R : Family, GoodFieldModel.GoodField K → GoodFieldModel.IsRecAt K R → GodementJacquetIsobaricEpsilonFactors K R ε ∧ OfPairs K R ε

end GeneralLinearForms.Deligne
