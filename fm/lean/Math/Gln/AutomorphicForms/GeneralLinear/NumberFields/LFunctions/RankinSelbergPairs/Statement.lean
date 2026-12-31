import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.LocalComponentStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Statement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ}
def whittakerModel {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v n) V) (ψ : AddChar (kv v) ℂ) : Set (GLv v n → ℂ) :=
  {W | ∃ Λ x, (∀ u y, Uni u → Λ (π u y) = ψ (sup 0 u) * Λ y) ∧ W = WeightedShifting.coef π Λ x}
def partialLongWeylElement (R : Type) [CommRing R] (n m : ℕ) : Matrix (Fin n) (Fin n) R := of fun i k => if (i.val < m ∧ i = k) ∨ (m ≤ i.val ∧ i.val + k.val + 1 = n + m) then 1 else 0
def sharp (m : ℕ) (W : GLv v n → ℂ) (g : GLv v n) : ℂ := ex0 W (of.symm (partialLongWeylElement _ n 0 * g⁻¹.valᵀ * partialLongWeylElement _ n m))
def block (n : ℕ) (h : GLv v m) (x : Fin (n - m - 1) → Fin m → kv v) : Mx n (kv v) := fun i k =>
  if hk : k.val < m then (if hi : i.val < m then h.val ⟨i, hi⟩ ⟨k, hk⟩ else if hj : i.val - m < n - m - 1 then x ⟨_, hj⟩ ⟨k, hk⟩ else 0) else if i = k then 1 else 0
variable (v n m) in
structure Datum where
  W : GLv v n → ℂ
  W' : GLv v m → ℂ
  Φ : (Fin m → kv v) → ℂ
def rankinSelbergData (𝒲 : Set (GLv v n → ℂ)) (𝒲' : Set (GLv v m → ℂ)) : Set (Datum v n m) := {d | d.W ∈ 𝒲 ∧ d.W' ∈ 𝒲' ∧ IsLocallyConstant d.Φ ∧ HasCompactSupport d.Φ}

variable (μ : Measure (kv v)) (ψ : AddChar (kv v) ℂ) (ϖ : (kv v)ˣ)
def hat (Φ : (Fin m → kv v) → ℂ) (y : Fin m → kv v) : ℂ := ∫ x, Φ x * ψ (x ⬝ᵥ y) ∂(WeightedShifting.vec μ m)
def rowIntegral (W : GLv v n → ℂ) (h : GLv v m) : ℂ := ∫ x, ex0 W (block n h x) ∂muM μ (n - m - 1) m
def Datum.left (d : Datum v n m) (le : m ≤ n) (h : GLv v m) : ℂ := d.W (up le h) * d.W' h * if m = n then d.Φ (lastRow₄ h) else 1
def Datum.right (d : Datum v n m) (h : GLv v m) : ℂ := rowIntegral μ (sharp m d.W) h * sharp m d.W' h * if m = n then hat μ ψ d.Φ (lastRow₄ h) else 1
def cell (A : GLv v m → ℂ) (l : Fin m → ℤ) : ℂ :=
  (q v : ℂ) ^ twoRhoPairing l * ⨍ x in {x : Mx m (kv v) | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1}, ex0 (fun κ => A (dg (fun i => ϖ ^ l i) * κ)) x ∂muM μ m m
def power (n : ℕ) (A : GLv v m → ℂ) (s : ℂ) (h : GLv v m) : ℂ := A h * exp ((s - (n - m) / 2) * Real.log ‖h.val.det‖)
def zeta (n : ℕ) (A : GLv v m → ℂ) (s : ℂ) : ℂ := ∑' l, cell μ ϖ (power n A s) l
def Converges (n : ℕ) (A : GLv v m → ℂ) : Prop := ∀ s : ℂ, 0 < s.re → Summable (cell μ ϖ fun h => (‖power n A s h‖ : ℂ))
def IsRatio (n : ℕ) (β : Multiset ℂ) (A : GLv v m → ℂ) (F : ℂ → ℂ) : Prop :=
  F ∈ laurent v ∧ Converges μ ϖ n A ∧ ∀ s : ℂ, 0 < s.re → F s = eulerFactorPolynomial β (qs v s) * zeta μ ϖ n A s
structure HasFactors (le : m ≤ n) (𝒟 : Set (Datum v n m)) (β : Multiset ℂ) (ε : ℂ → ℂ) : Prop where
  equation : ∀ d ∈ 𝒟, ∃ F F', IsRatio μ ϖ n β (d.left le) F ∧ IsRatio μ ϖ n (β.map conj) (d.right μ ψ) F' ∧ ∀ s, F' (1 - s) = ε s * F s
  left : Submodule.span ℂ {F | ∃ d ∈ 𝒟, IsRatio μ ϖ n β (d.left le) F} = laurent v
  right : Submodule.span ℂ {F | ∃ d ∈ 𝒟, IsRatio μ ϖ n (β.map conj) (d.right μ ψ) F} = laurent v

def product (f f' : Form K) : Sys K := fun u => ten (FunctorialLifts₂.sat f u) (FunctorialLifts₂.sat f' u)
variable [AdeleTopologyProperties K]
def epsilon (Y : RealIsobaricSum K) (D : (Ad K)ˣ) (v : Pl K) (s : ℂ) : ℂ := EpsilonFactors₂.root Y v * ((q v ^ EpsilonFactors₂.cond Y v * ‖pv v D.val‖ ^ Y.rank : ℝ) : ℂ) ^ (1 / 2 - s)

variable (K)
def Factors : Prop := ∀ (f f' : Form K) (le : f'.n ≤ f.n), Eigen f → Eigen f' → (∃ Y, Has Y (product f f')) ∧
  ∀ Y D (v : Pl K) μ ψ ϖ (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (π : Representation ℂ (GLv v f.n) V) (π' : Representation ℂ (GLv v f'.n) V') i i',
    Has Y (product f f') → IsDif D → IsStandard μ ψ → Unif v ϖ → IsComponent f π i → IsComponent f' π' i' → ∃ e : ℂ, π' (-1) = e • 1 ∧
    HasFactors μ ψ ϖ le (rankinSelbergData (whittakerModel π ψ) (whittakerModel π' ψ⁻¹)) (lr (product f f') v) fun s => e ^ (f.n - 1) * epsilon Y D v s
def Locality (R : Family) : Prop := ∀ (n : ℕ) hn φ φ' hφ hφ' (v : Pl K) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v n) V) i i',
  IsComponent (⟨n, hn, φ, hφ⟩ : Form K) π i → IsComponent (⟨n, hn, φ', hφ'⟩ : Form K) π i' → ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), PlaceOf t v →
    ∀ g ∈ CompletionLanglandsSubgroup t, R t (FunctorialLifts₂.sat ⟨n, hn, φ, hφ⟩) g = R t (FunctorialLifts₂.sat ⟨n, hn, φ', hφ'⟩) g
def Injectivity (R : Family) : Prop := ∀ (n : ℕ) hn φ φ' hφ hφ' (v : Pl K) (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (π : Representation ℂ (GLv v n) V) (π' : Representation ℂ (GLv v n) V') i i' (p : Nat.Primes) (t : K →+* PadicAlgCl p),
  IsComponent (⟨n, hn, φ, hφ⟩ : Form K) π i → IsComponent (⟨n, hn, φ', hφ'⟩ : Form K) π' i' → PlaceOf t v →
  (∀ g ∈ CompletionLanglandsSubgroup t, R t (FunctorialLifts₂.sat ⟨n, hn, φ, hφ⟩) g = R t (FunctorialLifts₂.sat ⟨n, hn, φ', hφ'⟩) g) → Nonempty (π.Equiv π')
def Correspondence (R : Family) : Prop := ∀ (n : ℕ) hn φ φ' hφ hφ' (v : Pl K) (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (π : Representation ℂ (GLv v n) V) (π' : Representation ℂ (GLv v n) V') i i' (p : Nat.Primes) (t : K →+* PadicAlgCl p),
  IsComponent (⟨n, hn, φ, hφ⟩ : Form K) π i → IsComponent (⟨n, hn, φ', hφ'⟩ : Form K) π' i' → PlaceOf t v →
  ((∀ g ∈ CompletionLanglandsSubgroup t, R t (FunctorialLifts₂.sat ⟨n, hn, φ, hφ⟩) g = R t (FunctorialLifts₂.sat ⟨n, hn, φ', hφ'⟩) g) ↔ Nonempty (π.Equiv π'))
def Result : Prop := ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K], Factors K ∧ ∀ R : Family, IsRec R → LiftsRec K R → Correspondence K R
def Final : Prop := (∃ R : Family, IsRec R) ∧ ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K], Factors K ∧ ∀ R : Family, IsRec R → Correspondence K R

end GeneralLinearForms.Pairs
