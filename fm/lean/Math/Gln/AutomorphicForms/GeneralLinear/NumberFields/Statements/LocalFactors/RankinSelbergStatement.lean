import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Pairs

abbrev Mx (n : ℕ) (F : Type) : Type := Fin n → Fin n → F
def Schwartz {X : Type} [TopologicalSpace X] (Φ : X → ℂ) : Prop := IsLocallyConstant Φ ∧ HasCompactSupport Φ

section
variable {F : Type} [NormedField F] {n j : ℕ}
def Unipotent (u : GL (Fin n) F) : Prop := ∀ i k, k ≤ i → u.val i k = if i = k then 1 else 0
def above (u : GL (Fin n) F) : F := ∑ i, ∑ k, if i.val + 1 = k.val then u.val i k else 0
def firstCol (n : ℕ) (c : Fin (j + 1) → F) : Mx n F := fun i k =>
  if k.val = 0 then (if h : i.val < j + 1 then c ⟨i, h⟩ else 0) else if i = k then 1 else 0
def byZero (c : GL (Fin n) F → ℂ) (x : Mx n F) : ℂ := if h : IsUnit (of x) then c h.unit else 0
def weighted (c : GL (Fin n) F → ℂ) (s : ℂ) (x : Mx n F) : ℂ := byZero c x * exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)
def dualWhittaker (W : GL (Fin n) F → ℂ) (g : GL (Fin n) F) : ℂ := byZero (fun h => W h⁻¹) fun k i => g.val i.rev (-k)
def Moderate (c : GL (Fin n) F → ℂ) : Prop := ∃ (C : ℝ) (N : ℕ), ∀ g, ‖c g‖ ≤ C * max ‖of.symm g.val‖ ‖of.symm g⁻¹.val‖ ^ N

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin n) F) V) (ψ : AddChar F ℂ)
def coef (l : Module.Dual ℂ V) (x : V) (g : GL (Fin n) F) : ℂ := l (σ g x)
def coefficients : Set (GL (Fin n) F → ℂ) := {c | ∃ x l, IsOpen {h | σ.dual h l = l} ∧ c = coef σ l x}
def IsFunctional (Λ : Module.Dual ℂ V) : Prop := ∀ u x, Unipotent u → Λ (σ u x) = ψ (above u) * Λ x
def whittakerModel : Set (GL (Fin n) F → ℂ) := {W | ∃ Λ x, IsFunctional σ ψ Λ ∧ W = coef σ Λ x}
structure IsModel (Λ : Module.Dual ℂ V) : Prop where
  smooth (x) : IsOpen {h | σ h x = x}
  finite (U : OpenSubgroup (GL (Fin n) F)) : FiniteDimensional ℂ (Submodule.span ℂ {x | ∀ h ∈ U, σ h x = x})
  whittaker : IsFunctional σ ψ Λ
  injective (x) : coef σ Λ x = 0 → x = 0
  moderate (x) : Moderate (coef σ Λ x)
end

variable [MeasurableSpace F] (μ : Measure F) (ψ : AddChar F ℂ)
structure IsSelfDual (δ : Fˣ) : Prop where
  haar : μ.IsAddHaarMeasure
  small : ∃ t : Fˣ, ‖t.val‖ < 1
  norm (x) : ‖ψ x‖ = 1
  ker (y) : (∀ x, ‖x‖ ≤ 1 → ψ (x * y) = 1) ↔ ‖y‖ ≤ ‖δ.val‖
  ball (a : Fˣ) : μ.real {x | ‖x‖ ≤ ‖a.val‖} = ‖a.val‖ / √‖δ.val‖
def vec (n : ℕ) : Measure (Fin n → F) := Measure.pi fun _ => μ
def mat (l n : ℕ) : Measure (Fin l → Fin n → F) := Measure.pi fun _ => vec μ n
def hatMatrix (Φ : Mx n F → ℂ) (y : Mx n F) : ℂ := ∫ x, Φ x * ψ (of x * of y).trace ∂mat μ n n
def hatVector (Φ : (Fin n → F) → ℂ) (y : Fin n → F) : ℂ := ∫ x, Φ x * ψ (x ⬝ᵥ y) ∂vec μ n
def rankin (j : ℕ) (W : GL (Fin n) F → ℂ) (s : ℂ) : ℂ := ∫ c, weighted W s (firstCol n c) ∂vec μ (j + 1)
def Equal (Φ : Mx n F → ℂ) (c : GL (Fin n) F → ℂ) (j : ℕ) (W : GL (Fin n) F → ℂ) : Prop := ∀ᶠ s in comap re atTop,
  Integrable (Φ * weighted c s) (mat μ n n) ∧ Integrable (weighted W s ∘ firstCol n) (vec μ (j + 1)) ∧ ∫ x, Φ x * weighted c s x ∂mat μ n n = rankin μ j W s
def Agree (Φ : Mx n F → ℂ) (c : GL (Fin n) F → ℂ) (j j' : ℕ) (W : GL (Fin n) F → ℂ) : Prop :=
  Equal μ Φ c j W ∧ Equal μ (hatMatrix μ ψ Φ) (fun h => c h⁻¹) j' (dualWhittaker W)
end

def LocalField : Prop := ∀ (F : Type) [NormedField F] [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F) ψ δ, IsSelfDual μ ψ δ →
  ∀ (n j j' : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin n) F) V) Λ, j + j' + 2 = n → IsModel σ ψ Λ →
    (∀ x, ∃ Φ, Schwartz Φ ∧ ∃ c ∈ coefficients σ, Agree μ ψ Φ c j j' (coef σ Λ x)) ∧ ∀ Φ, Schwartz Φ → ∀ c ∈ coefficients σ, ∃ x, Agree μ ψ Φ c j j' (coef σ Λ x)

attribute [local instance] borelLocal
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ}

def epsilon (P : Isobaric K) (v : Pl K) (s : ℂ) : ℂ := P.rootNumber v * ((q v ^ P.conductor v * radius v ^ P.rank : ℝ) : ℂ) ^ (1 / 2 - s)
def weyl (R : Type) [CommRing R] (n m : ℕ) : Matrix (Fin n) (Fin n) R := of fun i k => if (i.val < m ∧ i = k) ∨ (m ≤ i.val ∧ i.val + k.val + 1 = n + m) then 1 else 0
def sharp (m : ℕ) (W : GeneralLinearAtPlace v n → ℂ) (g : GeneralLinearAtPlace v n) : ℂ := byZero W (of.symm (weyl _ n 0 * g⁻¹.valᵀ * weyl _ n m))
def block (n : ℕ) (h : GeneralLinearAtPlace v m) (x : Fin (n - m - 1) → Fin m → v.adicCompletion K) : LocalMatrix v n := fun i k =>
  if hk : k.val < m then (if hi : i.val < m then h.val ⟨i, hi⟩ ⟨k, hk⟩ else if hj : i.val - m < n - m - 1 then x ⟨_, hj⟩ ⟨k, hk⟩ else 0) else if i = k then 1 else 0
def lastRow (h : GeneralLinearAtPlace v m) (k : Fin m) : v.adicCompletion K := ∑ i, if i.val + 1 = m then h.val i k else 0

section
variable (μ : Measure (v.adicCompletion K)) (ψ : AddChar (v.adicCompletion K) ℂ) (ϖ : (v.adicCompletion K)ˣ)
def IsStandard : Prop := (∀ x, ψ x = psiAt v x) ∧ ∃ δ, IsSelfDual μ ψ δ
def IsRankinQuotient (β : Multiset ℂ) (j : ℕ) (W : GeneralLinearAtPlace v n → ℂ) (F : ℂ → ℂ) : Prop := F ∈ laurent v ∧
  ∀ᶠ s in comap re atTop, Integrable (weighted W s ∘ firstCol n) (vec μ (j + 1)) ∧ F s = eulerFactorPolynomial β (qs v s) * rankin μ j W s
def IsRankinFactor {V : Type} (β : Multiset ℂ) (j : ℕ) (W : V → GeneralLinearAtPlace v n → ℂ) : Prop :=
  (∀ x, ∃ F, IsRankinQuotient μ β j (W x) F) ∧ ∀ F ∈ laurent v, ∃ x, IsRankinQuotient μ β j (W x) F

def left (W : GeneralLinearAtPlace v n → ℂ) (W' : GeneralLinearAtPlace v m → ℂ) (Φ : (Fin m → v.adicCompletion K) → ℂ) (h : GeneralLinearAtPlace v m) : ℂ :=
  byZero W (block n h 0) * W' h * if m = n then Φ (lastRow h) else 1
def rowIntegral (W : GeneralLinearAtPlace v n → ℂ) (h : GeneralLinearAtPlace v m) : ℂ := ∫ x, byZero W (block n h x) ∂mat μ (n - m - 1) m
def right (W : GeneralLinearAtPlace v n → ℂ) (W' : GeneralLinearAtPlace v m → ℂ) (Φ : (Fin m → v.adicCompletion K) → ℂ) (h : GeneralLinearAtPlace v m) : ℂ :=
  rowIntegral μ (sharp m W) h * sharp m W' h * if m = n then hatVector μ ψ Φ (lastRow h) else 1
def twoRho (l : Fin m → ℤ) : ℤ := ∑ i : Fin m, ((m : ℤ) - 1 - 2 * i.val) * l i
def onCell (A : GeneralLinearAtPlace v m → ℂ) (l : Fin m → ℤ) (x : LocalMatrix v m) : ℂ := byZero A fun i k => ϖ.val ^ l i * x i k
def cell (A : GeneralLinearAtPlace v m → ℂ) (l : Fin m → ℤ) : ℂ := (q v : ℂ) ^ twoRho l * ⨍ x in {x : LocalMatrix v m | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1}, onCell ϖ A l x ∂mat μ m m
def power (n : ℕ) (A : GeneralLinearAtPlace v m → ℂ) (s : ℂ) (h : GeneralLinearAtPlace v m) : ℂ := A h * exp ((s - (n - m) / 2) * Real.log ‖h.val.det‖)
def IsRatio (n : ℕ) (β : Multiset ℂ) (A : GeneralLinearAtPlace v m → ℂ) (F : ℂ → ℂ) : Prop := F ∈ laurent v ∧
  ∀ s : ℂ, 0 < s.re → Summable (cell μ ϖ fun h => (‖power n A s h‖ : ℂ)) ∧ F s = eulerFactorPolynomial β (qs v s) * ∑' l, cell μ ϖ (power n A s) l
structure HasFactors (𝒲 : Set (GeneralLinearAtPlace v n → ℂ)) (𝒲' : Set (GeneralLinearAtPlace v m → ℂ)) (β : Multiset ℂ) (ε : ℂ → ℂ) : Prop where
  equation : ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲', ∀ Φ, Schwartz Φ →
    ∃ F F', IsRatio μ ϖ n β (left W W' Φ) F ∧ IsRatio μ ϖ n (β.map conj) (right μ ψ W W' Φ) F' ∧ ∀ s, F' (1 - s) = ε s * F s
  factor : Submodule.span ℂ {F | ∃ W ∈ 𝒲, ∃ W' ∈ 𝒲', ∃ Φ, Schwartz Φ ∧ IsRatio μ ϖ n β (left W W' Φ) F} = laurent v
  dualFactor : Submodule.span ℂ {F | ∃ W ∈ 𝒲, ∃ W' ∈ 𝒲', ∃ Φ, Schwartz Φ ∧ IsRatio μ ϖ n (β.map conj) (right μ ψ W W' Φ) F} = laurent v
end

def Isomorphic {π π' : CuspidalRep K} (c : π.Component v) (c' : π'.Component v) : Prop :=
  ∃ (h : π.n = π'.n) (e : c.V ≃ₗ[ℂ] c'.V), ∀ g x, e (c.σ g x) = c'.σ (h ▸ g) (e x)

structure Free : Prop where
  localField : LocalField
  standard (K : Type) [Field K] [NumberField K] (v : Pl K) : ∃ μ ψ, IsStandard (v := v) μ ψ
  invariant (K : Type) [Field K] [NumberField K] (v : Pl K) (μ ψ ϖ) (m : ℕ) (A : GeneralLinearAtPlace v m → ℂ) (g : GeneralLinearAtPlace v m) : IsStandard μ ψ → Unif v ϖ → (∀ u h, Unipotent u → A (u * h) = A h) →
    IsOpen {k | ∀ h, A (h * k) = A h} → Summable (cell μ ϖ fun h => (‖A h‖ : ℂ)) → HasSum (cell μ ϖ fun h => A (h * g)) (∑' l, cell μ ϖ A l)
  generic (K : Type) [Field K] [NumberField K] (π : CuspidalRep K) (v) (c : π.Component v) (μ ψ) : IsStandard μ ψ →
    ∃ Λ, IsModel c.σ ψ Λ ∧ ∀ Λ', IsFunctional c.σ ψ Λ' → ∃ a : ℂ, Λ' = a • Λ
  factor (K : Type) [Field K] [NumberField K] (π : CuspidalRep K) (v) (c : π.Component v) (μ ψ Λ) (j : ℕ) : IsStandard μ ψ → IsModel c.σ ψ Λ → j + 2 ≤ π.n →
    IsRankinFactor μ (π.roots v) j (coef c.σ Λ) ∧ IsRankinFactor μ ((π.roots v).map conj) j fun x => dualWhittaker (coef c.σ Λ x)

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  tempered (π : CuspidalRep K) (v) (c : π.Component v) (μ ψ ϖ) : IsStandard μ ψ → Unif v ϖ → ∀ W ∈ whittakerModel c.σ ψ, ∀ η > (0 : ℝ), ∀ Ω : Set (GeneralLinearAtPlace v π.n), IsCompact Ω →
    ∃ C : ℝ, ∀ l, ∀ o ∈ Ω, ‖onCell ϖ W l (of.symm o.val)‖ ≤ C * q v ^ (η * ∑ i, |(l i : ℝ)| - twoRho l / 2)
  equation (π : CuspidalRep K) (v) (c : π.Component v) (μ ψ Λ) (j j' : ℕ) (x F F') : IsStandard μ ψ → IsModel c.σ ψ Λ → j + j' + 2 = π.n → IsRankinQuotient μ (π.roots v) j (coef c.σ Λ x) F →
    IsRankinQuotient μ ((π.roots v).map conj) j' (dualWhittaker (coef c.σ Λ x)) F' → ∀ s, F' (1 - s) = epsilon {π} v s * F s
  factors (π π' : CuspidalRep K) (v) (c : π.Component v) (c' : π'.Component v) (μ ψ ϖ) : π'.n ≤ π.n → IsStandard μ ψ → Unif v ϖ → ∃ e : ℂ, c'.σ (-1) = e • 1 ∧
    HasFactors μ ψ ϖ (whittakerModel c.σ ψ) (whittakerModel c'.σ ψ⁻¹) ((tensor {π} {π'}).roots v) fun s => e ^ (π.n - 1) * epsilon (tensor {π} {π'}) v s

structure Group (𝒢 : FieldClass) (L : Langlands) (K : Type) [Field K] [NumberField K] : Prop where
  correspondence (ε : K →+* Qbar) (p : ℕ) [Fact p.Prime] (v) (π π' : CuspidalRep K) (c : π.Component v) (c' : π'.Component v) : L.IsPlace ε p v →
    (L.χ ε {π} ∘ L.fin p = L.χ ε {π'} ∘ L.fin p ↔ Isomorphic c c')

end GeneralLinearForms.MainStatements₂.Pairs
