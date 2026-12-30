import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.SeriesAndEntireFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.DirichletAnalysis

abbrev Sys (k : Type) [Field k] [NumberField k] : Type := Pl k → Multiset ℂ
abbrev PlaceExponentPair (k : Type) [Field k] [NumberField k] : Type := Pl k × ℕ+

structure CuspFormTheory : Type 1 where
  Cusp : ∀ {k : Type} [Field k] [NumberField k], Finset (Pl k) → Sys k → Prop
def satakeSystemTheory : CuspFormTheory := ⟨fun S a => ∃ f, Par f S a⟩

def exteriorSquareParameters (a : Multiset ℂ) : Multiset ℂ := (a.powersetCard 2).map Multiset.prod
def sym2 (a : Multiset ℂ) : Multiset ℂ := a.map (· ^ 2) + exteriorSquareParameters a
def asP (a : Multiset ℂ) (x y : ℂ) : Multiset ℂ := (sym2 a).map (· * x) + (exteriorSquareParameters a).map (· * y)

section
variable {k : Type} [Field k] [NumberField k]

def EqOff (S : Finset (Pl k)) (a b : Sys k) : Prop := ∀ v ∉ S, a v = b v
def EqAlmostEverywhere (a b : Sys k) : Prop := ∀ᶠ v in cofinite, a v = b v
def ch (e : Pl k → ℂ) : Sys k := fun v => {e v}
def one : Sys k := fun _ => {1}
def cj (a : Sys k) : Sys k := fun v => (a v).map conj
def det (a : Sys k) : Sys k := fun v => {(a v).prod}
def tw (a : Sys k) (e : Pl k → ℂ) : Sys k := fun v => (a v).map (· * e v)
def dbl (γ : Sys k) (κ : Pl k → ℂ) : Sys k := fun v => γ v + tw γ κ v
def Small (S : Finset (Pl k)) (n : ℕ) (γ : Sys k) : Prop := ∀ v ∉ S, (γ v).card ≤ n ∧ ∀ z ∈ γ v, ‖z‖ ≤ q v
def IsLev (S : Finset (Pl k)) (a : Sys k) (l : ℝ) : Prop := ∀ v ∉ S, IsGreatest {x | ∃ z ∈ a v, ‖z‖ = x} (q v ^ l)
def Terms (S : Finset (Pl k)) (a b : Sys k) (m : Multiset (ℝ × Sys k)) : Prop :=
  ∀ v ∉ S, ten (a v) (b v) = m.bind fun x => (x.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ))
def ProdOff (Θ : CuspFormTheory) (S : Finset (Pl k)) : Prop := ∀ a b : Sys k, Θ.Cusp S a → Θ.Cusp S b →
  ∃ m, (∀ x ∈ m, Θ.Cusp S x.2) ∧ Terms S a b m

def Qp (p : PlaceExponentPair k) : ℝ := q p.1 ^ (p.2 : ℕ)
def ps (i : ℕ) (a : Sys k) (p : PlaceExponentPair k) : ℂ := ((a p.1).map (· ^ (i * (p.2 : ℕ)))).sum
def lw (S : Finset (Pl k)) (f : PlaceExponentPair k → ℂ) (p : PlaceExponentPair k) : ℂ := if p.1 ∈ S then 0 else f p * (Real.log (q p.1) : ℝ)
def HasSimplePoleOnLogDerivSeries (I : Set ℝ) (S : Finset (Pl k)) (f : PlaceExponentPair k → ℂ) (a : ℂ) : Prop := PoleOn Qp I (lw S f) a
def lg (S : Finset (Pl k)) : ℝ := 1 + ∑ v ∈ S, Real.log (q v)
def leg (α : 𝓞 k) (v : Pl k) : ℂ := if α ∈ v.asIdeal then 0 else if ∃ x : 𝓞 k, x ^ 2 - α ∈ v.asIdeal then 1 else -1

variable (k' : Type) [Field k'] [NumberField k'] [Algebra k k']

def res (a : Sys k) : Sys k' := fun w => (a (w.under (𝓞 k))).map (· ^ w.asIdeal.inertiaDeg (𝓞 k))
def characterBaseChange (e : Pl k → ℂ) : Pl k' → ℂ := fun w => e (w.under (𝓞 k)) ^ w.asIdeal.inertiaDeg (𝓞 k)
def Split (v : Pl k) : Prop := ∃ w w' : Pl k', w ≠ w' ∧ (∀ x : Pl k', x.under (𝓞 k) = v ↔ x = w ∨ x = w') ∧
  w.asIdeal.inertiaDeg (𝓞 k) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 k) = 1
def Inert (v : Pl k) : Prop := ∃ w : Pl k', (∀ x : Pl k', x.under (𝓞 k) = v ↔ x = w) ∧ w.asIdeal.inertiaDeg (𝓞 k) = 2
def QuadLaw (κ : Pl k → ℂ) (T : Finset (Pl k)) : Prop := ∀ v ∉ T, (κ v = 1 ∧ Split k' v) ∨ (κ v = -1 ∧ Inert k' v)
variable {k'} in
def Over (S : Finset (Pl k)) (S' : Finset (Pl k')) : Prop := ∀ w : Pl k', w ∈ S' ↔ w.under (𝓞 k) ∈ S
def WeakQuadraticLift (Θ : CuspFormTheory) : Prop := ∀ (S : Finset (Pl k)) (a : Sys k), Θ.Cusp S a → ∃ (S'' : Finset (Pl k')) (m : Multiset (ℝ × Sys k')),
  (∀ x ∈ m, Θ.Cusp S'' x.2) ∧ ∀ w ∉ S'', res k' a w = m.bind fun x => (x.2 w).map (· * ((q w ^ x.1 : ℝ) : ℂ))
end

namespace CuspFormTheory
variable (Θ : CuspFormTheory) (k : Type) [Field k] [NumberField k]

def Chr : Prop := (∀ (α : 𝓞 k) (S : Finset (Pl k)), (∀ v, 2 * α ∈ v.asIdeal → v ∈ S) → Θ.Cusp S (ch (leg α))) ∧
  ∀ (m : ℕ) (χ : DirichletCharacter ℂ m) (S : Finset (Pl k)), m ≠ 0 → (∀ v, (m : 𝓞 k) ∈ v.asIdeal → v ∈ S) →
    Θ.Cusp S (ch fun v => χ (Ideal.absNorm v.asIdeal))
structure CuspClosureRules : Prop where
  mono : ∀ (S S' : Finset (Pl k)) a, S ⊆ S' → Θ.Cusp S a → Θ.Cusp S' a
  congr : ∀ (S : Finset (Pl k)) a b, EqOff S a b → Θ.Cusp S a → Θ.Cusp S b
  one : ∀ S : Finset (Pl k), Θ.Cusp S one
  cj : ∀ (S : Finset (Pl k)) a, Θ.Cusp S a → Θ.Cusp S (cj a)
  det : ∀ (S : Finset (Pl k)) a, Θ.Cusp S a → Θ.Cusp S (det a)
  tw : ∀ (S : Finset (Pl k)) a e, Θ.Cusp S a → Θ.Cusp S (ch e) → Θ.Cusp S (tw a e)
  pow : ∀ (S : Finset (Pl k)) e (i : ℕ), Θ.Cusp S (ch e) → Θ.Cusp S (ch fun v => e v ^ i)
  card : ∀ (S : Finset (Pl k)) a, Θ.Cusp S a → ∃ n, 0 < n ∧ ∀ v ∉ S, (a v).card = n
  nrm : ∀ (S : Finset (Pl k)) a, Θ.Cusp S a → ∀ v ∉ S, ‖(a v).prod‖ = 1 ∧ ∀ z ∈ a v, z ≠ 0
  uni : ∀ (S : Finset (Pl k)) a, Θ.Cusp S a → ∀ v ∉ S, (a v).map (·⁻¹) = (a v).map conj ∧ ∀ z ∈ a v, ‖z‖ ^ 2 < q v

def CuspidalRiemannHypothesis : Prop := ∀ (S : Finset (Pl k)) (a : Sys k) (L : ℂ → ℂ), Θ.Cusp S a → IsEuler S (fun v => eulerFactorPolynomial (a v)) L →
  MeromorphicOn L {s | 1 / 2 < s.re} → ∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ L s → L s ≠ 0
def G3 : Prop := ∀ (S : Finset (Pl k)) (a b : Sys k), Θ.Cusp S a → Θ.Cusp S b → ∃ (H : ℂ → ℂ) (u : ℝ) (m : ℕ),
  DifferentiableOn ℂ H {s | 0 < s.re} ∧ (∀ s : ℂ, 1 ≤ s.re → H s ≠ 0) ∧
  IsEuler S (fun v => eulerFactorPolynomial (ten (a v) (SatakeSystemBackground.cj b v))) (fun s => H s / (s - 1 - u * I) ^ m) ∧
  ((m = 1 ∧ EqOff S b (SatakeSystemBackground.tw a fun v => qs v (u * I))) ∨ (m = 0 ∧ ¬ EqOff S a b))
def B1 : Prop := ∀ (S₁ : Finset (Pl k)) (a : Sys k), Θ.Cusp S₁ a → ∀ (r : ℕ) (R : ℝ), 0 < r → 1 < R → ∃ C : ℝ, ∀ S ⊇ S₁,
  ∀ e : Pl k → ℂ, Θ.Cusp S (ch e) → (∀ v ∉ S, e v ^ r = 1) → (¬ ∃ u : ℝ, EqOff S (SatakeSystemBackground.tw a e) (ch fun v => qs v (u * I))) →
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L {s | 0 < s.re} ∧ IsEuler S (fun v => eulerFactorPolynomial (SatakeSystemBackground.tw a e v)) L ∧
      ∀ s : ℂ, 1 / R < s.re → ‖s‖ < R → ‖L s‖ ≤ Real.exp (C * lg S)
variable (k' : Type) [Field k'] [NumberField k'] [Algebra k k']
def G5 : Prop := ∀ (κ l : Pl k → ℂ) (S : Finset (Pl k)) (S' : Finset (Pl k')) (a : Sys k), QuadLaw k' κ S → Over S S' →
  Θ.Cusp S (ch κ) → Θ.Cusp S a → Θ.Cusp S' (res k' a) → Θ.Cusp S (ch l) → Θ.Cusp S' (ch (characterBaseChange k' l)) → ∀ ε : Bool,
    ∃ (u : ℝ) (m : ℕ) (H : ℂ → ℂ), AnalyticOnNhd ℂ H {s | 1 ≤ s.re} ∧ (∀ s : ℂ, 1 ≤ s.re → H s ≠ 0) ∧
      IsEuler S (fun v => eulerFactorPolynomial (if ε then asP (a v) (l v) (l v * κ v) else asP (a v) (l v * κ v) (l v)))
        fun s => H s / (s - 1 - u * I) ^ m
def B2 : Prop := ∃ S₀ : Finset (Pl k), ∀ S₁ ⊇ S₀, ∀ (κ l : Pl k → ℂ) (S₁' : Finset (Pl k')) (a : Sys k), QuadLaw k' κ S₁ →
  Over S₁ S₁' → Θ.Cusp S₁ (ch κ) → Θ.Cusp S₁ a → Θ.Cusp S₁' (res k' a) → Θ.Cusp S₁ (ch l) → ∃ u : ℝ, ∀ (r : ℕ) (R : ℝ), 0 < r →
  1 < R → ∃ C : ℝ, ∀ S ⊇ S₁, ∀ e : Pl k → ℂ, Θ.Cusp S (ch e) → (∀ v ∉ S, e v ^ r = 1) → ∀ ε : Bool, ∃ H : ℂ → ℂ,
    DifferentiableOn ℂ H {s | 0 < s.re} ∧ (∀ s : ℂ, 1 / R < s.re → ‖s‖ < R → ‖H s‖ ≤ Real.exp (C * lg S)) ∧
    IsEuler S (fun v => eulerFactorPolynomial (if ε then asP (a v) (l v * e v) (l v * e v * κ v) else asP (a v) (l v * e v * κ v) (l v * e v)))
      fun s => H s / (s - 1 - u * I)

structure Ok : Prop where
  api : ∀ (k : Type) [Field k] [NumberField k], Θ.CuspClosureRules k
  g3 : ∀ (k : Type) [Field k] [NumberField k], Θ.G3 k
structure GrowthBounds : Prop where
  b1 : ∀ (k : Type) [Field k] [NumberField k], Θ.B1 k
  b2 : ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'], Module.finrank k k' = 2 → Θ.B2 k k'
structure Deep : Prop where
  rh : Θ.CuspidalRiemannHypothesis k
  growth_bound : Θ.GrowthBounds
end CuspFormTheory

def HasUniformConjugation (K : Type) [Field K] : Prop := ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = conj (φ x)
def Fine {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) : Prop := ∀ [IsCMField k], ∀ v ∉ S,
  v.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield k)) = 1 ∧
    ∀ w : Pl k, w.under (𝓞 (maximalRealSubfield k)) = v.under (𝓞 (maximalRealSubfield k)) → w ∉ S
structure Tower (F : Type) [Field F] [NumberField F] : Type 1 where
  K2 : Type
  K4 : Type
  [f2 : Field K2]
  [n2 : NumberField K2]
  [f4 : Field K4]
  [n4 : NumberField K4]
  [a2 : Algebra F K2]
  [a4 : Algebra K2 K4]
  [u2 : IsUnramifiedAtInfinitePlaces F K2]
  [u4 : IsUnramifiedAtInfinitePlaces K2 K4]
  r2 : Module.finrank F K2 = 2
  r4 : Module.finrank K2 K4 = 2
  th : Pl F → ℂ
  T : Finset (Pl F)
  T2 : Finset (Pl K2)
  liesOverTower : Over T T2
  law2 : QuadLaw K2 (fun v => th v ^ 2) T
  law4 : QuadLaw K4 (characterBaseChange K2 th) T2
  cj : HasUniformConjugation F → HasUniformConjugation K4
  fine : Fine T ∧ Fine T2
attribute [instance] Tower.f2 Tower.n2 Tower.f4 Tower.n4 Tower.a2 Tower.a4 Tower.u2 Tower.u4

section
variable {F : Type} [Field F] [NumberField F]

namespace Tower
variable (τ : Tower F)
def Lifts (Θ : CuspFormTheory) : Prop := WeakQuadraticLift (k := F) τ.K2 Θ ∧ WeakQuadraticLift (k := τ.K2) τ.K4 Θ
end Tower

structure ClosedCuspFamily (Θ : CuspFormTheory) (S : Finset (Pl F)) : Type 1 where
  B : Type
  cnt : Countable B
  sys : B → Sys F
  cusp : ∀ c, Θ.Cusp S (sys c)
  inj : ∀ c d, EqOff S (sys c) (sys d) → c = d
  o : B
  o_eq : EqOff S (sys o) one
  dual : B → B
  dual_eq : ∀ c, EqOff S (sys (dual c)) (cj (sys c))
  dets : ∀ c, ∃ ω, EqOff S (sys ω) (det (sys c))
  prods : ∀ c d, ∃ m : Multiset (ℝ × B), Terms S (sys c) (sys d) (m.map fun x => (x.1, sys x.2))

abbrev PS (S : Finset (Pl F)) : Type := {p : PlaceExponentPair F // p.1 ∉ S}

namespace ClosedCuspFamily
variable {Θ : CuspFormTheory} {S : Finset (Pl F)} (C : ClosedCuspFamily Θ S)
def Tm (c d : C.B) (m : Multiset (ℝ × C.B)) : Prop := Terms S (C.sys c) (C.sys d) (m.map fun x => (x.1, C.sys x.2))
def fn (x : ℝ × C.B) (p : PS S) : ℂ := ((Qp p.1 ^ x.1 : ℝ) : ℂ) * ps 1 (C.sys x.2) p.1
end ClosedCuspFamily

structure LiftingHypotheses₂ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] : Prop where
  ok : Θ.Ok
  chr : Θ.Chr F
  lifts : ∀ τ : Tower F, τ.Lifts Θ
  as : ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'], Module.finrank k k' = 2 → Θ.G5 k k'
  characterHypothesis : ∀ (k : Type) [Field k] [NumberField k], Θ.Chr k
  characterLiftQuadratic : ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'], Module.finrank k k' = 2 →
    ∀ (S : Finset (Pl k)) (l : Pl k → ℂ), Θ.Cusp S (ch l) → ∃ T : Finset (Pl k), ∀ S₁ ⊇ T, ∀ S₁' : Finset (Pl k'), Over S₁ S₁' →
      Θ.Cusp S₁' (ch (characterBaseChange k' l))

end

end GeneralLinearForms.SatakeSystemBackground
