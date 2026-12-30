import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.CompactMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ForcedZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

structure GivenVectorRankinSelbergData (k : Type) [Field k] [NumberField k] (m n : ℕ) where
  X : Dat k k
  h : m ≤ n
  v : Pl k
  S : Finset (Pl k)
  η : (Ad k)ˣ →* ℂ
  A : Sys k
  M₁ : (Ad k)ˣ
  Mv : (Ad k)ˣ
  D : (Ad k)ˣ
  V : Submodule ℂ (AdelicBoundedContinuous k n)
  φ : AdelicBoundedContinuous k n
  t' : Fin n → (Ad k)ˣ
structure RankinSelbergChoices (k : Type) [Field k] [NumberField k] (m n : ℕ) where
  ε : ℝ
  vv : (Fin m → EE k) → AdelicBoundedContinuous k n
  M : (Ad k)ˣ
  e : ℕ
  l : ℕ
  T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n
  P : (Fin m → Ad k) → Prop

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}
def GivenVectorRankinSelbergData.t (d : GivenVectorRankinSelbergData k m n) : Fin m → (Ad k)ˣ := d.t' ∘ Fin.castLE d.h
def GivenVectorRankinSelbergData.PlacesWithChosenPlace (d : GivenVectorRankinSelbergData k m n) : Finset (Pl k) := insert d.v d.S
structure GivenVectorRankinSelbergData.Ok (d : GivenVectorRankinSelbergData k m n) : Prop where
  id : d.X.ι = RingHom.id _
  c1 : d.X.c = 1
  nv : d.v ∉ d.S
  pos : 0 < m
  ch : IsChar d.η
  md : IsModulus₂ d.S d.M₁
  mdv : IsModulus₂ {d.v} d.Mv
  dif : IsDif d.D
  base : Base 1 d.D d.PlacesWithChosenPlace d.t'
  last : ∀ i : Fin n, i.val + 1 = n → d.t' i = 1
  cl : IsClosed (d.V : Set (AdelicBoundedContinuous k n))
  mem : ∀ w ∈ d.V, In d.η d.PlacesWithChosenPlace d.A w ∧ Lev {d.v}ᶜ d.M₁ w ∧ Lev {d.v} d.Mv w
  inf : ∀ w ∈ d.V, ∀ y, RightTranslationOperator₂ (jE y) w ∈ d.V
  phi : d.φ ∈ d.V ∧ IsSmoothVector₃ d.φ
  w0 : co 1 0 d.φ (dg d.t') ≠ 0
  prod : ∀ u ∉ d.PlacesWithChosenPlace, (d.A u).prod ≠ 0
structure RankinSelbergChoices.Ok (d : GivenVectorRankinSelbergData k m n) (c : RankinSelbergChoices k m n) : Prop where
  eps : 0 < c.ε
  ki : IsSmoothTestVectorFamily d.X d.h d.V d.φ c.ε c.vv
  compatibleChoice : Fit d.X d.D d.M₁ 1 d.S c.M
  pos : 0 < c.e
  kf : Kf d.X d.h d.S c.M c.e c.l c.T
  cs : RankCaseCondition m n c.l (c.M ^ c.e * d.Mv) d.t c.P
def RankinSelbergChoices.a (d : GivenVectorRankinSelbergData k m n) (c : RankinSelbergChoices k m n) : ℕ → G k m → ℂ := cutoffFirstFactor d.X d.h c.T c.vv (tau m d.t') c.P
def GivenVectorRankinSelbergData.LastRowCongruence₂ (d : GivenVectorRankinSelbergData k m n) (x : GL (Fin m) (d.v.adicCompletion k)) : Prop := m = n → ∀ i, ‖lastRow₄ x i - lastRow₄ 1 i‖ ≤ ‖pv d.v d.Mv.val‖
def GivenVectorRankinSelbergData.IntegrandFactorsAtPlace (d : GivenVectorRankinSelbergData k m n) (b : G k m → ℂ) (C₀ : GL (Fin m) (d.v.adicCompletion k) → ℂ) : Prop := ∀ w ∈ d.V, ∀ (z : G k n) (y : G k m) x, gv d.v z = 1 → gv d.v y = 1 →
  (if d.LastRowCongruence₂ x then co 1 0 w (z * finitePlaceEmbedding d.v (up d.h x)) * b (y * finitePlaceEmbedding d.v x) else 0) = C₀ x * (co 1 0 w z * b y)
structure GivenVectorRankinSelbergData.IsSecondCuspidalVector (d : GivenVectorRankinSelbergData k m n) (η' : (Ad k)ˣ →* ℂ) (B : Sys k) (φ' : AdelicBoundedContinuous k m) : Prop where
  ch : IsChar η'
  mem : In η' d.PlacesWithChosenPlace B φ' ∧ Lev {d.v}ᶜ d.M₁ φ' ∧ Lev {d.v} d.Mv φ'
  w0 : co (-1) 0 φ' (dg d.t) ≠ 0
  prod : ∀ u ∉ d.PlacesWithChosenPlace, (B u).prod ≠ 0
end

def St_gCh : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (d : GivenVectorRankinSelbergData k m n) (ε : ℝ), d.Ok → 0 < ε → ∃ c : RankinSelbergChoices k m n, c.ε = ε ∧ c.Ok d
def St_gSupp : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (d : GivenVectorRankinSelbergData k m n) (c : RankinSelbergChoices k m n), d.Ok → c.Ok d → ∀ g, IsTrivialOff d.S g → c.a d 0 (dg d.t * g) = 0 ∨
  ∃ u σ, ∃ r : ℝ, Uni u ∧ Near d.S c.ε c.M σ ∧ g = u * σ ∧ 0 ≤ r ∧ c.a d 0 (dg d.t * σ) = r * co 1 0 d.φ (dg d.t')
def St_gLow : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (d : GivenVectorRankinSelbergData k m n) (c : RankinSelbergChoices k m n), d.Ok → c.Ok d → ∃ ε' : ℝ, 0 < ε' ∧
  ∀ σ, Near d.S ε' (c.M ^ c.e) σ → ‖co 1 0 d.φ (dg d.t')‖ / 2 ≤ ‖c.a d 0 (dg d.t * σ)‖
def St_gGa : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (d : GivenVectorRankinSelbergData k m n) (c : RankinSelbergChoices k m n), d.Ok → c.Ok d → HasAllGauges (c.a d) ∧
  ∃ (M₀ : (Ad k)ˣ) (K : ℕ → ℝ), ∀ N, 0 ≤ K N ∧ Ga 0 N M₀ (K N) (c.a d 0)
def FirstFactorSphericalWhittaker : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (d : GivenVectorRankinSelbergData k m n) (c : RankinSelbergChoices k m n), d.Ok → c.Ok d →
  (∀ y g, Near (d.PlacesWithChosenPlace : Set (Pl k))ᶜ 0 1 y → c.a d 0 (g * y) = c.a d 0 g) ∧ Whi d.X d.h d.η d.PlacesWithChosenPlace d.A d.t d.t' (c.a d 0)
def St_gFac : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (d : GivenVectorRankinSelbergData k m n) (c : RankinSelbergChoices k m n) b C₀, d.Ok → c.Ok d → d.IntegrandFactorsAtPlace b C₀ →
  ∀ y x, gv d.v y = 1 → c.a d 0 (y * finitePlaceEmbedding d.v x) * b (y * finitePlaceEmbedding d.v x) = C₀ x * (c.a d 0 y * b y)
def St_gTop : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (d : GivenVectorRankinSelbergData k m n) (c : RankinSelbergChoices k m n), d.Ok → c.Ok d → m < n → ∃ w : AdelicBoundedContinuous k n, IsCuspidalFunction₂ w ∧
  (∀ p < m, ∀ g, co 1 p w (up d.h g) = c.a d p g) ∧ ∃ C : ℝ, ∀ g : G k m, ‖co 1 m w (up d.h g)‖ ≤ C * Real.exp (n * lnd g)

structure LocalMeanTorusSeriesCondition {k : Type} [Field k] [NumberField k] {m : ℕ} (v : Pl k) (κ₀ : ℝ) (C₀ : GL (Fin m) (v.adicCompletion k) → ℂ) (Ev : ℂ → ℂ) : Prop where
  ex : ∃ (J : Type) (_ : Fintype J) (κ : J → GL (Fin m) (v.adicCompletion k)) (B r₁ : ℝ) (ϖ : (v.adicCompletion k)ˣ), Nonempty J ∧ (∀ j, κ j ∈ KO v m) ∧ Cv v (ml v κ C₀) B r₁ ∧ Unif v ϖ ∧
    ∀ X L : ℂ, X ≠ 0 → HasSum (fun l : Fin m → ℤ => ml v κ C₀ (dg fun j => ϖ ^ l j) / r₁ * (q v : ℂ) ^ twoRhoPairing l * (((q v ^ κ₀ : ℝ) : ℂ) * X) ^ ∑ j, l j) L → L * Ev X = 1
def St_rs1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (d : GivenVectorRankinSelbergData k n n) η' B φ' C₀ Ev, d.Ok → d.IsSecondCuspidalVector η' B φ' → d.IntegrandFactorsAtPlace (co (-1) 0 φ') C₀ → LocalMeanTorusSeriesCondition d.v 0 C₀ Ev →
  ∃ u σ₀ : ℝ, 1 ≤ σ₀ ∧ ∀ R : ℝ, 1 < R → ∃ B', Good d.S (Function.update (fun w Y => eulerFactorPolynomial (ten (d.A w) (B w)) Y) d.v Ev) (1 + u * I) σ₀ R B'
    (∃ w ∈ d.V, ∃ y, IsTrivialOffPlaces d.S y ∧ per u (fun g => w (g * y) * φ' g) ≠ 0)
def St_rs3 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (d : GivenVectorRankinSelbergData k m n) η' B φ' C₀ Ev, m < n → d.Ok → d.IsSecondCuspidalVector η' B φ' → d.IntegrandFactorsAtPlace (co (-1) 0 φ') C₀ →
  LocalMeanTorusSeriesCondition d.v (((n : ℝ) - m) / 2) C₀ Ev →
  ∃ u σ₀ : ℝ, 1 ≤ σ₀ ∧ ∀ R : ℝ, 1 < R → ∃ B', Good d.S (Function.update (fun w Y => eulerFactorPolynomial (ten (d.A w) (B w)) Y) d.v Ev) (1 + u * I) σ₀ R B' False

end GeneralLinearForms.ForcedZeros
