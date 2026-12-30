import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.Statement
namespace AbsoluteGrothendieck.LocalSteinbergForms
noncomputable section
open Classical in
def cl {K : Type} [Field K] (m : ℕ) (x : K) : UnitsModPowers K m := if h : x = 0 then 0 else cls m (Units.mk0 x h)

variable (p : ℕ) [Fact p.Prime]
section loc
variable (K : Type) [NormedField K] [IsUltrametricDist K]
def U (ρ : ℝ) (a : ℕ) : AddSubgroup (UnitsModPowers K p) :=
  AddSubgroup.closure {w | ∃ x : K, ‖x‖ ≤ ρ ^ a ∧ w = cl p (1 - x)}
structure Base (ρ : ℝ) (e : ℕ) (ζ : K) : Prop where
  odd : p ≠ 2
  pos : 0 < ρ
  lt : ρ < 1
  unif : ∃ π : K, ‖π‖ = ρ
  disc : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ρ ^ n
  cpt : IsCompact (Metric.closedBall (0 : K) 1)
  normp : ‖(p : K)‖ < 1
  prim : IsPrimitiveRoot ζ p
  e_pos : 1 ≤ e
  zeta : ‖ζ - 1‖ = ρ ^ e
structure FiltrationPartA (ρ : ℝ) (e : ℕ) : Prop where
  perf : ∀ x : K, ‖x‖ ≤ 1 → ∃ z : K, ‖z‖ ≤ 1 ∧ ‖x - z ^ p‖ < 1
  units : ∀ x : K, ‖x‖ = 1 → cl p x ∈ U p K ρ 1
  step : ∀ a : ℕ, 0 < a → a < p * e → p ∣ a → U p K ρ a ≤ U p K ρ (a + 1)
  fin : Finite (UnitsModPowers K p)
structure FilB (ρ : ℝ) (e : ℕ) : Prop where
  root : ∀ (n : ℕ) (x : K), 1 ≤ n → ‖x‖ ≤ ρ ^ (p * e + n) → ∃ s : K, s ^ p = 1 - x ∧ ‖s - 1‖ ≤ ρ ^ (e + n)
  top : ∃ om ∈ U p K ρ (p * e), om ≠ 0 ∧ ∀ w ∈ U p K ρ (p * e), ∃ s : ℕ, w = s • om
structure Fil (ρ : ℝ) (e : ℕ) (ζ : K) : Prop extends Base p K ρ e ζ, FiltrationPartA p K ρ e, FilB p K ρ e
structure Pair (ρ : ℝ) (N : ℕ) (b : UnitsModPowers K p →+ UnitsModPowers K p →+ ZMod p) (om : UnitsModPowers K p) : Prop where
  st : Steinberg p b
  alt : ∀ x, b x x = 0
  skew : ∀ x y, b x y = - b y x
  nondeg : ∀ x, (∀ y, b x y = 0) → x = 0
  moore : ∀ b', Steinberg p b' → ∃ c : ZMod p, ∀ x y, b' x y = c * b x y
  valuationElementMem : om ∈ U p K ρ N
  span : ∀ w ∈ U p K ρ N, ∃ s : ℕ, w = s • om
  valuationElementVal : ∀ (x : K) (n : ℤ), x ≠ 0 → ‖x‖ = ρ ^ n → b om (cl p x) = (n : ZMod p)
  orth : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → N < i + j → ∀ w ∈ U p K ρ i, ∀ w' ∈ U p K ρ j, b w w' = 0
  perp : ∀ (a : ℕ) (w : UnitsModPowers K p), 1 ≤ a → a ≤ N → (∀ y ∈ U p K ρ a, b w y = 0) → w ∈ U p K ρ (N + 1 - a)
  form : ∀ (i j : ℕ) (A B : K), 1 ≤ i → 1 ≤ j → N ≤ i + j → A ≠ 0 → ‖A‖ ≤ ρ ^ i → ‖B‖ ≤ ρ ^ j →
    b (cl p (1 - A)) (cl p (1 - B)) = b (cl p (1 - A * B)) (cl p A)
  grad : ∀ (a : ℕ) (x : K), 0 < a → a < N → ¬ p ∣ a → ‖x‖ = ρ ^ a → cl p (1 - x) ∉ U p K ρ (a + 1)
variable {K} {L : Type} [Field L]
def Rel (b : UnitsModPowers K p →+ UnitsModPowers K p →+ ZMod p) (φ : L →+* K) (k : L → UnitsModPowers K p) : Prop :=
  ∀ β β' : L, β ≠ β' → b (k β - cl p (φ β' - φ β)) (k β' - cl p (φ β' - φ β)) = 0
def NonConst (φ : L →+* K) (k : L → UnitsModPowers K p) (z : K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ β β' : L, ‖φ β - z‖ < ε ∧ ‖φ β' - z‖ < ε ∧ k β ≠ k β'
def ConstAt (ρ : ℝ) (r : ℕ) (φ : L →+* K) (k : L → UnitsModPowers K p) : Prop :=
  ∀ β β' : L, ‖φ β - φ β'‖ ≤ ρ ^ r → k β = k β'
end loc

def BaseStep₂ : Prop := p ≠ 2 → ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E]
  (ζ : E), IsPrimitiveRoot ζ p → ∃ ρ e, Base p E ρ e ζ
def FiltrationPartBOfBase : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (ρ : ℝ) (e : ℕ) (ζ : K),
  Base p K ρ e ζ → FilB p K ρ e
def FiltrationPartAOfPartB : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (ρ : ℝ) (e : ℕ) (ζ : K),
  Base p K ρ e ζ → FilB p K ρ e → FiltrationPartA p K ρ e
def NonzeroSteinbergFormStructure : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (ρ : ℝ) (e : ℕ) (ζ : K),
  Fil p K ρ e ζ → ∀ b, Steinberg p b → b ≠ 0 → ∃ om, Pair p K ρ (p * e) b om
def L31_Cut : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (ρ : ℝ) (e : ℕ) (ζ : K) b om,
  Fil p K ρ e ζ → Pair p K ρ (p * e) b om → ∀ (L : Type) [Field L] (φ : L →+* K) (k : L → UnitsModPowers K p),
  DenseRange φ → Rel p b φ k → ∀ z : K, NonConst p φ k z → ∀ β : L, φ β ≠ z → k β = cl p (z - φ β)
def SteinbergAfterChangeOfVariable : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (ρ : ℝ) (e : ℕ) (ζ : K) b om,
  Fil p K ρ e ζ → Pair p K ρ (p * e) b om → ∀ (L : Type) [Field L] (φ : L →+* K) (k : L → UnitsModPowers K p),
  DenseRange φ → Rel p b φ k → ConstAt p ρ (p * e + 1) φ k → ∀ β : L, ‖φ β‖ ≤ ρ ^ (p * e) → k β = k 0
def L32_Cut : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (ρ : ℝ) (e : ℕ) (ζ : K) b om,
  Fil p K ρ e ζ → Pair p K ρ (p * e) b om → ∀ (L : Type) [Field L] (φ : L →+* K) (k : L → UnitsModPowers K p),
  DenseRange φ → Rel p b φ k → (∃ C : ℝ, ∀ β : L, C < ‖φ β‖ → k β = cl p (φ β)) →
  ∃ z : K, NonConst p φ k z
def L33_Cut : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (ρ : ℝ) (e : ℕ) (ζ : K) b om,
  Fil p K ρ e ζ → Pair p K ρ (p * e) b om →
  ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [Algebra L K], DenseRange (algebraMap L K) →
  ∀ κ : Fˣ → UnitsModPowers K p, IsPowerClassHomOverSubfield L p κ → (∀ f g : Fˣ, (f : F) + g = 1 → b (κ f) (κ g) = 0) →
    ∃ O y, IsPlace L O y ∧ Induces p κ O y ∧ ∀ O' y', IsPlace L O' y' → Induces p κ O' y' →
      O' = O ∧ ∀ x h h', y' ⟨x, h'⟩ = y ⟨x, h⟩

structure IsKummerCharacterMod (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (m : ℕ) (ζ : E)
    (A : UnitsModPowers E m →+ (E.fixingSubgroup → ZMod m)) : Prop where
  hom : ∀ x σ τ, A x (σ * τ) = A x σ + A x τ
  lc : ∀ x, IsLocallyConstant (A x)
  act : ∀ (x : Eˣ) (α : PadicAlgCl p), α ^ m = ((x : E) : PadicAlgCl p) →
    ∀ σ : E.fixingSubgroup, σ.1 α = (ζ : PadicAlgCl p) ^ (A (cls m x) σ).val * α
  uniq : ∀ (x : Eˣ) (α : PadicAlgCl p) (σ : E.fixingSubgroup) (a : ZMod m),
    α ^ m = ((x : E) : PadicAlgCl p) → σ.1 α = (ζ : PadicAlgCl p) ^ a.val * α → a = A (cls m x) σ
  cup : ∀ x y, CupZero p E m ζ x y ↔ ∃ T : E.fixingSubgroup → ZMod m, IsLocallyConstant T ∧
    ∀ σ τ, T (σ * τ) = T σ + T τ + A x σ * A y τ
def KummerCharacters : Prop := ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] (m : ℕ) (ζ : E),
  0 < m → IsPrimitiveRoot ζ m → ∃ A, IsKummerCharacterMod p E m ζ A
def HilbertNinetyOpenSubgroups : Prop := ∀ (H : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)),
  IsOpen (H : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) → ∀ f : H → PadicAlgCl p, IsLocallyConstant f →
  (∀ σ, f σ ≠ 0) → (∀ σ τ, f (σ * τ) = f σ * σ.1 (f τ)) → ∃ γ : PadicAlgCl p, γ ≠ 0 ∧ ∀ σ : H, σ.1 γ = f σ * γ
def CupProductSteinberg : Prop := p ≠ 2 → ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E]
  (ζ : E), IsPrimitiveRoot ζ p → ∀ u v : Eˣ, (u : E) + v = 1 → CupZero p E p ζ (cls p u) (cls p v)
def CupProductNonzero : Prop := ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E]
  (ρ : ℝ) (e : ℕ) (ζ : E), Fil p E ρ e ζ → ∃ x y, ¬ CupZero p E p ζ x y
def CupProductDivision : Prop := ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E]
  (a j : ℕ) (ζ : E), 1 ≤ j → j < a → IsPrimitiveRoot ζ (p ^ a) → ∀ x u x' : Eˣ,
  CupZero p E (p ^ a) ζ (p ^ j • cls (p ^ a) x) (cls (p ^ a) u + p ^ j • cls (p ^ a) x') →
  CupZero p E p (ζ ^ p ^ (a - 1)) (cls p x) (cls p u)
def ExistsFiltration : Prop := p ≠ 2 → ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E]
  (ζ : E), IsPrimitiveRoot ζ p → ∃ ρ e, Fil p E ρ e ζ
end
def AffineFormPowerProductRational : Prop := ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (ξ : (k →+* Ω) → Option Ω) (γ : Ω) (n : ℕ), γ ≠ 0 → 1 ≤ n →
  (∀ b : k, ∃ q : ℚ, (q : Ω) = γ * ∏ σ : k →+* Ω, ((ξ σ).elim 1 fun z => z - σ b) ^ n) →
  (∀ σ, ξ σ = none) ∨ ∃ y : k, ∀ σ, ξ σ = some (σ y)
end AbsoluteGrothendieck.LocalSteinbergForms
