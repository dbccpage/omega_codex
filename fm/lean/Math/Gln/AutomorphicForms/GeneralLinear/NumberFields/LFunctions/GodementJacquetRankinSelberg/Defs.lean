import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Statement

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting
variable {F : Type} [NormedField F] {n : ℕ}

def Level (t : ℝ) (W : Mx n F → ℂ) : Prop := ∀ k, ‖k - one‖ ≤ t → ∀ x, W (mul x k) = W x
def right (h : Mx n F) (W : Mx n F → ℂ) (x : Mx n F) : ℂ := W (mul x h)
def sharp (h : Mx n F) : Mx n F := fun i k => (of h)⁻¹ (-k) (-i)
def Special (ν : Mx n F →₀ ℂ) : Prop := ∀ h ∈ ν.support, (of h).det = 1
def act (ν : Mx n F →₀ ℂ) (W : Mx n F → ℂ) : Mx n F → ℂ := ν.sum fun h a => a • right h W
def elem (n i k : ℕ) (z : F) : Mx n F := one + fun a b => if a.val = i ∧ b.val = k then z else 0
def near (i : ℕ) (y : Mx n F) (ε : ℝ) (Φ : Mx n F → ℂ) (x : Mx n F) : ℂ := if ∀ k : Fin n, i ≤ k.val → ‖x k - y k‖ ≤ ε then Φ x else 0
def Independent (i : ℕ) (x : Mx n F) : Prop := LinearIndependent F fun k : {k : Fin n // i ≤ k.val} => x k
def radius (δ e : Fˣ) (d : ℤ) : ℝ := ‖e.val‖ * (‖δ.val‖ / ‖e.val‖ ^ 2) ^ d
def Howe (δ e : Fˣ) (h : Mx n F) : Prop := ∀ i k : Fin n, ‖(h - one : Mx n F) i k‖ ≤ radius δ e (k.val - i.val)
def InBox (δ e : Fˣ) (j : ℕ) (x : Mx n F) : Prop := ∀ i k, if k.val = 0 then ‖x i k‖ ≤ radius δ e (j + 1 - i.val) else ‖(x - one : Mx n F) i k‖ ≤ radius δ e (k.val - i.val)
def box (ψ : AddChar F ℂ) (δ e : Fˣ) (n j : ℕ) (x : Mx n F) : ℂ :=
  if InBox δ e j x then ψ (-above x) / (∏ d ∈ Finset.range (n - 1 - j), radius δ e (-d) / √‖δ.val‖ : ℝ) else 0

variable [MeasurableSpace F] (μ : Measure F) (ψ : AddChar F ℂ) (δ : Fˣ)
structure Partial (L t : ℝ) (W : Mx n F → ℂ) : Prop where
  int : LocallyIntegrable W (mat μ n)
  left u x : Unipotent u → ‖u‖ ≤ L → W (mul u x) = ψ (above u) * W x
  level : Level t W
def Whittaker (t : ℝ) (W : Mx n F → ℂ) : Prop := ∀ L, Partial μ ψ L t W
def Reduces (t : ℝ) (Φ : Mx n F → ℂ) : Prop := ∃ ν L, Special ν ∧ ∀ W, Partial μ ψ L t W → zeta μ Φ W = ν.sum fun h a => a * rankin μ 0 (right h W)
def Matches (t : ℝ) (j j' : ℕ) (Φ : Mx n F → ℂ) (ν : Mx n F →₀ ℂ) : Prop := Special ν ∧ (∀ W, Whittaker μ ψ t W → zeta μ Φ W = rankin μ j (act ν W)) ∧
  ∀ W, Whittaker μ ψ⁻¹ t W → zeta μ (transform μ ψ Φ ∘ turn) W = rankin μ j' (act (ν.mapDomain sharp) W)

variable (n)
structure Basic : Prop where
  inv : IsSelfDual μ ψ⁻¹ δ
  lin (g : Mx n F) : (of g).det ≠ 0 → (vec μ n).map (of g *ᵥ ·) = ENNReal.ofReal ‖(of g).det‖⁻¹ • vec μ n ∧
    (mat μ n).map (mul g) = ENNReal.ofReal (‖(of g).det‖⁻¹ ^ n) • mat μ n ∧ (mat μ n).map (mul · g) = ENNReal.ofReal (‖(of g).det‖⁻¹ ^ n) • mat μ n
  perm (σ : Equiv.Perm (Fin n × Fin n)) : MeasurePreserving (fun (x : Mx n F) i k => x (σ (i, k)).1 (σ (i, k)).2) (mat μ n) (mat μ n)
  norm (x y : Mx n F) : ‖mul x y‖ ≤ ‖x‖ * ‖y‖
  unit (k : Mx n F) : ‖k - one‖ < 1 → ‖(of k).det‖ = 1 ∧ ‖of.symm (of k)⁻¹ - one‖ ≤ ‖k - one‖
  move (h : Mx n F) (t : ℝ) : (of h).det ≠ 0 → 0 < t → ∀ᶠ t' in 𝓝[>] 0, ∀ L W, Partial μ ψ L t W → Partial μ ψ L t' (right h W)
structure Tests : Prop where
  uniform (Φ : Mx n F → ℂ) : IsTest Φ → ∀ᶠ t in 𝓝[>] 0, (∀ x y, ‖x - y‖ ≤ t → Φ x = Φ y) ∧ Level t Φ ∧ ∀ k, ‖k - one‖ ≤ t → ∀ x, Φ (mul k x) = Φ x
  cover (Φ : Mx n F → ℂ) i (E : Submodule ℂ (Mx n F → ℂ)) : IsTest Φ → (∀ y, Φ y ≠ 0 → ∃ ε > 0, near i y ε Φ ∈ E) → Φ ∈ E
  ball (a : Fˣ) (b y : F) : ∫ x in {x | ‖x - b‖ ≤ ‖a.val‖}, ψ (x * y) ∂μ = if ‖a.val * y‖ ≤ ‖δ.val‖ then (‖a.val‖ / √‖δ.val‖ : ℝ) * ψ (b * y) else 0
  inversion (Φ : Mx n F → ℂ) : IsTest Φ → IsTest (transform μ ψ Φ) ∧ ∀ x, transform μ ψ (transform μ ψ Φ) x = Φ (-x)
  expand (φ : F → ℂ) (B : ℝ) : IsLocallyConstant φ → ∃ ν : F →₀ ℂ, ∀ a, ‖a‖ ≤ B → φ a = ν.sum fun b c => c * ψ (a * b)
def Gauss : Prop := ∀ (e : Fˣ) (h : Mx n F), ‖e.val‖ < 1 → Howe δ e h →
  ∃ u b, Unipotent u ∧ Howe δ e u ∧ Howe δ e (of.symm (of u)⁻¹) ∧ Howe δ e b ∧ (∀ i k, i < k → b i k = 0) ∧ h = mul u b ∧ ψ (above h) = ψ (above u)
def Support : Prop := ∀ j, j + 2 ≤ n → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ B : ℝ, (∀ W (c : Fin (j + 1) → F), Whittaker μ ψ t W → B < ‖c‖ → W (firstCol n c) = 0) ∧
  ∀ W (a b : F), Partial μ ψ B t W → B < ‖a‖ → W (mul (firstCol n ![a]) (elem n 0 1 b)) = 0
def BoxTransform : Prop := ∀ e j j', j + j' + 2 = n → IsTest (box ψ δ e n j) ∧ transform μ ψ (box ψ δ e n j) ∘ turn = box ψ⁻¹ δ e n j'
def BoxIntegral : Prop := ∀ j, j + 2 ≤ n → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ ε > (0 : ℝ), ∀ e : Fˣ, ‖e.val‖ ≤ ε → ∃ L, ∀ W, (Whittaker μ ψ t W ∨ j = 0 ∧ Partial μ ψ L t W) →
  Integrable (W ∘ firstCol n) (vec μ (j + 1)) ∧ zeta μ (box ψ δ e n j) W = rankin μ j W
def Open : Prop := 2 ≤ n → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ (Φ : Mx n F → ℂ) y, IsTest Φ → Independent 1 y → ∃ ε > 0, Reduces μ ψ t (near 1 y ε Φ)
def Rows : Prop := 2 ≤ n → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ Φ : Mx n F → ℂ, IsTest Φ → Reduces μ ψ t Φ
def Dual : Prop := 2 ≤ n → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ Φ : Mx n F → ℂ, IsTest Φ → ∃ ν, Matches μ ψ t 0 (n - 2) Φ ν
def Functions : Prop := ∀ j j', j + j' + 2 = n → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
  (∃ Φ : Mx n F → ℂ, IsTest Φ ∧ Matches μ ψ t j j' Φ (Finsupp.single one 1)) ∧ ∀ Φ : Mx n F → ℂ, IsTest Φ → ∃ ν, Matches μ ψ t j j' Φ ν
structure Means : Prop where
  int (c : GL (Fin n) F → ℂ) : Continuous c → Moderate c → ∀ᶠ s in comap Complex.re atTop, LocallyIntegrable (weighted c s) (mat μ n)
  mean (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) F) V) : (∀ x, Smooth π x) → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ (U : OpenSubgroup (GL (Fin n) F)) (p : V →ₗ[ℂ] V),
    (∀ k, k ∈ U ↔ ‖of.symm k.val - one‖ ≤ t) ∧ (∀ k ∈ U, π k * p = p ∧ p * π k = p) ∧ (∀ (l : Module.Dual ℂ V) x, (∀ k ∈ U, l (π k x) = l x) → l (p x) = l x) ∧
    ∀ l x, Moderate (coef π l x) → Moderate (coef π (l ∘ₗ p) x) ∧ ∀ Φ, IsTest Φ → (∀ k, ‖k - one‖ ≤ t → ∀ y, Φ (mul k y) = Φ y) → ∀ᶠ s in comap Complex.re atTop,
      zeta μ Φ (weighted (coef π (l ∘ₗ p) x) s) = zeta μ Φ (weighted (coef π l x) s) ∧
      zeta μ (transform μ ψ Φ) (weighted (inverted (coef π (l ∘ₗ p) x)) s) = zeta μ (transform μ ψ Φ) (weighted (inverted (coef π l x)) s)

def All (P : ∀ {F : Type} [NormedField F] [MeasurableSpace F], ℕ → Measure F → AddChar F ℂ → Fˣ → Prop) : Prop :=
  ∀ (F : Type) [NormedField F] [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F) ψ δ n, IsSelfDual μ ψ δ → 0 < n → P n μ ψ δ
def St_basic : Prop := All fun n μ ψ δ => Basic n μ ψ δ
def TestFunctionProperties : Prop := All fun n μ ψ δ => Tests n μ ψ δ
def St_gauss : Prop := All fun n _ ψ δ => Gauss n ψ δ
def St_support : Prop := All fun n μ ψ _ => Support n μ ψ
def St_transform : Prop := All fun n μ ψ δ => BoxTransform n μ ψ δ
def St_box : Prop := All fun n μ ψ δ => BoxIntegral n μ ψ δ
def St_open : Prop := All fun n μ ψ _ => Open n μ ψ
def St_rows : Prop := All fun n μ ψ _ => Rows n μ ψ
def St_dual : Prop := All fun n μ ψ _ => Dual n μ ψ
def St_functions : Prop := All fun n μ ψ _ => Functions n μ ψ
def St_means : Prop := All fun n μ ψ _ => Means n μ ψ
def St_result : Prop := Result

end WeightedShifting
