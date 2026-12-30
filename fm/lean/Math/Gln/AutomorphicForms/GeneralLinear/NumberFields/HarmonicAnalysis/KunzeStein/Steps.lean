import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.DoubleCosetVolume
open NumberField NumberField.InfinitePlace.Completion Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal InnerProductSpace Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein

def KunzeSteinInequality {Γ : Type} [Group Γ] [MeasurableSpace Γ] (m : Measure Γ) : Prop := ∀ q > (2 : ℝ), ∃ C < ∞, ∀ h h' : Γ → ℝ≥0∞, Measurable h → Measurable h' →
  ∫⁻ x, h x ^ 2 ∂m ≤ 1 → ∫⁻ x, h' x ^ 2 ∂m ≤ 1 → ∫⁻ s, (∫⁻ x, h (s * x) * h' x ∂m) ^ q ∂m ≤ C
def St_dual : Prop := ∀ (X : Type) [MeasurableSpace X] (m : Measure X) [SigmaFinite m] (p p' : ℝ) (Φ : X → ℝ≥0∞) (C : ℝ≥0∞), p.HolderConjugate p' → Measurable Φ →
  (∀ F : X → ℝ≥0∞, Measurable F → ∫⁻ x, F x ^ p ∂m ≤ 1 → ∫⁻ x, F x * Φ x ∂m ≤ C) → ∫⁻ x, Φ x ^ p' ∂m ≤ C ^ p'
section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ] (m : Measure Γ)
def St_conv : Prop := ∀ r : ℝ, 1 < r → r < 2 → ∃ q > (2 : ℝ), ∃ C < ∞, ∀ F c : Γ → ℝ≥0∞, Measurable F → Measurable c → ∫⁻ s, F s ^ r ∂m ≤ 1 →
  ∫⁻ x, (∫⁻ s, F s * c (s * x) ∂m) ^ q ∂m ≤ C * ∫⁻ x, c x ^ q ∂m
def St_all : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : Γ →* H ≃ₗᵢ[ℂ] H), (∀ ξ, Continuous fun s => U s ξ) →
  Dense (Submodule.span ℂ {ξ | ∀ q > (2 : ℝ), MemLp (fun s => ⟪ξ, U s ξ⟫_ℂ) (.ofReal q) m} : Set H) → ∀ ξ η, ∀ q > (2 : ℝ), MemLp (fun s => ⟪η, U s ξ⟫_ℂ) (.ofReal q) m
end

def AnyGroup (P : ∀ {Γ : Type} [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ], Measure Γ → Prop) : Prop :=
  ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ] [LocallyCompactSpace Γ] [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    (m : Measure Γ) [m.IsHaarMeasure] [m.IsInvInvariant], KunzeSteinInequality m → P m
def ConvolutionBoundAnyGroup : Prop := AnyGroup fun m => St_conv m
def St_allA : Prop := AnyGroup fun m => St_all m

open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (τ : Measure K) (d n : ℕ)
local notation "𝔾" => GL (Fin (n + 1)) K
def md (t : K) : ℝ≥0∞ := ‖t‖ₑ ^ d
def dm : Measure K := τ.withDensity fun t => (md d t)⁻¹
def R1 (s : ℝ) (f : K → ℝ≥0∞) (x : K) : ℝ≥0∞ := ∫⁻ y, f y * md d (y - x) ^ (s - 1) ∂τ
def St_line : Prop := (∀ a : K, a ≠ 0 → (dm τ d).map (a * ·) = dm τ d) ∧ (dm τ d).map (·⁻¹) = dm τ d ∧
  ∀ a > (0 : ℝ), ∀ b > (0 : ℝ), ∃ C < ∞, ∀ r : ℝ≥0∞, 0 < r → r < ∞ → ∫⁻ t, min ((r * md d t) ^ a) ((r * md d t) ^ (-b)) ∂dm τ d ≤ C
def HardyLittlewoodSobolev : Prop := ∀ z ∈ Set.Ioo (0 : ℝ) 1, ∃ C < ∞, ∀ f : K → ℝ≥0∞, Measurable f →
  (∫⁻ x, R1 τ d z f x ^ (2 / (1 - z)) ∂τ) ^ ((1 - z) / 2) ≤ C * (∫⁻ x, f x ^ (2 / (1 + z)) ∂τ) ^ ((1 + z) / 2)
def St_step : Prop := ∀ z ∈ Set.Ioo (0 : ℝ) 1, ∀ h : ℕ, 0 < h → ∃ C < ∞, ∀ f g : K → ℝ≥0∞, Measurable f → Measurable g →
  ∫⁻ x, (R1 τ d (z * h) f x / R1 τ d h g x ^ z) ^ (2 / (1 - z)) ∂τ ≤ C * ∫⁻ x, (f x / g x ^ z) ^ (2 / (1 - z)) ∂τ
def gl (x : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : 𝔾 := if h : IsUnit x then h.unit else 1
def um (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K := 1 + of fun a b => if h : a < b then x ⟨(a, b), h⟩ else 0
def dy : Measure 𝔾 := (Measure.pi fun _ => τ).map fun x => gl n (um n x)
def dv : Measure 𝔾 := (Measure.pi fun _ => τ).map fun x => gl n (um n x)ᵀ
def da : Measure 𝔾 := (Measure.pi fun _ => dm τ d).map fun t => gl n (diagonal t)
def da1 : Measure 𝔾 := (Measure.pi fun _ : Fin n => dm τ d).map fun t => gl n (diagonal (Fin.cons (∏ i, t i)⁻¹ t))
def w0 : 𝔾 := gl n (Equiv.Perm.permMatrix K Fin.revPerm)
def rho (i : Fin (n + 1)) : ℝ := n / 2 - i.val
def R (i : Fin n) (s : ℝ) (f : 𝔾 → ℝ≥0∞) (g : 𝔾) : ℝ≥0∞ := ∫⁻ t, f (g * gl n (transvection i.succ i.castSucc t)) * md d t ^ (s - 1) ∂τ
def IsBorelEquivariant (e : Fin (n + 1) → ℝ) (f : 𝔾 → ℝ≥0∞) : Prop := Measurable f ∧ ∀ g y t, Uni y → f (g * y * dg t) = (∏ i, md d (t i).val ^ (-rho n i - e i)) * f g
def word : List (Fin n) := (List.range n).flatMap fun b => ((List.finRange n).drop b).reverse
def Dens (μ : 𝔾 → ℝ≥0∞) : Prop := IsBorelEquivariant d n (rho n) μ ∧ ∫⁻ v, μ v ∂dv τ n = 1
def DD (μ : 𝔾 → ℝ≥0∞) (g : 𝔾) : ℝ≥0∞ := μ g * μ (g * w0 n)
def ell (μ : 𝔾 → ℝ≥0∞) (i : Fin n) (g : 𝔾) : ℝ := Real.log (μ g / R τ d n i 1 μ g).toReal
def IsHaarSLDecomposition (m : Measure (SL (n + 1) K)) : Prop := m.IsHaarMeasure ∧ m.IsMulRightInvariant ∧ m.IsInvInvariant ∧ ∀ f : 𝔾 → ℝ≥0∞, Measurable f →
  ∫⁻ s, f s.1 ∂m = ∫⁻ v, ∫⁻ y, ∫⁻ a, f (v * y * a) ∂da1 τ d n ∂dy τ n ∂dv τ n ∧
  ∀ β : K → ℝ≥0∞, Measurable β → ∫⁻ t, β t ∂dm τ d = 1 → ∫⁻ s, f s.1 ∂m = ∫⁻ g : 𝔾, f (g * (blockScalarDiagonal 1 (GeneralLinearGroup.det g))⁻¹) * β g.val.det ∂nu d τ
def St_uni : Prop := (∀ y : 𝔾, Uni y → (dy τ n).map (y * ·) = dy τ n) ∧ (dy τ n).map (fun y => w0 n * y * w0 n) = dv τ n ∧
  (∀ t, (dy τ n).map (fun y => dg t * y * (dg t)⁻¹) = (∏ i, md d (t i).val ^ (-2 * rho n i)) • dy τ n) ∧
  ∀ i (f : 𝔾 → ℝ≥0∞) (γ : K → ℝ≥0∞), Measurable f → Measurable γ → ∫⁻ t, γ t ∂τ = 1 → ∫⁻ v, f v ∂dv τ n = ∫⁻ v, γ (v.val (Fin.succ i) i.castSucc) * R τ d n i 1 f v ∂dv τ n
def BigCellIntegrationFormula : Prop := ∀ f : 𝔾 → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂nu d τ = ∫⁻ v, ∫⁻ y, ∫⁻ a, f (v * y * a) ∂da τ d n ∂dy τ n ∂dv τ n
def St_sl : Prop := ∃ m, IsHaarSLDecomposition τ d n m
def St_root : Prop := ∀ (i : Fin n) e (f : 𝔾 → ℝ≥0∞), IsBorelEquivariant d n e f → let s := Equiv.swap i.castSucc i.succ; let f' := R τ d n i (e i.castSucc - e i.succ) f
  IsBorelEquivariant d n (e ∘ s) f' ∧ ∀ g, f' g = ∫⁻ t, f (g * gl n (transvection i.castSucc i.succ t * s.permMatrix K)) ∂τ
def St_word : Prop := ∀ (z : ℝ) (f : 𝔾 → ℝ≥0∞), IsBorelEquivariant d n (z • rho n) f → ∀ g, ∫⁻ y, f (g * y * w0 n) ∂dy τ n = (word n).foldr (fun i => R τ d n i (z * ((n : ℝ) - i.val))) f g
def HerzMajorant : Prop := (∀ f : 𝔾 → ℝ≥0∞, IsBorelEquivariant d n (rho n) f → ∀ g, ∫⁻ v, f (g * v) ∂dv τ n = ∫⁻ v, f v ∂dv τ n ∧ ∫⁻ y, f (g * y * w0 n) ∂dy τ n = ∫⁻ v, f v ∂dv τ n) ∧
  ∀ m (h h' : SL (n + 1) K → ℝ≥0∞), IsHaarSLDecomposition τ d n m → Measurable h → Measurable h' → ∫⁻ x, h x ∂m = 1 → ∫⁻ x, h' x ∂m = 1 → ∃ μ ν, Dens τ d n μ ∧ Dens τ d n ν ∧
    ∀ s, ∫⁻ x, (h (s * x) * h' x) ^ (1 / 2 : ℝ) ∂m ≤ ∫⁻ v, (μ (s.1 * v) * ν v) ^ (1 / 2 : ℝ) ∂dv τ n
def St_flag : Prop := ∀ θ ∈ Set.Ioo (1 / 2 : ℝ) 1, ∃ C < ∞, ∀ μ, Dens τ d n μ → ∫⁻ v, ∫⁻ y, DD n μ (v * y) ^ θ ∂dy τ n ∂dv τ n ≤ C
def St_cond : Prop := (∀ μ ν, Dens τ d n μ → Dens τ d n ν →
    ∫⁻ v, (μ v * ν v) ^ (1 / 2 : ℝ) * .ofReal (Real.exp ((∑ i, |ell τ d n μ i v - ell τ d n ν i v|) / (2 * (n + 1)))) ∂dv τ n ≤ 2 * (n + 1)) ∧
  ∀ m, IsHaarSLDecomposition τ d n m → ∀ θ ∈ Set.Ioo (1 / 2 : ℝ) 1, ∀ c > (0 : ℝ), ∃ C < ∞, ∀ μ (l : Fin n → ℝ), Dens τ d n μ →
    ∫⁻ s, DD n μ s.1 ^ θ * .ofReal (Real.exp (-c * ∑ i, |ell τ d n μ i s.1 - l i|)) ∂m ≤ C
variable (K) in
def KunzeSteinSpecialLinear : Prop := ∀ m : Measure (SL (n + 1) K), m.IsHaarMeasure → m.IsInvInvariant ∧ KunzeSteinInequality m
end GeneralLinearForms.KunzeStein
