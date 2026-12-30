import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.CoefficientwiseIntegrals
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AuxiliaryFactorMean
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def lf (a : B.P → ℂ) (g : W.K) : ℂ := ∑' p, a p * W.x i p g
def crossD : (B.P → ℂ) → List (Grp B) → ℂ
  | _, [] => 1
  | Θ, g :: gs => D (sh (W.J g.2) g.1) Θ * crossD (Θ + sh (W.J g.2) g.1) gs
def term (e₂ : ℝ) (a₀ : B.P → ℂ) (med : List (B.P → ℂ)) {r : ℕ} (lg : Fin r → B.P → ℂ) (cf : List (Ptc B)) : ℂ :=
  ∑ s : Finset (Fin r), (-1) ^ s.card * aux W c i e₂ s.card fun gs =>
    integrandP W i a₀ ((s.sort).map lg) (med ++ ((sᶜ).sort).map lg) ((0, cf) :: gs)

def LegCutAsLineIntegral : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i K => ∀ a, Tame W c i nB a → ∀ r₁ r₂ k, r₁ + r₂ + k ≤ nB →
  cut (legSer W c i e₁ e₂ r₁ r₂ k) a (W.X i ^ (c.A - 1)) ∈ W.Len i (W.X i ^ c.A) ∧
  W.nrm i 2 (cut (legSer W c i e₁ e₂ r₁ r₂ k) a (W.X i ^ (c.A - 1))) ≤ K * W.X i ^ (c.A : ℝ) ∧
  ∀ z : W.Pt i, cut (legSer W c i e₁ e₂ r₁ r₂ k) a (W.X i ^ (c.A - 1)) z = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
    let u : ℂ := (3 * W.ι i : ℝ) + t * I
    let a' := sh (part (W.T i ^ e₁) (W.X i ^ c.A) a) u
    let aL := sh (part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a) u
    ((W.X i ^ (c.A - 1) : ℝ) : ℂ) ^ u * kk u * pr a' a' ^ k * W.NormalizedExponentialFunction i (sh (part 0 (W.T i ^ e₁) a) u) z.2 *
      lf W i (sh (part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a) u) z.2 ^ r₁ *
      (lf W i aL z.2 - bias W c i e₂ aL z) ^ r₂

def MeanInsideLineIntegral : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → W.EventuallyWithUniformConstant fun i _ =>
  ∀ (Y l M : ℝ) (a₀ Θ : B.P → ℂ) (h : ℝ → W.K → ℂ), 0 < Y → 1 ≤ l → (Function.support a₀).Finite →
  (∀ p, pl p ∈ W.S → a₀ p = 0) → (∀ p, ‖a₀ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
  (∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → Summable (fun p => ‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ ^ 2) →
  (∀ t, h t ∈ W.LenK i l) → Measurable (fun x : ℝ × W.K => h x.1 x.2) → (∀ t g, ‖h t g‖ ≤ M) →
    W.placewiseMean i (fun g => (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, (Y : ℂ) ^ ((3 * W.ι i : ℝ) + t * I) *
        kk ((3 * W.ι i : ℝ) + t * I) * W.NormalizedExponentialFunction i (sh a₀ ((3 * W.ι i : ℝ) + t * I)) g * h t g) Θ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, (Y : ℂ) ^ ((3 * W.ι i : ℝ) + t * I) * kk ((3 * W.ι i : ℝ) + t * I) *
        D (sh a₀ ((3 * W.ι i : ℝ) + t * I)) Θ * W.placewiseMean i (h t) (Θ + sh a₀ ((3 * W.ι i : ℝ) + t * I))

def AuxStep : Prop := ∀ (c : Consts) (e₂ : ℝ), 0 ≤ e₂ → ∀ (B : Base) (W : TowerWithFamilies B), W.Ax c → W.EventuallyWithUniformConstant fun i _ =>
  ∀ (a : B.P → ℂ) (o : W.Ω i) (g : W.K → ℂ) (l M : ℝ) (Θ : B.P → ℂ), 1 ≤ l → g ∈ W.LenK i l →
    (Function.support a).Finite → (∀ p, a p ≠ 0 → W.X i ^ (1 / 2 : ℝ) < nm p) → (∀ p, pl p ∈ W.S → a p = 0) →
    (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
    (∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → Summable (fun p => ‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ ^ 2) →
    W.placewiseMean i (fun x => g x * bias W c i e₂ a (o, x)) Θ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ((W.T i ^ e₂ : ℝ) : ℂ) ^ ((4 * W.ι i : ℝ) + t * I) * kk ((4 * W.ι i : ℝ) + t * I) *
        W.nu c i (W.ι i) fun cf => pr a (W.J cf) * D (sh (W.J cf) ((4 * W.ι i : ℝ) + t * I)) Θ *
          W.placewiseMean i g (Θ + sh (W.J cf) ((4 * W.ι i : ℝ) + t * I))

def AuxAll : Prop := ∀ (c : Consts) (e₂ : ℝ), 0 ≤ e₂ → ∀ (B : Base) (W : TowerWithFamilies B), W.Ax c → W.EventuallyWithUniformConstant fun i _ =>
  ∀ (la : List (B.P → ℂ)) (o : W.Ω i) (g : W.K → ℂ) (l M : ℝ) (Θ : B.P → ℂ), 1 ≤ l → g ∈ W.LenK i l →
    (∀ a ∈ la, (Function.support a).Finite ∧ (∀ p, a p ≠ 0 → W.X i ^ (1 / 2 : ℝ) < nm p) ∧ (∀ p, pl p ∈ W.S → a p = 0) ∧ ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
    (∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → Summable (fun p => ‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ ^ 2) →
    W.placewiseMean i (fun x => g x * (la.map fun a => bias W c i e₂ a (o, x)).prod) Θ =
      aux W c i e₂ la.length fun gs => ((la.zip gs).map fun y => pr y.1 (W.J y.2.2)).prod * crossD W Θ gs *
        W.placewiseMean i g (Θ + TotalGroupData W gs)

def CrossEq : Prop := ∀ (c : Consts) (B : Base) (W : TowerWithFamilies B), W.Ax c → W.EventuallyWithUniformConstant fun i _ =>
  ∀ (a₀ : B.P → ℂ) (cf : List (Ptc B)) (gs : List (Grp B)), (Function.support a₀).Finite →
    (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i ∧ |ξ.2.im| ≤ 3 * W.H c i) →
    (∀ g ∈ gs, g.1.re = 4 * W.ι i ∧ ∀ ξ ∈ g.2, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i ∧ |ξ.2.im| ≤ 3 * W.H c i) →
    D a₀ (W.J cf) * crossD W (W.J cf + a₀) gs = cross W ((0, cf) :: gs) * D a₀ (TotalGroupData W ((0, cf) :: gs))

def Swap : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i _ => ∀ a, Tame W c i nB a → ∀ r₁ r₂ k, r₁ + r₂ + k ≤ nB →
  W.nu c i (W.ι i) (fun cf => (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
    let u : ℂ := (3 * W.ι i : ℝ) + t * I
    let a' := sh (part (W.T i ^ e₁) (W.X i ^ c.A) a) u
    ((W.X i ^ (c.A - 1) : ℝ) : ℂ) ^ u * kk u * pr a' a' ^ k * term W c i e₂ (sh (part 0 (W.T i ^ e₁) a) u)
      (List.replicate r₁ (sh (part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a) u))
      (fun _ : Fin r₂ => sh (part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a) u) cf) =
  (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
    let u : ℂ := (3 * W.ι i : ℝ) + t * I
    let a' := sh (part (W.T i ^ e₁) (W.X i ^ c.A) a) u
    ((W.X i ^ (c.A - 1) : ℝ) : ℂ) ^ u * kk u * pr a' a' ^ k * mainPartSum W c i e₂ (sh (part 0 (W.T i ^ e₁) a) u)
      (List.replicate r₁ (sh (part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a) u))
      fun _ : Fin r₂ => sh (part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a) u

def InsertionAssembly : Prop := LegCutAsLineIntegral → MeanInsideLineIntegral → AuxAll → CrossEq → Swap → MeanValueTheory.Insert
def AuxAllN : Prop := MeanValueTheory.BasicEstimatesConjunction → AuxStep → AuxAll
def AuxStepN : Prop := MeanValueTheory.BasicEstimatesConjunction → LabelledConfigurationBounds.MeanIntegralExchange → AuxStep

end ArtinGalois.AuxiliaryFactorMean
