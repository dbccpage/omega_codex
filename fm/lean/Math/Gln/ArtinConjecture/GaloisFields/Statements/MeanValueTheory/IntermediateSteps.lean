import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.CutoffOperators
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.LabelledConfigurations
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.MeanValueIntermediateSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def RectRes : Prop := ∀ (G : ℂ → ℂ) (a b u v : ℝ) (Z : Finset ℂ), a ≤ b → u ≤ v →
  AnalyticOnNhd ℂ G {z | a ≤ z.re ∧ z.re ≤ b ∧ u ≤ z.im ∧ z.im ≤ v} →
  (∀ z ∈ Z, a < z.re ∧ z.re < b ∧ u < z.im ∧ z.im < v) → let F : ℂ → ℂ := fun z => G z / ∏ w ∈ Z, (z - w)
  I * (∫ t in u..v, F (b + t * I)) - I * (∫ t in u..v, F (a + t * I)) + (∫ x in a..b, F (x + u * I)) - (∫ x in a..b, F (x + v * I)) =
    2 * Real.pi * I * ∑ w ∈ Z, G w / ∏ w' ∈ Z.erase w, (w - w')
def cfg {J : Type} [Fintype J] [LinearOrder J] (M : Set B.Form) (κ : J → Kind B) (Φ : List (KindPoint B) → ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ Fintype.card J)⁻¹ * ∫ t in Set.univ.pi fun a => rng W c i (κ a),
    (∏ a, ∏ b, if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else 1) *
    (∏ a, wt W c i (pt W i M (κ a) (t a))) * Φ ((Finset.univ.sort).map fun a => pt W i M (κ a) (t a))
def Matching (M : Set B.Form) {m : ℕ} (π : Fin m → B.Form) (mt : Fin m → Option (Fin m)) : Prop :=
  (∀ a b, mt b = some a → π b ∈ M ∧ ∃ z, Couple W c i (π a) (π b) z) ∧ ∀ a b b', mt b = some a → mt b' = some a → b = b'
def kindOf {m : ℕ} (π : Fin m → B.Form) (mt : Fin m → Option (Fin m)) (a : {a // mt a = none}) : Kind B :=
  if h : ∃ x : Fin m × ℂ, mt x.1 = some a.1 ∧ Couple W c i (π a.1) (π x.1) x.2 then .inr (π a.1, π h.choose.1, h.choose.2)
  else .inl (π a.1)
def nuM (M : Set B.Form) (Φ : List (KindPoint B) → ℂ) : ℂ := ∑ m ∈ Finset.range (c.R + 1), ((m.factorial : ℂ))⁻¹ *
  ∑ᶠ (π : Fin m → B.Form) (_ : (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R),
    ∑ mt : Fin m → Option (Fin m), if Matching W c i M π mt then cfg W c i M (kindOf W c i π mt) Φ else 0
def ChoiceEx : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → W.EventuallyWithUniformConstant fun i _ => (∃ M, Choice W c i M) ∧
  ∀ π π₁ π₂ z₁ z₂, Couple W c i π π₁ z₁ → Couple W c i π π₂ z₂ → π₁ = π₂ ∧ z₁ = z₂ ∧ Couple W c i π₁ π (conj z₁)
def ResiduesAsMatchings : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c →
  ∀ m : ℕ, W.EventuallyWithUniformConstant fun i K => ∀ M, Choice W c i M → ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ),
    (∀ l l', l.Perm l' → Φ l = Φ l') → (∀ cf, Strip W c i cf → rkL cf ≤ c.R → ‖Φ cf‖ ≤ b) →
    (∀ l π, Strip W c i l → W.Pool c i π → B.rank π + rkL l ≤ c.R →
      DifferentiableOn ℂ (fun s => Φ ((π, s) :: l)) {s | W.ι i / 2 < s.re ∧ s.re < 2 * W.ι i}) →
    ‖W.nu c i (W.ι i) Φ - nuM W c i M (fun l => Φ (l.flatMap kindPointMembers))‖ ≤ K * W.X i ^ (-(m : ℝ)) * b
def MatchingCount₂ : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → W.EventuallyWithUniformConstant fun i _ => ∀ M, Choice W c i M →
  ∀ Φ : List (KindPoint B) → ℂ, (∀ l l', l.Perm l' → Φ l = Φ l') → nuM W c i M Φ = nu' W c i M Φ

def LengthTruncationCompatibility : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → ∀ i cf (Y : ℝ), 0 < Y → lengthTruncationV W i cf Y = cut (W.V i) (W.J cf) Y

def aux' (e₂ : ℝ) (M : Set B.Form) : ℕ → (List (Grp B) → ℂ) → ℂ
  | 0, Φ => Φ []
  | k + 1, Φ => (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ((W.T i ^ e₂ : ℝ) : ℂ) ^ ((4 * W.ι i : ℝ) + t * I) * kk ((4 * W.ι i : ℝ) + t * I) *
      nu' W c i M fun l => aux' e₂ M k fun gs => Φ ((((4 * W.ι i : ℝ) : ℂ) + t * I, l.flatMap kindPointMembers) :: gs)
def main' (e₂ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ) (med : List (B.P → ℂ)) {r : ℕ} (lg : Fin r → B.P → ℂ) : ℂ :=
  ∑ s : Finset (Fin r), (-1) ^ s.card * nu' W c i M fun l => aux' W c i e₂ M s.card fun gs =>
    if rkG ((0, l.flatMap kindPointMembers) :: gs) ≤ c.R then
      integrand W i a₀ ((s.sort).map lg) (med ++ ((sᶜ).sort).map lg) ((0, l.flatMap kindPointMembers) :: gs) else 0
def ExpandA : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i K => AllLegs c e₁ W nB i fun M a₀ _ _ med lg =>
  ‖main W c i e₂ (· ≤ c.R) a₀ (List.ofFn med) lg - main' W c i e₂ M a₀ (List.ofFn med) lg‖ ≤ K
def ExpandB : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i _ => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
  main' W c i e₂ M a₀ (List.ofFn med) lg = ∑ m ∈ Finset.range (c.R + 1), ((m.factorial : ℂ))⁻¹ *
    ∑ᶠ (d : Dg m r n) (_ : d.Valid), (-1) ^ d.s.card * term W c i e₁ e₂ M a₀ med lg d
def kc (α : ℂ) : ℂ := -hat (fun ν => (deriv η₀ ν : ℝ)) α / α
def KernelTransformProperties : Prop := (∀ α : ℂ, 0 < α.re → kc α = kk α) ∧ Differentiable ℂ (fun α => -hat (fun ν => (deriv η₀ ν : ℝ)) α) ∧
  -hat (fun ν => (deriv η₀ ν : ℝ)) 0 = 1 ∧
  ∀ (r : ℕ) (b : ℝ), ∃ K, ∀ α : ℂ, |α.re| ≤ b → ‖hat (fun ν => (deriv η₀ ν : ℝ)) α‖ ≤ K * (1 + ‖α‖) ^ (-(r : ℝ))
def termAt {m r n : ℕ} (e₁ e₂ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n)
    (ρ : Fin r → ℝ) (x : Fin m → ℝ) : ℂ := ((2 * Real.pi : ℂ) ^ (m + d.s.card))⁻¹ * ∫ θ : d.s → ℝ,
  let al : d.s → ℂ := fun l => ((ρ l : ℝ) : ℂ) + θ l * I
  let α : Fin m → ℂ := fun a => match d.g a with | none => 0 | some l => if h : l ∈ d.s then al ⟨l, h⟩ else 0
  (∏ l, ((W.T i ^ e₂ : ℝ) : ℂ) ^ al l * kc (al l)) *
    ∑ᶠ (κ : Fin m → Kind B) (_ : (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R),
      ∫ t in Set.univ.pi fun a => rng W c i (κ a),
        diagramIntegrand W c i e₁ a₀ med lg d (fun a => (κ a, (pt W i M (κ a) (t a)).2 + x a)) α
def ind {m : ℕ} (A : Set (Fin m)) (y : ℝ) : Fin m → ℝ := fun b => if b ∈ A then y else 0
def ContourShiftAllVariables : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i _ => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
  ∀ m ≤ c.R, ∀ d : Dg m r n, d.Valid →
    term W c i e₁ e₂ M a₀ med lg d = termAt W c i e₁ e₂ M a₀ med lg d (fun _ => 3 * c.y) 0
def ContourShiftSinglePiece : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i K => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
  ∀ m ≤ c.R, ∀ (d : Dg m r n) a, d.Valid → d.IsInactiveVertex a → ‖termAt W c i e₁ e₂ M a₀ med lg d (fun _ => 3 * c.y) 0 -
    termAt W c i e₁ e₂ M a₀ med lg d (fun _ => 3 * c.y) (ind (d.piece a) c.y)‖ ≤ K
def ContourShiftPieceBound : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i K => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
  ∀ m ≤ c.R, ∀ (d : Dg m r n) a, d.Valid → d.IsInactiveVertex a →
    ‖termAt W c i e₁ e₂ M a₀ med lg d (fun _ => 3 * c.y) (ind (d.piece a) c.y)‖ ≤ K
def ResidueAtZeroIdentity : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i _ => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
  ∀ m ≤ c.R, ∀ (d : Dg m r n) l, d.Valid → d.LoneTrue l →
    term W c i e₁ e₂ M a₀ med lg (d.flip l) = term W c i e₁ e₂ M a₀ med lg d +
      termAt W c i e₁ e₂ M a₀ med lg (d.flip l) (Function.update (fun _ => 4 * W.ι i) l (-c.y)) 0
def ResidueRemainderBound : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i K => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
  ∀ m ≤ c.R, ∀ (d : Dg m r n) l, d.Valid → d.LoneTrue l →
    ‖termAt W c i e₁ e₂ M a₀ med lg (d.flip l) (Function.update (fun _ => 4 * W.ι i) l (-c.y)) 0‖ ≤ K

def Torus (sp : Prop) : Prop := ∀ (n : ℕ) (g : grp n sp), ∃ a : grp n sp, (a * g * a⁻¹).val.val.IsDiag
def KernLoc : Prop := ∀ (M : ℕ) (ς : ℝ), 0 < ς → ∃ K : ℝ, ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (q : ℕ) (E : ℕ → Submodule ℂ (G → ℂ)) (nq : ℕ → ℕ),
  BalanceStatements.Graded (V := Unit) (G := fun _ => G) (fun _ => q) (fun _ => E) M nq → ∀ L : ℕ,
  ∃ (d : ℕ) (e : Fin d → G → ℂ) (j : Fin d → ℕ), (∀ a, j a ≤ L ∧ e a ∈ E (j a)) ∧
    (∀ a b, ∫ x, e a x * conj (e b x) ∂μ = if a = b then 1 else 0) ∧
    (∀ k ≤ L, E k = Submodule.span ℂ (e '' {a | j a ≤ k})) ∧
    (∀ k x, ∑ a ∈ Finset.univ.filter (j · = k), ‖e a x‖ ^ 2 = (Finset.univ.filter (j · = k)).card) ∧
    (∀ g, ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ, (∀ a b, U a b ≠ 0 → j a = j b) ∧ ∀ a x, e a (g * x * g⁻¹) = ∑ b, U a b * e b x) ∧
    ∃ κ : G → ℂ, (∀ x x', κ (x⁻¹ * x') = ∑ a, ((q : ℝ) ^ (-(j a : ℝ) * ς / 2) : ℝ) * conj (e a x) * e a x') ∧
      (∀ k, ∀ f ∈ E k, (fun x => ∫ x', (‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) * f x' ∂μ) ∈ E k) ∧
      ∀ (k : ℕ) (h : G → ℂ), Continuous h → (∀ f ∈ E k, ∫ x, h x * f x ∂μ = 0) →
        ∫ x, ‖∫ x', (‖κ (x⁻¹ * x')‖ ^ 2 : ℝ) * h x' ∂μ‖ ^ 2 ∂μ ≤ (K * (q : ℝ) ^ (-((k : ℝ) + 1) * ς / 3)) ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ
def KernLin : Prop := ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (d : ℕ) (e : Fin d → X → ℂ)
  (w : Fin d → ℝ) (k : X → EuclideanSpace ℂ (Fin d)), (∀ a, Measurable (e a) ∧ (∃ b, ∀ x, ‖e a x‖ ≤ b) ∧ 0 ≤ w a) →
  (∀ a b, ∫ x, e a x * conj (e b x) ∂μ = if a = b then 1 else 0) → (∀ x a, k x a = Real.sqrt (w a) * conj (e a x)) → ∑ a, w a = 1 →
  (∀ (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) (h : X → ℂ), ‖T‖ ≤ 1 → Measurable h → (∃ b, ∀ x, ‖h x‖ ≤ b) →
    ‖∫ x, h x * inner ℂ (k x) (T (k x)) ∂μ‖ ^ 2 ≤
      ‖∫ x, h x * ∫ x', conj (h x') * (‖∑ a, (Real.sqrt (w a) : ℂ) * conj (e a x) * e a x'‖ ^ 2 : ℝ) ∂μ ∂μ‖) ∧
  ∀ (J : Type) [Fintype J] (S : Submodule ℂ (EuclideanSpace ℂ (Fin d × J))) (n : ℝ → ℝ), (∀ y > (0 : ℝ), (Module.finrank ℂ
      (Submodule.map S.starProjection.toLinearMap (Submodule.span ℂ {v | ∃ a t, y ≤ w a ∧ v = EuclideanSpace.single (a, t) 1})) : ℝ) ≤ n y) →
    IntegrableOn n (Set.Ioc 0 1) →
    ∫ x, ∑ t, ‖S.starProjection (BalanceStatements.tens (k x) (Pi.single t 1))‖ ^ 2 ∂μ ≤ ∫ y in Set.Ioc (0 : ℝ) 1, n y

def Tail : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → ∀ M : ℕ, ∃ r : ℕ, W.EventuallyWithUniformConstant fun i K => ∀ η : ℝ → ℂ,
  ContDiff ℝ r η → tsupport η ⊆ Set.Icc ((aa B - 1) * A9.lX W i) (A₁ B * A9.lX W i) → (∀ k ≤ r, ∀ ν, ‖iteratedDeriv k η ν‖ ≤ 1) →
  ∀ τ ∈ W.good i, ∀ u : ℂ, u.re = A9.σ W → |u.im| ≤ 4 * W.T i →
    ‖A9.act W i η (powerSeriesExp (lin fun p z => W.tracePowerAtPrime i p z.2 / (Real.sqrt (deg p) : ℂ))) u (W.ev i τ)‖ ≤ K * W.X i ^ (-(M : ℝ))
def ContourShiftOfVariables : Prop := ∀ (h d r : ℕ) (C : ℝ), 0 ≤ C → C + 2 ≤ r → ∃ K : ℝ, ∀ (vdm : Bool) (a b Bd j : ℝ) (p : ℂ[X]) (η : Fin h → ℝ → ℂ)
  (F : (Fin h → ℂ) → ℂ) (G : Finset (Fin h) → (Fin h → ℂ) → ℂ), (vdm = false → d = 0) → 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ j → p.Monic → p.natDegree = d →
  (∀ k, Test h r 1 (η k)) →
  (∀ A, let Rg : Set (Fin h → ℂ) := {z | ∀ k, if k ∈ A then a ≤ (z k).re ∧ (z k).re ≤ b else (z k).re = b}
    ContinuousOn (G A) Rg ∧ (∀ z ∈ Rg, ‖G A z‖ ≤ Bd * ∏ k, (1 + ‖z k‖) ^ C) ∧
    (∀ z ∈ Rg, ∀ k ∈ A, DifferentiableOn ℂ (fun w => G A (Function.update z k w)) {w | a < w.re ∧ w.re < b}) ∧
    ∀ z : Fin h → ℂ, (∀ k, (z k).re = b) → G A z = F z * ∏ k ∈ A, p.eval (exp (z k))) →
  ‖∫ t : Fin h → ℝ, A9.kz vdm (fun k => η k) 0 (fun k => b + t k * I) * (∏ k, exp (j * (b + t k * I))) * F (fun k => b + t k * I)‖ ≤
    K * Bd * Real.exp (a * j * h + (b - a) * j * d)
end ArtinGalois.MeanValueIntermediateSteps
