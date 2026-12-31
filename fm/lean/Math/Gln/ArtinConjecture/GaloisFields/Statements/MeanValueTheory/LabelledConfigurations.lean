import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Bias
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGalois.LabelledConfigurationBounds
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def MeanIntegralExchange : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.A3 c → B.toPlaces.HasBoundedNormMultiplicity → ∀ i (M σ Y l : ℝ) (a Θ : B.P → ℂ),
  0 < σ → 0 < Y → 1 ≤ l → (∀ p, pl p ∈ W.S → a p = 0) → (∀ p, ‖sh a σ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
  (∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → Summable (fun p => ‖sh a σ p * Θ (bar p)‖) → ∀ f ∈ W.LenK i l,
  W.placewiseMean i (f * cut (QuadraticExpSeries fun p g => W.x i p g) a Y) Θ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
    (Y : ℂ) ^ ((σ : ℂ) + t * I) * kk (σ + t * I) * D (sh a (σ + t * I)) Θ * W.placewiseMean i f (Θ + sh a (σ + t * I))
def res {R : Type} [CommRing R] (Q : B.P → Prop) (Φ : MvPowerSeries B.P R) : MvPowerSeries B.P R :=
  fun μ => if ∀ p ∈ μ.support, Q p then MvPowerSeries.coeff μ Φ else 0
def legSer (e₁ e₂ : ℝ) (r₁ r₂ k : ℕ) : MvPowerSeries B.P (W.Pt i → ℂ) :=
  res (fun p => (nm p : ℝ) ≤ W.T i ^ e₁) (W.V i) *
  res (fun p => W.T i ^ e₁ < nm p ∧ (nm p : ℝ) ≤ W.X i ^ (1 / 2 : ℝ)) (lin fun p z => W.x i p z.2) ^ r₁ *
  res (fun p => W.X i ^ (1 / 2 : ℝ) < nm p) (lin fun p z => W.x i p z.2 - β W c i e₂ p z) ^ r₂ *
  res (fun p => W.T i ^ e₁ < nm p) quad ^ k
def Ord (P : ∀ (B : Base) (_ : Consts) (_ _ : ℝ), TowerWithFamilies B → ℕ → Prop) : Prop :=
  ∀ c : Consts, ∃ f₁ : ℝ, ∀ e₁ ≥ f₁, ∃ f₂ : ℝ, ∀ e₂ ≥ f₂, ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B), N₀ ≤ W.N → W.Ax c →
    ∀ nB : ℕ, P B c e₁ e₂ W nB
def LegsBound : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyUpToEpsilonPower fun i K => ∀ a, Tame W c i nB a → ∀ r₁ r₂ k, r₁ + r₂ + k ≤ nB →
  ‖W.E i (cut (legSer W c i e₁ e₂ r₁ r₂ k) a (W.X i ^ (c.A - 1)))‖ ≤ K

def integrandP (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (gs : List (Grp B)) : ℂ :=
  cross W gs * D a₀ (TotalGroupData W gs) * W.placewiseMean i (fun g => (lo.map fun a => ∑' p, a p * W.x i p g).prod) (a₀ + TotalGroupData W gs) *
    (∫ o, (gs.map fun g => W.Γs i g.1 g.2 o).prod ∂W.μΩ i) * ((la.zip gs.tail).map fun x => pr x.1 (W.J x.2.2)).prod
def mainPartSum (e₂ : ℝ) (a₀ : B.P → ℂ) (med : List (B.P → ℂ)) {r : ℕ} (lg : Fin r → B.P → ℂ) : ℂ :=
  ∑ s : Finset (Fin r), (-1) ^ s.card * W.nu c i (W.ι i) fun cf => aux W c i e₂ s.card fun gs =>
    integrandP W i a₀ ((s.sort).map lg) (med ++ ((sᶜ).sort).map lg) ((0, cf) :: gs)
def Insert : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i K => ∀ a, Tame W c i nB a → ∀ r₁ r₂ k, r₁ + r₂ + k ≤ nB →
  ‖W.E i (cut (legSer W c i e₁ e₂ r₁ r₂ k) a (W.X i ^ (c.A - 1))) - (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
    let u : ℂ := (3 * W.ι i : ℝ) + t * I
    let a' := sh (part (W.T i ^ e₁) (W.X i ^ c.A) a) u
    ((W.X i ^ (c.A - 1) : ℝ) : ℂ) ^ u * kk u * pr a' a' ^ k * mainPartSum W c i e₂ (sh (part 0 (W.T i ^ e₁) a) u)
      (List.replicate r₁ (sh (part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a) u))
      fun _ : Fin r₂ => sh (part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a) u‖ ≤ K

structure Dg (m r n : ℕ) where
  s : Finset (Fin r)
  g : Fin m → Option (Fin r)
  cL : Fin r → Fin m
  cM : Fin n → Fin m
  Edges₂ : Finset (Fin m × Fin m)
  MarkedVertices : Finset (Fin m)
namespace Dg
variable {m r n : ℕ} (d : Dg m r n)
def Valid : Prop := (∀ a l, d.g a = some l → l ∈ d.s) ∧ (∀ l ∈ d.s, d.g (d.cL l) = some l) ∧ ∀ e ∈ d.Edges₂, e.1 < e.2
def comp (a : Fin m) : Set (Fin m) := {b | (SimpleGraph.fromRel fun x y => (x, y) ∈ d.Edges₂).Reachable a b}
def piece (a : Fin m) : Set (Fin m) := {b | b ∈ d.comp a ∧ d.g b = d.g a}
def IsInactiveVertex (a : Fin m) : Prop := (∃ l, d.g a = some l ∧ d.cL l ∉ d.piece a) ∨
  (d.g a = none ∧ (∀ b ∈ d.piece a, b ∉ d.MarkedVertices) ∧ (∀ l, d.cL l ∉ d.piece a) ∧ {k | d.cM k ∈ d.piece a}.ncard ≤ 1)
def legs (a : Fin m) : ℕ := {l | d.cL l ∈ d.comp a}.ncard + {k | d.cM k ∈ d.comp a}.ncard
def LoneTrue (l : Fin r) : Prop := l ∉ d.s ∧ (∀ b ∈ d.comp (d.cL l), d.g b = none ∧ b ∉ d.MarkedVertices) ∧ d.legs (d.cL l) ≤ 1
def flip (l : Fin r) : Dg m r n :=
  {d with s := insert l d.s, g := fun b => if b ∈ d.comp (d.cL l) then some l else d.g b}
def Rest : Prop := ∀ a, (∃ b ∈ d.comp a, b ∈ d.MarkedVertices) ∨ 2 ≤ d.legs a
end Dg
def Comb : Prop := ∀ m r n : ℕ, ∃ K : ℝ, ∀ (F : Dg m r n → ℂ) (b : ℝ), 0 ≤ b →
  (∀ d, d.Valid → (∃ a, d.IsInactiveVertex a) → ‖F d‖ ≤ b) → (∀ d l, d.Valid → d.LoneTrue l → ‖F d - F (d.flip l)‖ ≤ b) →
  (∀ d, d.Valid → d.Rest → ‖F d‖ ≤ b) → ‖∑ᶠ (d : Dg m r n) (_ : d.Valid), (-1) ^ d.s.card * F d‖ ≤ K * b

section term
variable {m r n : ℕ} (e₁ e₂ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n)
def diagramIntegrand (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) : ℂ :=
  (∏ a, ∏ b, if a < b then
    (let γ := if d.g a = d.g b then 0 else α a + α b
     if (a, b) ∈ d.Edges₂ then pfG W γ (ξ a) (ξ b) - regularPairFactor W (W.T i ^ e₁) γ (ξ a) (ξ b) else regularPairFactor W (W.T i ^ e₁) γ (ξ a) (ξ b))
    else 1) *
  (∏ a, if a ∈ d.MarkedVertices then src W a₀ (α a) (ξ a) - srcReg W (W.T i ^ e₁) a₀ (α a) (ξ a) else srcReg W (W.T i ^ e₁) a₀ (α a) (ξ a)) *
  (∏ l, pr (lg l) (sh (chG W (ξ (d.cL l))) (if l ∈ d.s then 0 else α (d.cL l)))) *
  (∏ k, pr (med k) (sh (chG W (ξ (d.cM k))) (α (d.cM k)))) * (∏ a, wt W c i (ξ a)) *
  W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (ξ a)) (α a)) * ∫ o, ∏ a, W.Γs i (α a) (kindPointMembers (ξ a)) o ∂W.μΩ i
def term : ℂ := ((2 * Real.pi : ℂ) ^ (m + d.s.card))⁻¹ * ∫ θ : d.s → ℝ,
  let al : d.s → ℂ := fun l => ((4 * W.ι i : ℝ) : ℂ) + θ l * I
  let α : Fin m → ℂ := fun a => match d.g a with | none => 0 | some l => if h : l ∈ d.s then al ⟨l, h⟩ else 0
  (∏ l, ((W.T i ^ e₂ : ℝ) : ℂ) ^ al l * kk (al l)) *
    ∑ᶠ (κ : Fin m → Kind B) (_ : (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R),
      ∫ t in Set.univ.pi fun a => rng W c i (κ a), diagramIntegrand W c i e₁ a₀ med lg d (fun a => pt W i M (κ a) (t a)) α
end term
def AllLegs (c : Consts) (e₁ : ℝ) {B : Base} (W : TowerWithFamilies B) (nB : ℕ) (i : W.Fam)
    (P : Set B.Form → (B.P → ℂ) → ∀ n r : ℕ, (Fin n → B.P → ℂ) → (Fin r → B.P → ℂ) → Prop) : Prop :=
  ∀ M, Choice W c i M → ∀ a₀ n r (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ), Legs W c i nB e₁ a₀ (List.ofFn med) lg →
    P M a₀ n r med lg
def Expand : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i K => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
  ‖main W c i e₂ (· ≤ c.R) a₀ (List.ofFn med) lg - ∑ m ∈ Finset.range (c.R + 1), ((m.factorial : ℂ))⁻¹ *
    ∑ᶠ (d : Dg m r n) (_ : d.Valid), (-1) ^ d.s.card * term W c i e₁ e₂ M a₀ med lg d‖ ≤ K
def InactivePieceBound : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i K => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
  ∀ m ≤ c.R, ∀ d : Dg m r n, d.Valid → (∃ a, d.IsInactiveVertex a) → ‖term W c i e₁ e₂ M a₀ med lg d‖ ≤ K
def LoneGroupBound : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i K => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
  ∀ m ≤ c.R, ∀ (d : Dg m r n) l, d.Valid → d.LoneTrue l →
    ‖term W c i e₁ e₂ M a₀ med lg d - term W c i e₁ e₂ M a₀ med lg (d.flip l)‖ ≤ K
def Rest : Prop := Ord fun _ c e₁ e₂ W nB => W.EventuallyUpToEpsilonPower fun i K => AllLegs c e₁ W nB i fun M a₀ n r med lg =>
  ∀ m ≤ c.R, ∀ d : Dg m r n, d.Valid → d.Rest → ‖term W c i e₁ e₂ M a₀ med lg d‖ ≤ K
def Move : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → ∀ m : ℕ, W.EventuallyWithUniformConstant fun i K => ∀ σ σ', W.ι i ≤ σ → σ ≤ σ' →
  σ' ≤ 2 * c.y → ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ),
    (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ σ ≤ ξ.2.re ∧ ξ.2.re ≤ σ') → ‖Φ cf‖ ≤ b) →
    (∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → ContinuousOn (fun s : Fin k → ℂ => Φ (List.ofFn fun a => (π a, s a)))
      {s | ∀ a, σ ≤ (s a).re ∧ (s a).re ≤ σ'} ∧ ∀ t : Fin k → ℝ,
        DifferentiableOn ℂ (fun w : ℂ => Φ (List.ofFn fun a => (π a, w + t a * I))) {w | σ < w.re ∧ w.re < σ'}) →
    ‖W.nu c i σ Φ - W.nu c i σ' Φ‖ ≤ K * W.X i ^ (-(m : ℝ)) * b
end ArtinGalois.LabelledConfigurationBounds
