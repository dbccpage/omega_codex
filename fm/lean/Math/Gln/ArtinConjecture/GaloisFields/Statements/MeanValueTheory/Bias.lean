import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.MassAndRank
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGalois.LabelledConfigurationBounds
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def lengthTruncationV (cf : List (Ptc B)) (Y : ℝ) (z : W.Pt i) : ℂ :=
  ∑ᶠ x : (B.P →₀ ℕ) × (Fin cf.length → ℕ+),
    (η₀ (Real.log ((len x.1 * ∏ a, ((x.2 a : ℕ) : ℝ)) / Y)) : ℂ) * mono (W.J cf) x.1 * MvPowerSeries.coeff x.1 (W.V i) z *
      ∏ a, W.Γ i (cf.get a).1 (cf.get a).2 (x.2 a) z.1
def β (e₂ : ℝ) (p : B.P) (z : W.Pt i) : ℂ :=
  if W.X i ^ (1 / 2 : ℝ) < nm p then W.nu c i (W.ι i) fun cf => W.J cf (bar p) * lengthTruncationV W i cf (W.T i ^ e₂) z else 0
def bias (e₂ : ℝ) (a : B.P → ℂ) (z : W.Pt i) : ℂ := ∑' p, a p * β W c i e₂ p z
def V0 (e₂ : ℝ) : MvPowerSeries B.P (W.Pt i → ℂ) := QuadraticExpSeries fun p z => W.x i p z.2 - β W c i e₂ p z

def ExponentialFiniteSumIdentity : Prop := ∀ (B : Places), B.HasBoundedNormMultiplicity → ∀ (l a : B.P → ℂ), (Function.support a).Finite →
  HasSum (fun μ : B.P →₀ ℕ => mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l)) (exp (∑' p, a p * l p - pr a a / 2)) ∧
  Summable fun μ : B.P →₀ ℕ => ‖mono a μ * MvPowerSeries.coeff μ (QuadraticExpSeries l)‖
def CutInt : Prop := (∀ m σ : ℝ, 0 < m → 0 < σ →
    (η₀ (-Real.log m) : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, (m : ℂ) ^ ((σ : ℂ) + t * I) * kk (σ + t * I)) ∧
  ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ G 0 = 1 ∧ (∀ α : ℂ, 0 < α.re → kk α = G α / α) ∧
    ∀ (r : ℕ) (b : ℝ), ∃ K, ∀ α : ℂ, |α.re| ≤ b → ‖G α‖ ≤ K * (1 + ‖α‖) ^ (-(r : ℝ))
def BiasLengthSymmetrySize₂ : Prop := ∀ (c : Consts) (e₂ : ℝ), 0 ≤ e₂ → ∃ C' : ℝ, ∀ (B : Base) (W : TowerWithFamilies B), W.Ax c → ∀ nB : ℕ,
  W.EventuallyWithUniformConstant fun i K => (∀ p, β W c i e₂ p ∈ W.Len i (K * W.T i ^ e₂) ∧ β W c i e₂ (bar p) = star (β W c i e₂ p)) ∧
    ∀ a, Tame W c i nB a → ∀ u : ℂ, (2 * W.ι i ≤ u.re ∨ (0 ≤ u.re ∧ ∀ p, W.X i ^ c.A < nm p → a p = 0)) →
      bias W c i e₂ (sh a u) ∈ W.Len i (K * W.T i ^ e₂) ∧
      W.nrm i 2 (bias W c i e₂ (sh a u)) ≤ K * W.T i ^ C' * W.X i ^ (-u.re / 2)
def BiasedMeanEstimate : Prop := ∀ c : Consts, ∃ e₀ : ℝ, ∀ e₂ ≥ e₀, ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B), N₀ ≤ W.N → W.Ax c → ∀ nB : ℕ,
  W.EventuallyUpToEpsilonPower fun i K => ∀ a, Tame W c i nB a → ‖W.E i (cut (V0 W c i e₂) a (W.X i ^ (c.A - 1)))‖ ≤ K
def coefficientwiseIntegralV (e₂ : ℝ) {U : Type} [MeasurableSpace U] (m : Measure U) (G : U → ℂ) (a : U → B.P → ℂ) : W.Pt i → ℂ :=
  ∑ᶠ μ : B.P →₀ ℕ, (∫ u, G u * mono (a u) μ ∂m) • MvPowerSeries.coeff μ (V0 W c i e₂)
def IntegratedMeanBound : Prop := ∀ c : Consts, ∃ e₀ : ℝ, ∀ e₂ ≥ e₀, ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B), N₀ ≤ W.N → W.Ax c → ∀ nB : ℕ,
  W.EventuallyUpToEpsilonPower fun i K => ∀ (U : Type) [MeasurableSpace U] (m : Measure U) (G : U → ℂ) (a : U → B.P → ℂ), Integrable G m →
    (∀ p, Measurable fun u => a u p) → (∀ u, Tame W c i nB (a u)) →
    (∀ μ, W.X i ^ (c.A - 1) < len μ → ∫ u, G u * mono (a u) μ ∂m = 0) →
    ‖W.E i (coefficientwiseIntegralV W c i e₂ m G a)‖ ≤ K * ∫ u, ‖G u‖ ∂m

abbrev Grp (B : Base) := ℂ × List (Ptc B)
def aux (e₂ : ℝ) : ℕ → (List (Grp B) → ℂ) → ℂ
  | 0, Φ => Φ []
  | k + 1, Φ => (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ((W.T i ^ e₂ : ℝ) : ℂ) ^ ((4 * W.ι i : ℝ) + t * I) * kk ((4 * W.ι i : ℝ) + t * I) *
      W.nu c i (W.ι i) fun cf => aux e₂ k fun gs => Φ ((((4 * W.ι i : ℝ) : ℂ) + t * I, cf) :: gs)
def TotalGroupData (gs : List (Grp B)) : B.P → ℂ := (gs.map fun g => sh (W.J g.2) g.1).sum
def cross : List (Grp B) → ℂ
  | [] => 1
  | g :: gs => (gs.map fun g' => (g.2.map fun ξ => (g'.2.map fun ξ₁ => W.pf (g.1 + g'.1) ξ ξ₁).prod).prod).prod * cross gs
def integrand (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (gs : List (Grp B)) : ℂ :=
  cross W gs * D a₀ (TotalGroupData W gs) * W.placewiseMean i 1 (a₀ + TotalGroupData W gs) * (∫ o, (gs.map fun g => W.Γs i g.1 g.2 o).prod ∂W.μΩ i) *
    ((la.zip gs.tail).map fun x => pr x.1 (W.J x.2.2)).prod * (lo.map fun a => pr a (TotalGroupData W gs)).prod
def rkG (gs : List (Grp B)) : ℕ := (gs.map fun g => rkL g.2).sum
def main (e₂ : ℝ) (Q : ℕ → Prop) (a₀ : B.P → ℂ) (med : List (B.P → ℂ)) {r : ℕ} (lg : Fin r → B.P → ℂ) : ℂ :=
  ∑ s : Finset (Fin r), (-1) ^ s.card * W.nu c i (W.ι i) fun cf => aux W c i e₂ s.card fun gs =>
    if Q (rkG ((0, cf) :: gs)) then
      integrand W i a₀ ((s.sort).map lg) (med ++ ((sᶜ).sort).map lg) ((0, cf) :: gs) else 0
def Supp (lo hi : ℝ) (a : B.P → ℂ) : Prop := ∀ p, a p ≠ 0 → lo < nm p ∧ (nm p : ℝ) ≤ hi
def Legs (nB : ℕ) (e₁ : ℝ) (a₀ : B.P → ℂ) (med : List (B.P → ℂ)) {r : ℕ} (lg : Fin r → B.P → ℂ) : Prop :=
  r ≤ 2 * c.A ∧ med.length ≤ nB ∧ Source W c i nB e₁ a₀ ∧
  (∀ a ∈ med, Tame W c i nB a ∧ Supp (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a) ∧
  ∀ k, Tame W c i nB (lg k) ∧ Supp (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) (lg k)
def Core : Prop := ∀ c : Consts, ∃ e₀ : ℝ, ∀ e₁ ≥ e₀, ∃ e₀' : ℝ, ∀ e₂ ≥ e₀', ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B),
  N₀ ≤ W.N → W.Ax c → ∀ nB : ℕ, W.EventuallyUpToEpsilonPower fun i K => ∀ a₀ med (r : ℕ) (lg : Fin r → B.P → ℂ), Legs W c i nB e₁ a₀ med lg →
    ‖main W c i e₂ (· ≤ c.R) a₀ med lg‖ ≤ K
def High : Prop := ∀ (c : Consts) (e₁ e₂ : ℝ), 0 ≤ e₁ → 0 ≤ e₂ → ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B),
  N₀ ≤ W.N → W.Ax c → ∀ nB : ℕ, W.EventuallyWithUniformConstant fun i K => ∀ a₀ med (r : ℕ) (lg : Fin r → B.P → ℂ), Legs W c i nB e₁ a₀ med lg →
    ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ u : ℂ, 0 ≤ u.re → ‖g u‖ ≤ W.T i) →
    ‖∫ t : ℝ, let u : ℂ := (3 * W.ι i : ℝ) + t * I
      ((W.X i ^ (c.A - 1) : ℝ) : ℂ) ^ u * kk u * g u *
        main W c i e₂ (c.R < ·) (sh a₀ u) (med.map (sh · u)) fun k => sh (lg k) u‖ ≤ K
def wick (Θ : B.P → ℂ) : ℕ → List (B.P → ℂ) → ℂ
  | _, [] => 1
  | 0, _ :: _ => 0
  | n + 1, a :: l => pr a Θ * wick Θ n l + ∑ k : Fin l.length, pr a (l.get k) * wick Θ n (l.eraseIdx k)
def Wick : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.A3 c → B.toPlaces.HasBoundedNormMultiplicity → ∀ (M : ℝ) (r : ℕ), ∃ K, ∀ i (Y L : ℝ) (Θ : B.P → ℂ)
  (l : List (B.P → ℂ)), 1 ≤ Y → 1 ≤ L → l.length ≤ r → (∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
  (∀ a ∈ l, (Function.support a).Finite ∧ (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ) ∧ (a p ≠ 0 → Y < nm p ∧ pl p ∉ W.S)) ∧
    ‖pr a Θ‖ ≤ L ∧ ∀ a' ∈ l, ‖pr a a'‖ ≤ L) →
  ‖W.placewiseMean i (fun g => (l.map fun a => ∑' p, a p * W.x i p g).prod) Θ - W.placewiseMean i 1 Θ * wick Θ r l‖ ≤
    K * L ^ r * Y ^ (-c.ϑ / 2)
def Tree : Prop := ∀ (Ξ : Type) [MeasurableSpace Ξ] (m : Measure Ξ) [SigmaFinite m] (n : ℕ) (par : Fin (n + 1) → Fin (n + 1))
  (s : Fin (n + 1) → Ξ → Ξ → ℝ≥0∞) (ρ : Ξ → ℝ≥0∞) (κ : ℝ≥0∞), (∀ a, a ≠ 0 → par a < a) →
  (∀ a, Measurable (Function.uncurry (s a))) → Measurable ρ → (∀ a ξ, ∫⁻ ξ₁, s a ξ ξ₁ ∂m ≤ κ) → ∫⁻ ξ, ρ ξ ∂m ≤ κ →
  ∫⁻ ξ : Fin (n + 1) → Ξ, ρ (ξ 0) * ∏ a ∈ Finset.univ.erase 0, s a (ξ (par a)) (ξ a) ∂(Measure.pi fun _ => m) ≤ κ ^ (n + 1)
end ArtinGalois.LabelledConfigurationBounds
