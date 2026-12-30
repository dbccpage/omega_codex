import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.GammaData
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralMeasure
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AsaiFamilyMasses
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places

section abs
variable {B : Base} (W : TowerWithFamilies B)
def Apm (c : ℤˣ) (a : B.P → ℂ) : ℂ := exp (((c : ℤ) : ℂ) * ∑' p, mu p * a p / (Real.sqrt (deg p) : ℂ) + pr a a / 2)
def IsAs (c : ℤˣ) (π : B.Form) (G : ℂ → ℂ) : Prop := AnalyticOnNhd ℂ G {u | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} ∧
  ∀ u : ℂ, 1 / 2 < u.re → G u = u * Apm c (sh (W.dat π) u)
def AsC (c : ℤˣ) (π : B.Form) : ℂ → ℂ := if h : ∃ G, IsAs W c π G then h.choose else 0
def IsEntireRankinSelbergExtension (π π' : B.Form) (G : ℂ → ℂ) : Prop := Differentiable ℂ G ∧
  ∀ z : ℂ, 0 < z.re → G z = (if π = π' then z else 1) * D (sh (W.dat π) z) (st (W.dat π'))
def ContinuedRankinSelbergFunction (π π' : B.Form) (z : ℂ) : ℂ :=
  (if h : ∃ G, IsEntireRankinSelbergExtension W π π' G then h.choose z else 0) / (if π = π' then z else 1)
def pfE (ξ ξ₁ : TowerWithFamilies.Ptc B) : ℂ := ContinuedRankinSelbergFunction W (B.star ξ.1) ξ₁.1 (-ξ.2 - ξ₁.2) * ContinuedRankinSelbergFunction W ξ.1 (B.star ξ₁.1) (ξ.2 + ξ₁.2) *
  (ContinuedRankinSelbergFunction W ξ.1 ξ₁.1 (ξ.2 - ξ₁.2))⁻¹ * (ContinuedRankinSelbergFunction W ξ₁.1 ξ.1 (ξ₁.2 - ξ.2))⁻¹
def Reg (ϑ : ℝ) {m m' : ℕ} (σ : ℝ) (z : (Fin m → ℂ) × (Fin m' → ℂ)) : Prop :=
  (∀ i, |(z.1 i).re - σ| < ϑ / 8) ∧ ∀ j, -σ - ϑ / 8 < (z.2 j).re
def IsMean (ϑ : ℝ) (i : W.Fam) (f : W.K → ℂ) {m m' : ℕ} (π : Fin m → B.Form) (ρ : Fin m' → B.Form)
    (G : (Fin m → ℂ) × (Fin m' → ℂ) → ℂ) : Prop := DifferentiableOn ℂ G {z | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z} ∧
  ∀ z, Reg ϑ 0 z → G z = W.placewiseMean i f (∑ j, sh (W.dat (ρ j)) (z.2 j) - ∑ a, sh (W.dat (π a)) (z.1 a))
def ContinuedMean (ϑ : ℝ) (i : W.Fam) (f : W.K → ℂ) {m : ℕ} (π : Fin m → B.Form) (s : Fin m → ℂ) : ℂ :=
  if h : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G then h.choose (s, -s) else 0
def AsaiGrowthBound (r : ℕ) (C : ℝ) : Prop := ∀ e > (0 : ℝ), ∃ K : ℝ, ∀ c π, B.rank π ≤ r → ∀ z : ℂ, -1 / ((r : ℝ) ^ 2 + 1) ≤ z.re → z.re ≤ 1 →
  ‖AsC W c π (z / 2)‖ ≤ K * ‖z + 1‖ * (B.cond π * (1 + ‖z‖)) ^ (C * max (-z.re) 0 + e)
def th (R : ℕ) : ℝ := 1 / ((R : ℝ) ^ 2 + 1)
def line {m : ℕ} (σ : ℝ) (t : Fin m → ℝ) : Fin m → ℂ := fun a => σ + t a * I
abbrev Cf (B : Base) (r : ℕ) : Type := Σ m : Fin (r + 1), {π : Fin m → B.Form // ∑ a, B.rank (π a) = r}
def Cc {m : ℕ} (π : Fin m → B.Form) (t : Fin m → ℝ) : ℝ := ∏ a, B.cond (π a) * (1 + |t a|)
end abs

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
def epsF (f g : RamanujanSelberg.Form k) : ℂ → ℂ := if h : ∃ e : ℂ → ℂ, ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ φ ψ η D Φ, ArtinGalois.Par.OfForm r f φ →
  ArtinGalois.Par.OfForm r g ψ → ArtinGalois.Par.IsTensorFamily₃ φ ψ η → ArtinGalois.Par.StdPsi D → ArtinGalois.Par.IsGeometricFrobeniusFamily Φ →
  ∀ s, ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s = e s then h.choose else 0
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k)
def eps (i : Fam Tw) (π : Form k) (s : ℂ) : ℂ :=
  if h : ∃ t ∈ i.2.1, ∃ f, Tw.Member i.1 t f then epsF h.choose_spec.2.choose π.out.1 (1 / 2 + s) else 0
def gam (π : Form k) (s : ℂ) : ℂ := gamInf Tw (fun w => if h : ∃ P, ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ φ, ArtinGalois.Par.OfForm r π.out.1 φ →
  φ.co w (IsTotallyComplex.isComplex w) = P then h.choose else 0) s
variable (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
abbrev W0 : TowerWithFamilies (base T) := world T Tw n gc (fun _ _ _ => 0) fun _ _ => 0
def om (i : Fam Tw) (π : Form k) (s : ℂ) : ℂ := eps Tw i π s * gam Tw π s *
  (AsC (W0 T Tw n gc) 1 (conjugateDualForm π) (-s) / (-s)) * (AsC (W0 T Tw n gc) (-1) π s / s) / ((W0 T Tw n gc).Res π : ℂ)
def PartialRankinSelbergEulerProduct (i : Fam Tw) (τ : Mem Tw i) (π : Form k) (u : ℂ) : ℂ := let W := W0 T Tw n gc
  exp (∑' p, sh (W.dat π) u p * (W.tracePowerAtPrime i p (W.ev i τ).2 / (Real.sqrt (deg p) : ℂ)))
structure ConfigurationMeasure (k : Fld) [NumberField k] [IsCMField k] where
  ν : ∀ {m : ℕ}, (Fin m → Form k) → Measure (Fin m → ℝ)
  d : ∀ {m : ℕ}, (Fin m → Form k) → (Fin m → ℝ) → ℂ
  fin : ∀ m (π : Fin m → Form k), IsFiniteMeasure (ν π) ∧ Measurable (d π) ∧ ∀ t, ‖d π t‖ ≤ 1
  sym : ∀ m (π : Fin m → Form k) (e : Equiv.Perm (Fin m)), ν (π ∘ e) = (ν π).map (· ∘ e) ∧ ∀ t, d (π ∘ e) (t ∘ e) = d π t
structure GeometricSideData (Tw : Tower2 k) (n : ℕ) where
  m : ∀ i, Mem Tw i → ℂ
  E : Fam Tw → ℕ → (((v : (places k).V) → grp n ((places k).split v)) → ℂ) → ℂ
variable {Tw n} (G : GeometricSideData Tw n)
def Split (O : ℝ) (M₀ : ℝ) : Prop := let W := W0 T Tw n gc
  (∀ i l, ∀ f ∈ W.LenK i l, ∑ τ : W.Mem i, G.m i τ * f (W.ev i τ).2 = (∫ g, f g ∂W.μK) + ∑ r ∈ Finset.Icc 1 n, G.E i r f) ∧
  ∀ M, M₀ < M → M < 2 * M₀ → ∃ C : ℝ, ∀ i l, 1 ≤ l → ∀ f ∈ W.LenK i l, ∀ r ∈ Finset.Icc 1 n,
    ‖G.E i r f‖ ≤ C * (W.X i * l) ^ O * (l * W.T i ^ (-(r * (W.N - r) : ℝ))) ^ M * W.integralLpNorm 2 f
def Mass : Prop := let W := W0 T Tw n gc
  ∃ (c : ℂ) (C : ℝ), 0 < C ∧ ∀ i τ, ∃ (π : Form k) (b x : ℝ), π.out.1.n = W.N ∧ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 ≤ C * W.X i ∧
    (∀ p, pl p ∉ W.S → W.dat π p = W.tracePowerAtPrime i p (W.ev i τ).2 / (Real.sqrt (deg p * nm p) : ℂ)) ∧
    C⁻¹ * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ)) ≤ b ∧ b ≤ C * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ)) ∧ 0 < x ∧
    AsC W (-1) π 0 = 0 ∧ deriv (AsC W (-1) π) 0 = x ∧ G.m i τ * x = c * b
def EpsilonIntegralIdentity (R r : ℕ) (η C O M : ℝ) (Ω : ConfigurationMeasure k) : Prop := let W := W0 T Tw n gc
  (∀ i l, ∀ f ∈ W.LenK i l,
    (∀ c : Cf (base T) r, Integrable (fun t => (∏ a, eps Tw i (c.2.1 a) (line M t a)) * ContinuedMean W (th R) i f c.2.1 (line M t)) (Ω.ν c.2.1)) ∧
    HasSum (fun c : Cf (base T) r => ((c.1.val.factorial : ℂ))⁻¹ *
      ∫ t, (∏ a, eps Tw i (c.2.1 a) (line M t a)) * ContinuedMean W (th R) i f c.2.1 (line M t) * Ω.d c.2.1 t ∂Ω.ν c.2.1) (G.E i r f)) ∧
  ∃ K₁ : ℝ, ∀ i, ∑' c : Cf (base T) r, ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (η * M) * ∏ a, ‖eps Tw i (c.2.1 a) (line M t a)‖) ∂Ω.ν c.2.1 ≤
    ENNReal.ofReal (K₁ * W.X i ^ (O - r * M) * W.T i ^ (C * M))
variable (Tw n)
def IsCompletedContinuation (π : Form k) (M : ℝ) (g : ℂ → ℂ) : Prop := DifferentiableOn ℂ g {u | -2 < u.re ∧ u.re < M} ∧
  ∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → g u = u * gam Tw π u * Apm 1 (sh ((W0 T Tw n gc).dat (conjugateDualForm π)) (-u))
def ContinuationPolynomialGrowth (r : ℕ) (M M' : ℝ) (Ω : ConfigurationMeasure k) : Prop := let W := W0 T Tw n gc
  ∀ c : Cf (base T) r, ∃ g : Fin c.1 → ℂ → ℂ, (∀ a, IsCompletedContinuation T Tw n gc (c.2.1 a) M' (g a) ∧
      ∃ A A' : ℝ, ∀ u : ℂ, -1 ≤ u.re → u.re ≤ M → ‖g a u‖ ≤ A * (1 + ‖u‖) ^ A') ∧
    ∀ F : (Fin c.1 → ℝ) → ℂ, Continuous F → HasCompactSupport F → ∫ t, F t * Ω.d c.2.1 t ∂Ω.ν c.2.1 =
      ((2 * Real.pi : ℂ) ^ c.1.val)⁻¹ * ∫ t, F t * (∏ a, g a (line M t a) / line M t a *
        Apm (-1) (sh (W.dat (c.2.1 a)) (line M t a)) / (W.Res (c.2.1 a) : ℂ)) *
        ∏ a, ∏ b, if a < b then pfE W (c.2.1 a, line M t a) (c.2.1 b, line M t b) else 1
variable {Tw n}
def ThirdConditionOfRank (R r : ℕ) : Prop := let W := W0 T Tw n gc
  ∀ σ ∈ ({th R / 20, th R / 10} : Set ℝ),
    let dn := fun i (c : Cf (base T) r) (t : Fin c.1 → ℝ) => (∏ a, om T Tw n gc i (c.2.1 a) (line σ t a)) *
      ∏ a, ∏ b, if a < b then W.pf 0 (c.2.1 a, line σ t a) (c.2.1 b, line σ t b) else 1
    (∀ i l, ∀ f ∈ W.LenK i l, HasSum (fun c : Cf (base T) r => ((c.1.val.factorial : ℂ) * (2 * Real.pi) ^ c.1.val)⁻¹ *
      ∫ t, dn i c t * W.placewiseMean i f (W.J (List.ofFn fun a => (c.2.1 a, line σ t a)))) (G.E i r f))
def ConductorMomentBound (Tw : Tower2 k) (n R r : ℕ) (C C' : ℝ) : Prop := let W := W0 T Tw n gc
  ∀ σ ∈ ({th R / 20, th R / 10} : Set ℝ), ∃ K₁ : ℝ, ∀ i, ∑' c : Cf (base T) r, ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ C *
    ‖(∏ a, om T Tw n gc i (c.2.1 a) (line σ t a)) *
      ∏ a, ∏ b, if a < b then W.pf 0 (c.2.1 a, line σ t a) (c.2.1 b, line σ t b) else 1‖) ≤
    ENNReal.ofReal (K₁ * W.T i ^ C' * W.X i ^ (-(r * σ)))
def ForallTwistData (P : ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K), ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS → ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L] (hS : Setting k k' L K)
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants), BaseField k → P k k' L K hS T gc
def AsaiContinuation : Prop := ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∀ Tw n c π, (∃ g, IsAs (W0 T Tw n gc) c π g) ∧ ∃ C : ℝ, ∀ u : ℂ,
  -th π.out.1.n / 2 ≤ u.re → ‖AsC (W0 T Tw n gc) c π u‖ ≤ C * Real.exp (‖u‖ ^ (3 / 2 : ℝ))
def L1D : Prop := ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ C : ℝ, ∀ Tw n, ∀ σ ≥ (1 : ℝ), ∃ K₁ : ℝ, ∀ π π',
  (base T).rank π ≤ R → (base T).rank π' ≤ R → ∃ g, IsEntireRankinSelbergExtension (W0 T Tw n gc) π π' g ∧ ∀ z : ℂ, -σ ≤ z.re → z.re ≤ 1 →
    ‖g z‖ ≤ K₁ * ((base T).cond π * (base T).cond π' * (2 + ‖z‖)) ^ (C * σ)
def L6 : Prop := ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ O : ℝ, ∀ Tw : Tower2 _, Tw.N = 2 * n + 1 →
  ∀ σ₀ : ℝ, ∃ K₁ : ℝ, ∀ i l, 1 ≤ l → ∀ f ∈ (W0 T Tw n gc).LenK i l, ∀ (m m' : ℕ) (π : Fin m → _) (ρ : Fin m' → _),
    ∑ a, (base T).rank (π a) ≤ R → ∑ a, (base T).rank (ρ a) ≤ 2 * R → ∃ g, IsMean (W0 T Tw n gc) (th R) i f π ρ g ∧
      ∀ σ z, 0 ≤ σ → σ ≤ σ₀ → Reg (th R) σ z → ‖g z‖ ≤ K₁ * l ^ (σ + O) * (W0 T Tw n gc).integralLpNorm 2 f
def L6H : Prop := ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ (n₀ : ℕ) (σ₁ : ℝ), ∀ n ≥ n₀, ∀ Tw : Tower2 _, Tw.N = 2 * n + 1 →
  ∀ i (m : ℕ) (π : Fin m → _) σ t, ∑ a, (base T).rank (π a) ≤ R → σ₁ ≤ σ →
    ‖ContinuedMean (W0 T Tw n gc) (th R) i 1 π (line σ t) - 1‖ ≤ 1 / 2
def FamilyFunctionalEquation₃ : Prop := ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 _) n π, Tw.N = 2 * n + 1 → (base T).rank π < Tw.N →
  (∀ i τ, ∃ g g' : ℂ → ℂ, Differentiable ℂ g ∧ Differentiable ℂ g' ∧ ArtinGalois.AutomorphicAnalyticInputs.FinOrd g ∧ ArtinGalois.AutomorphicAnalyticInputs.FinOrd g' ∧
    (∀ u : ℂ, 1 / 2 < u.re → g u = PartialRankinSelbergEulerProduct T Tw n gc i τ π u ∧ g' u = PartialRankinSelbergEulerProduct T Tw n gc i τ (conjugateDualForm π) u) ∧
    ∀ u : ℂ, u.re ≤ 0 → g u = eps Tw i π u * gam Tw π u * g' (-u)) ∧
  ∀ x₀ : ℝ, ∃ K₁ > (0 : ℝ), ∀ i, Differentiable ℂ (eps Tw i π) ∧ ∀ u : ℂ, |u.re| ≤ x₀ →
    K₁⁻¹ * Tw.X i.1 ^ (-((base T).rank π * u.re)) ≤ ‖eps Tw i π u‖ ∧ ‖eps Tw i π u‖ ≤ K₁ * Tw.X i.1 ^ (-((base T).rank π * u.re))
def WeightSizeAndSymmetry : Prop := ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ κ > (0 : ℝ), ∀ (Tw : Tower2 _) n, Tw.N = 2 * n + 1 → R < Tw.N →
  (∃ K₁ : ℝ, ∀ i π (s : ℂ), (base T).rank π ≤ R → 0 ≤ s.re → s.re ≤ th R / 10 → ‖eps Tw i π s * gam Tw π s‖ ≤
    K₁ * max (Tw.T i.1 ^ (base T).rank π) (((base T).cond π * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * s.re))) ∧
  ∀ i π (s : ℂ), (base T).rank π ≤ R → 0 < s.re → s.re ≤ th R / 10 →
    om T Tw n gc i (conjugateDualForm π) (star s) = star (om T Tw n gc i π s)
def Geo : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ η > (0 : ℝ), ∃ (C : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∃ O M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ g₀ : ℕ, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → g₀ ≤ Tw.Gap → ∃ G : GeometricSideData Tw n, Split T gc G O M₀ ∧ Mass T gc G ∧
    ∀ M, M₀ < M → M < 2 * M₀ → ∃ Ω : ConfigurationMeasure k, ∀ r ∈ Finset.Icc 1 R, EpsilonIntegralIdentity T gc G R r η C O M Ω
def PrimeRankTowersExist : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ N g : ℕ, N.Prime → Odd N →
  ∃ Tw : Tower2 k, Tw.N = N ∧ g ≤ Tw.Gap ∧ ∀ e₀, ∃ i : Fam Tw, e₀ ≤ i.1
def P8 (R r : ℕ) : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => (∃ C, ∀ Tw n, AsaiGrowthBound (W0 T Tw n gc) r C) ∧
  ∀ η > (0 : ℝ), ∀ C C₂ : ℝ, ∃ (C' : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ O : ℝ, ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ g₀ : ℕ, ∀ Tw : Tower2 k,
    Tw.N = 2 * n + 1 → g₀ ≤ Tw.Gap → (∀ e₀, ∃ i : Fam Tw, e₀ ≤ i.1) → ∀ G : GeometricSideData Tw n, Split T gc G O M₀ →
    (∀ M, M₀ < M → M < 2 * M₀ → ∃ Ω : ConfigurationMeasure k, ∀ r' ∈ Finset.Icc 1 R, EpsilonIntegralIdentity T gc G R r' η C O M Ω) →
    ∀ r' ∈ Finset.Icc 1 r, ThirdConditionOfRank T gc G R r' ∧ ConductorMomentBound T gc Tw n R r' C₂ C' ∧ ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ →
      EpsilonIntegralIdentity T gc G R r' η C O M Ω → ContinuationPolynomialGrowth T Tw n gc r' M (2 * M₀) Ω
def AsaiSignTwistExists : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T _ => ∃ (u : (places k).V → Circle) (P : Finset (places k).V), ∀ R : ℕ, ∃ C : ℝ,
  ∀ π : Form k, (base T).rank π ≤ R → ∃ π' : Form k, (base T).rank π' = (base T).rank π ∧
    (base T).cond π' ≤ C * (base T).cond π ^ C ∧ ∀ p : (places k).P, pl p ∉ P → (base T).dat π' p =
      (if (places k).split (pl p) then (if p.1.2.1 then star (u (pl p) : ℂ) else u (pl p)) else -1) ^ deg p * (base T).dat π p
def UniformEpsilonGammaBound : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T _ => ∀ (R : ℕ) (Tw : Tower2 k), R < Tw.N → ∀ x₀ : ℝ,
  (∀ i, ∃ A K₁ : ℝ, 0 < K₁ ∧ ∀ (π : Form k) (u : ℂ), (base T).rank π ≤ R → |u.re| ≤ x₀ →
    K₁⁻¹ * (base T).cond π ^ (-A) ≤ ‖eps Tw i π u‖ ∧ ‖eps Tw i π u‖ ≤ K₁ * (base T).cond π ^ A) ∧
  ∃ (A K₁ : ℝ) (J : ℕ), ∀ π : Form k, (base T).rank π ≤ R → DifferentiableOn ℂ (gam Tw π) {u | u.re < th R} ∧
    (∀ u : ℂ, -x₀ ≤ u.re → u.re ≤ th R / 2 → ‖gam Tw π u‖ ≤ K₁ * ((base T).cond π * (1 + ‖u‖)) ^ A) ∧
    ∃ Z : Finset ℂ, Z.card ≤ J ∧ (∀ z ∈ Z, z.re ≤ -th R) ∧ ∀ (u : ℂ) (ρ : ℝ), -x₀ ≤ u.re → u.re ≤ th R / 2 → 0 < ρ → ρ ≤ 1 →
      (∀ z ∈ Z, ρ ≤ ‖u - z‖) → gam Tw π u ≠ 0 ∧ ‖(gam Tw π u)⁻¹‖ ≤ K₁ * ρ ^ (-(J : ℝ)) * ((base T).cond π * (1 + ‖u‖)) ^ A
def SatakeBoundAndDual : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T _ => (∀ R : ℕ, ∃ K₁ : ℝ, ∀ (π : Form k) p, (base T).rank π ≤ R →
    ‖(base T).dat π p‖ ≤ K₁ * (nm p : ℝ) ^ (-th R)) ∧ ∀ π : Form k, conjugateDualForm (conjugateDualForm π) = π ∧
    (base T).rank (conjugateDualForm π) = (base T).rank π ∧ (base T).cond (conjugateDualForm π) = (base T).cond π ∧ (base T).dat (conjugateDualForm π) = st ((base T).dat π)
structure Ana : Prop where
  as : AsaiContinuation
  l1 : L1D
  l6 : L6
  l6h : L6H
  functionalEquation₃ : FamilyFunctionalEquation₃
  wt : WeightSizeAndSymmetry
  geo : Geo
  ne : PrimeRankTowersExist
  tw : AsaiSignTwistExists
  epsG : UniformEpsilonGammaBound
  pl : PlAx
  b41 : SatakeBoundAndDual
  a4 : A4true
  a3 : CompactGroupMomentBounds
def P8step : Prop := Ana → ∀ R r : ℕ, r < R → P8 R r → P8 R (r + 1)
def P8zero : Prop := Ana → ∀ R : ℕ, P8 R 0
def Fin5 : Prop := Ana → (∀ R r, r ≤ R → P8 R r) → PrimeRankSupercuspidalTowerBound
end ArtinGalois.AsaiFamilyMasses
