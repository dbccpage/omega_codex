import Mathlib
open MeasureTheory Filter Topology
noncomputable section
namespace EisensteinContinuation
def MeromorphicContinuationPrinciple : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (ι : Type)
  (U V : Set ℂ) (μ : ι → ℂ → E →L[ℂ] ℂ) (c : ι → ℂ → ℂ), IsOpen U → IsPreconnected U →
  (∀ i, AnalyticOnNhd ℂ (μ i) U) → (∀ i, AnalyticOnNhd ℂ (c i) U) →
  (∀ s₀ ∈ U, ∃ (k : ℕ) (lam : Fin k → ℂ → E), (∀ j, AnalyticAt ℂ (lam j) s₀) ∧ ∀ᶠ s in 𝓝 s₀,
    ∀ ψ, (∀ i, μ i s ψ = c i s) → ψ ∈ Submodule.span ℂ (Set.range fun j => lam j s)) →
  IsOpen V → V.Nonempty → V ⊆ U → (∀ s ∈ V, ∃! ψ, ∀ i, μ i s ψ = c i s) →
  ∃ ψ : ℂ → E, MeromorphicOn ψ U ∧ (∀ s ∈ V, ∀ i, μ i s (ψ s) = c i s) ∧
    ∀ s₀ ∈ U, ∀ᶠ s in 𝓝[≠] s₀, ∀ i, μ i s (ψ s) = c i s
def Good {X : Type} (𝒞 : Submodule ℂ (X → ℂ)) (nrm : X → ℝ) (s₀ : ℂ) (G : ℂ → X → ℂ) : Prop :=
  ∃ δ > (0 : ℝ), (∀ x, DifferentiableOn ℂ (fun s => G s x) (Metric.ball s₀ δ)) ∧
    (∀ s ∈ Metric.ball s₀ δ, G s ∈ 𝒞) ∧ ∃ B r : ℝ, ∀ s ∈ Metric.ball s₀ δ, ∀ x, ‖G s x‖ ≤ B * nrm x ^ r
def StripGluing : Prop := ∀ (X : Type) (𝒞 : Submodule ℂ (X → ℂ)) (nrm : X → ℝ) (R₀ : ℝ) (V : Set ℂ)
  (e₀ : ℂ → X → ℂ) (e : ℝ → ℂ → X → ℂ), (∀ x, 1 ≤ nrm x) → IsOpen V → V.Nonempty → (∀ s ∈ V, |s.re| < R₀) →
  (∀ R > R₀, (∀ s ∈ V, e R s = e₀ s) ∧ ∀ s₀ : ℂ, |s₀.re| < R → ∃ (m : ℕ) (G : ℂ → X → ℂ),
    Good 𝒞 nrm s₀ G ∧ ∀ᶠ s in 𝓝[≠] s₀, G s = (s - s₀) ^ m • e R s) →
  ∃ (D : ℂ → ℂ) (Et : ℂ → X → ℂ), Differentiable ℂ D ∧ D ≠ 0 ∧ (∀ s₀, Good 𝒞 nrm s₀ Et) ∧
    ∀ s ∈ V, Et s = D s • e₀ s
structure Data (X : Type) where
  Y : Type
  [mY : MeasurableSpace Y]
  μ : Measure Y
  σ : Y → X
  nrm : X → ℝ
  H : X → ℝ
  ρ : ℝ
  𝒢 : Submodule ℂ (X → ℂ)
  𝒞 : Submodule ℂ (X → ℂ)
  𝒟 : Submodule ℂ (X → ℂ)
  𝒲₁ : Submodule ℂ (X → ℂ)
  𝒲₂ : Submodule ℂ (X → ℂ)
  J : Type
  p : J
  N : J → Type
  [mN : ∀ j, MeasurableSpace (N j)]
  ν : ∀ j, Measure (N j)
  nn : ∀ j, N j → X → X
  cf : ∀ j, N j → ℂ
  Γ : Type
  act : Γ → X → X
  e : Γ → ℂ
  U : Type
  [mU : MeasurableSpace U]
  νU : Measure U
  wu : U → X → X
  c0 : ℂ
  ℋ : Type
  R : ℋ → (X → ℂ) → X → ℂ
  z : ℝ → X → X
  Sieg : X → J → ℝ → Prop
  A : Type
  [mA : MeasurableSpace A]
  μL : Measure A
  nL : A → ℝ
  mm : A → X → X
  γ : A → ℂ
  𝒵 : Set (A → ℂ)
attribute [instance] Data.mY Data.mN Data.mU Data.mA
namespace Data
variable {X : Type} (d : Data X)
def 𝒲 : Submodule ℂ (X → ℂ) := d.𝒲₁ ⊔ d.𝒲₂
def mulHeightFunction (b : ℝ → ℂ) (f : X → ℂ) : X → ℂ := fun x => b (d.H x) * f x
def flatSection (s : ℂ) (f : X → ℂ) : X → ℂ := d.mulHeightFunction (fun t => Complex.exp (s * t)) f
def constantTerm₂ (j : d.J) (φ : X → ℂ) : X → ℂ := fun x => ∫ u, d.cf j u * φ (d.nn j u x) ∂d.ν j
def EisensteinSum (Φ : X → ℂ) : X → ℂ := fun x => ∑' γ, d.e γ * Φ (d.act γ x)
def IntertwiningOperator (Φ : X → ℂ) : X → ℂ := fun x => d.c0 * ∫ u, Φ (d.wu u x) ∂d.νU
def wt (r : ℝ) (φ : X → ℂ) : d.Y → ℂ := fun y => φ (d.σ y) * (d.nrm (d.σ y) ^ (-r) : ℝ)
def InWeightedL2 (r : ℝ) (φ : X → ℂ) : Prop := φ ∈ d.𝒞 ∧ MemLp (d.wt r φ) 2 d.μ
def weightedL2Norm (r : ℝ) (φ : X → ℂ) : ℝ := (eLpNorm (d.wt r φ) 2 d.μ).toReal
def Bd (r B : ℝ) (φ : X → ℂ) : Prop := ∀ x, ‖φ x‖ ≤ B * d.nrm x ^ r
def IsRapidlyDecreasingCusp (c : X → ℂ) : Prop := c ∈ d.𝒞 ∧ (∀ j, d.constantTerm₂ j c = 0) ∧ ∀ r, ∃ B, d.Bd r B c
def ip (φ c : X → ℂ) : ℂ := ∫ y, φ (d.σ y) * starRingEnd ℂ (c (d.σ y)) ∂d.μ
def res (Φ : X → ℂ) (x : X) : d.A → ℂ := fun a => d.γ a * Φ (d.mm a x)
def leviInner (c c' : d.A → ℂ) : ℂ := ∫ a, c a * starRingEnd ℂ (c' a) ∂d.μL
def Adm (b : ℝ → ℂ) : Prop := Continuous b ∧ ∃ C x : ℝ, d.ρ < x ∧ ∀ t, ‖b t‖ ≤ C * Real.exp (x * t)
structure Basic : Prop where
  nrm_ge : ∀ x, 1 ≤ d.nrm x
  ρ_nonneg : 0 ≤ d.ρ
  fin : IsFiniteMeasure d.μ
  meas : ∀ φ ∈ d.𝒞, AEStronglyMeasurable (fun y => φ (d.σ y)) d.μ
  meas_nrm : AEMeasurable (fun y => d.nrm (d.σ y)) d.μ
  inj : ∀ φ ∈ d.𝒞, (fun y => φ (d.σ y)) =ᵐ[d.μ] 0 → φ = 0
  C_le : d.𝒞 ≤ d.𝒢
  W_le : d.𝒲 ≤ d.𝒢
  closed : ∀ φ r, (∀ δ > (0 : ℝ), ∃ φ' ∈ d.𝒞, d.Bd r δ (φ - φ')) → φ ∈ d.𝒞
  mul_G : ∀ b, Continuous b → ∀ φ ∈ d.𝒢, d.mulHeightFunction b φ ∈ d.𝒢
  prob : ∀ j, IsProbabilityMeasure (d.ν j)
  norm_coeff_le_one₂ : ∀ j u, ‖d.cf j u‖ ≤ 1
  constantTermIntegrable : ∀ j, ∀ φ ∈ d.𝒞, ∀ x, Integrable (fun u => d.cf j u * φ (d.nn j u x)) (d.ν j)
  norm_ae_bounded : ∀ j x, ∃ C, ∀ᵐ u ∂d.ν j, d.nrm (d.nn j u x) ≤ C
  constantTermMem : ∀ j, ∀ φ ∈ d.𝒞, d.constantTerm₂ j φ ∈ d.𝒢
  e_norm : ∀ γ, ‖d.e γ‖ ≤ 1
  H_z : ∀ t x, d.H (d.z t x) = t + d.H x
  H_m : ∀ a x, d.H (d.mm a x) = d.H x
structure Sections : Prop where
  fd : FiniteDimensional ℂ d.𝒲
  bd : ∀ w ∈ d.𝒲, ∃ B, ∀ x, ‖w x‖ ≤ B * Real.exp (d.ρ * d.H x)
  z : ∀ w ∈ d.𝒲, ∀ t x, w (d.z t x) = Real.exp (d.ρ * t) * w x
def GodementBound₂ : Prop := ∀ x > d.ρ, ∃ B r : ℝ, ∀ g, ∀ s : Finset d.Γ,
  ∑ γ ∈ s, Real.exp ((x + d.ρ) * d.H (d.act γ g)) ≤ B * d.nrm g ^ r
def HeightWeylInequality : Prop := ∀ u x, d.H (d.wu u x) ≤ -d.H x
structure Siegel : Prop where
  cover : ∀ x, ∃ y j a, d.Sieg y j a ∧ d.nrm y = d.nrm x ∧ ∀ φ ∈ d.𝒞, ‖φ y‖ = ‖φ x‖
  pos : ∃ t > (0 : ℝ), ∀ y j a, d.Sieg y j a → t ≤ a
  low : ∃ c, ∀ y j a, d.Sieg y j a → -c ≤ d.H y
  nrm : ∃ C c : ℝ, 0 < c ∧ ∀ y j a, d.Sieg y j a → d.nrm y ≤ C * a ^ c
  top : ∀ T, ∃ a₀, ∀ y a, d.Sieg y d.p a → a₀ < a → T < d.H y
structure Hecke : Prop where
  add : ∀ h, ∀ φ ∈ d.𝒢, ∀ φ' ∈ d.𝒢, d.R h (φ + φ') = d.R h φ + d.R h φ'
  smul : ∀ h (c : ℂ) φ, d.R h (c • φ) = c • d.R h φ
  mem_G : ∀ h, ∀ φ ∈ d.𝒢, d.R h φ ∈ d.𝒢
  mem_C : ∀ h, ∀ φ ∈ d.𝒞, d.R h φ ∈ d.𝒞
  ct : ∀ h j, ∀ φ ∈ d.𝒞, d.constantTerm₂ j (d.R h φ) = d.R h (d.constantTerm₂ j φ)
  loc : ∀ h, ∃ c, ∀ T Φ Φ', (∀ x, T < d.H x → Φ x = Φ' x) → ∀ x, T + c < d.H x → d.R h Φ x = d.R h Φ' x
  pt : ∀ h r, ∃ C r', ∀ φ, d.InWeightedL2 r φ → d.Bd r' (C * d.weightedL2Norm r φ) (d.R h φ)
  bdd : ∀ h r, ∃ C, ∀ φ, d.InWeightedL2 r φ → d.InWeightedL2 r (d.R h φ) ∧ d.weightedL2Norm r (d.R h φ) ≤ C * d.weightedL2Norm r φ
  W : ∀ h s, ∀ w ∈ d.𝒲, d.flatSection (-s) (d.R h (d.flatSection s w)) ∈ d.𝒲
  ent : ∀ h, ∀ w ∈ d.𝒲, ∀ x, Differentiable ℂ fun s => d.R h (d.flatSection s w) x
  inv : ∀ s₀ : ℂ, ∃ h, ∀ w ∈ d.𝒲, (d.R h (d.flatSection s₀ w) = 0 ∨ d.R h (d.flatSection (-s₀) w) = 0) → w = 0
  eis : ∀ h (s : ℂ), d.ρ < s.re → ∀ w ∈ d.𝒲, d.R h (d.EisensteinSum (d.flatSection s w)) = d.EisensteinSum (d.R h (d.flatSection s w))
  equi : ∀ h r Rad, ∀ δ > (0 : ℝ), ∃ xs : Finset X, ∀ x, d.nrm x ≤ Rad → ∃ x' ∈ xs, ∃ c : ℂ,
    ∀ φ, d.InWeightedL2 r φ → ‖d.R h φ x - c * d.R h φ x'‖ ≤ δ * d.weightedL2Norm r φ
def Decay : Prop := ∀ h (r M : ℝ), ∃ C, ∀ φ, d.InWeightedL2 r φ → ∀ y j a, d.Sieg y j a →
  ‖d.R h φ y - d.constantTerm₂ j (d.R h φ) y‖ ≤ C * a ^ (-M) * d.weightedL2Norm r φ
structure Bruhat : Prop where
  mem : ∀ b, d.Adm b → ∀ w ∈ d.𝒲, d.EisensteinSum (d.mulHeightFunction b w) ∈ d.𝒞
  int : ∀ b, d.Adm b → ∀ w ∈ d.𝒲, ∀ x, Integrable (fun u => d.mulHeightFunction b w (d.wu u x)) d.νU
  ctQ : ∀ b, d.Adm b → ∀ w ∈ d.𝒲, ∀ j ≠ d.p, d.constantTerm₂ j (d.EisensteinSum (d.mulHeightFunction b w)) = 0
  ctP : ∀ b, d.Adm b → ∀ w ∈ d.𝒲, d.constantTerm₂ d.p (d.EisensteinSum (d.mulHeightFunction b w)) = d.mulHeightFunction b w + d.IntertwiningOperator (d.mulHeightFunction b w)
  M₁ : ∀ s : ℂ, d.ρ < s.re → ∀ w ∈ d.𝒲₁, d.flatSection s (d.IntertwiningOperator (d.flatSection s w)) ∈ d.𝒲₂
  M₂ : ∀ s : ℂ, d.ρ < s.re → ∀ w ∈ d.𝒲₂, d.flatSection s (d.IntertwiningOperator (d.flatSection s w)) ∈ d.𝒲₁
  unfoldingOrthogonalCusp : ∀ s : ℂ, d.ρ < s.re → ∀ w ∈ d.𝒲, ∀ c, d.IsRapidlyDecreasingCusp c → d.ip (d.EisensteinSum (d.flatSection s w)) c = 0
structure LeviCuspFormProperties : Prop where
  fin : IsFiniteMeasure d.μL
  one_le_leviNorm : ∀ a, 1 ≤ d.nL a
  aemeasurable_leviNorm : AEMeasurable d.nL d.μL
  γ_norm : ∀ a, ‖d.γ a‖ ≤ 1
  aestronglyMeasurable_constantTerm : ∀ φ ∈ d.𝒞, ∀ x, AEStronglyMeasurable (d.res (d.constantTerm₂ d.p φ) x) d.μL
  aux_boundedness : ∀ r x, ∃ C r', ∀ φ ∈ d.𝒞, ∀ B, d.Bd r B φ → ∀ a, ‖d.res (d.constantTerm₂ d.p φ) x a‖ ≤ C * B * d.nL a ^ (r' : ℝ)
  Z : ∀ c ∈ d.𝒵, AEStronglyMeasurable c d.μL ∧ ∀ r : ℝ, ∃ B, ∀ a, ‖c a‖ ≤ B * d.nL a ^ r
  orth : ∀ w ∈ d.𝒲, ∀ x, ∀ c ∈ d.𝒵, d.leviInner (d.res w x) c = 0
  W_le : d.𝒲 ≤ d.𝒟
  flatSection_mem₂ : ∀ s, ∀ Φ ∈ d.𝒟, d.flatSection s Φ ∈ d.𝒟
  meas_D : ∀ Φ ∈ d.𝒟, ∀ x, AEStronglyMeasurable (d.res Φ x) d.μL
  inj : ∀ Φ ∈ d.𝒟, (∀ x, d.res Φ x =ᵐ[d.μL] 0) → Φ = 0
  LeviCuspidalRapidDecay : ∀ h r φ, d.InWeightedL2 r φ → (∀ j ≠ d.p, d.constantTerm₂ j (d.R h φ) = 0) → d.constantTerm₂ d.p (d.R h φ) ∈ d.𝒟
  proj : ∀ Φ ∈ d.𝒟, (∀ t x, Φ (d.z t x) = Real.exp (d.ρ * t) * Φ x) →
    ∃ w ∈ d.𝒲, ∀ x, d.res (Φ - w) x ∈ d.𝒵
structure Facts : Prop where
  basic : d.Basic
  sec : d.Sections
  god : d.GodementBound₂
  ineq : d.HeightWeylInequality
  sieg : d.Siegel
  hecke : d.Hecke
  decay : d.Decay
  bruhat : d.Bruhat
  levi : d.LeviCuspFormProperties
def Concl (f : X → ℂ) : Prop := ∃ (D : ℂ → ℂ) (Et : ℂ → X → ℂ) (k : ℕ) (μ : Fin k → ℂ → ℂ)
  (f' : Fin k → X → ℂ) (X₀ : ℝ), Differentiable ℂ D ∧ D ≠ 0 ∧ (∀ j, Differentiable ℂ (μ j) ∧ f' j ∈ d.𝒲₂) ∧
  (∀ s₀, Good d.𝒞 d.nrm s₀ Et) ∧
  (∀ s : ℂ, X₀ < s.re → Et s = D s • d.EisensteinSum (d.flatSection s f) ∧
    (∀ x, Integrable (fun u => d.flatSection s f (d.wu u x)) d.νU) ∧
    D s • d.IntertwiningOperator (d.flatSection s f) = ∑ j, μ j s • d.flatSection (-s) (f' j)) ∧
  ∀ s : ℂ, s.re < -X₀ → Et s = ∑ j, μ j s • d.EisensteinSum (d.flatSection (-s) (f' j))
end Data
def EisensteinConvergence : Prop := ∀ (X : Type) (d : Data X), d.Facts → ∀ w ∈ d.𝒲, ∀ s : ℂ, d.ρ < s.re → ∀ x,
  Summable fun γ => d.e γ * d.flatSection s w (d.act γ x)
def StStrip : Prop := ∀ (X : Type) (d : Data X), d.Facts → ∀ f ∈ d.𝒲, ∀ R > d.ρ + 2, ∃ e : ℂ → X → ℂ,
  (∀ s : ℂ, d.ρ + 1 < s.re → s.re < d.ρ + 2 → e s = d.EisensteinSum (d.flatSection s f)) ∧ ∀ s₀ : ℂ, |s₀.re| < R →
    ∃ (m : ℕ) (G : ℂ → X → ℂ), Good d.𝒞 d.nrm s₀ G ∧ ∀ᶠ s in 𝓝[≠] s₀, G s = (s - s₀) ^ m • e s
def EisensteinContinuation₂ : Prop := ∀ (X : Type) (d : Data X), d.Facts → ∀ f ∈ d.𝒲₁, d.Concl f
end EisensteinContinuation
