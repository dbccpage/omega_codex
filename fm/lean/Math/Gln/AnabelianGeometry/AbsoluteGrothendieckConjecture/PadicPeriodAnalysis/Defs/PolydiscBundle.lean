import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

open MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

def admissibleNormRadii (C' : Type*) [NontriviallyNormedField C'] (p : ℕ) : Set ℝ :=
  {r | (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ r ∧ r < 1 ∧ ∃ a : C', ‖a‖ = r}

def vectorGaussNorm {n : ℕ} (r : ℝ) (w : Fin n → MvPowerSeries (Fin g) C') : ℝ :=
  ⨆ i, polyradiusGaussNorm (fun _ : Fin g => r) (w i)

def idempotentBundleSections {n : ℕ} (e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')) (r : ℝ) :
    Set (Fin n → MvPowerSeries (Fin g) C') :=
  {w | (∀ i, w i ∈ tateAlgebraEqualRadius C' g r) ∧ e.mulVec w = w}

def isPolydiscActionSetting {G : Type*} [Group G] [TopologicalSpace G] (p : ℕ)
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) : Prop :=
  (∀ σ a, ‖actC σ a‖ = ‖a‖) ∧
  (∀ a, Continuous fun σ => actC σ a) ∧
  (∀ σ a f, act σ (MvPowerSeries.C a * f) = MvPowerSeries.C (actC σ a) * act σ f) ∧
  (∀ σ f, constantCoeff (act σ f) = actC σ (constantCoeff f)) ∧
  (∀ σ f (c : ℝ), (∀ I, ‖coeff I f‖ ≤ c) → ∀ I, ‖coeff I (act σ f)‖ ≤ c) ∧
  (∀ r ∈ admissibleNormRadii C' p, ∀ σ, ∀ f ∈ tateAlgebraEqualRadius C' g r,
    act σ f ∈ tateAlgebraEqualRadius C' g r ∧
      polyradiusGaussNorm (fun _ : Fin g => r) (act σ f) = polyradiusGaussNorm (fun _ : Fin g => r) f) ∧
  (∀ r ∈ admissibleNormRadii C' p, ∀ f ∈ tateAlgebraEqualRadius C' g r,
    d f ∈ tateAlgebraEqualRadius C' g r ∧
      polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r)

def invariantsBoundAllOpenSubgroups {G : Type*} [Group G] [TopologicalSpace G]
    (act : G →* RingAut (MvPowerSeries (Fin g) C')) : Prop :=
  ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ ε : ℝ, ε < 1 → ∃ ε' : ℝ, ε' < 1 ∧
    ∀ κ : C', κ ≠ 0 → ∀ f : MvPowerSeries (Fin g) C', (∀ I, ‖coeff I f‖ ≤ ‖κ‖) →
      (∀ σ ∈ H, ∀ I, ‖coeff I (act σ f - f)‖ ≤ ε * ‖κ‖) →
        ∀ I, I ≠ 0 → ‖coeff I f‖ ≤ ε' * ‖κ‖

structure polydiscConnectionBundle (p : ℕ) (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C']
    (g : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    (act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C')
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) where
  n : ℕ
  m : ℕ
  e : ℝ → Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')
  e_mem : ∀ r ∈ admissibleNormRadii C' p, ∀ i j, e r i j ∈ tateAlgebraEqualRadius C' g r
  e_idem : ∀ r ∈ admissibleNormRadii C' p, e r * e r = e r
  e_rank : ∀ r ∈ admissibleNormRadii C' p, (e r).trace = (m : MvPowerSeries (Fin g) C')
  idempotent_compat : ∀ r ∈ admissibleNormRadii C' p, ∀ r' ∈ admissibleNormRadii C' p, r' ≤ r →
    e r * e r' = e r' ∧ e r' * e r = e r
  na : (Fin n → MvPowerSeries (Fin g) C') →+ (Fin n → MvPowerSeries (Fin g) C')
  connectionMem : ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (e r) r, na w ∈ idempotentBundleSections (e r) r
  nabla_leibniz : ∀ r ∈ admissibleNormRadii C' p, ∀ f ∈ tateAlgebraEqualRadius C' g r, ∀ w ∈ idempotentBundleSections (e r) r,
    na (f • w) = d f • w + f • na w
  ρ : G → (Fin n → MvPowerSeries (Fin g) C') →+ (Fin n → MvPowerSeries (Fin g) C')
  ρ_mem : ∀ r ∈ admissibleNormRadii C' p, ∀ σ, ∀ w ∈ idempotentBundleSections (e r) r, ρ σ w ∈ idempotentBundleSections (e r) r
  ρ_one : ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (e r) r, ρ 1 w = w
  ρ_mul : ∀ r ∈ admissibleNormRadii C' p, ∀ σ τ, ∀ w ∈ idempotentBundleSections (e r) r, ρ (σ * τ) w = ρ σ (ρ τ w)
  ρ_semi : ∀ r ∈ admissibleNormRadii C' p, ∀ σ, ∀ f ∈ tateAlgebraEqualRadius C' g r, ∀ w ∈ idempotentBundleSections (e r) r,
    ρ σ (f • w) = act σ f • ρ σ w
  ρ_bdd : ∀ r ∈ admissibleNormRadii C' p, ∀ σ, ∃ K : ℝ, ∀ w ∈ idempotentBundleSections (e r) r,
    vectorGaussNorm r (ρ σ w) ≤ K * vectorGaussNorm r w
  ρ_cont : ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (e r) r, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ σ in nhds (1 : G), vectorGaussNorm r (ρ σ w - w) ≤ ε
  v : G → C'
  rho_nabla : ∀ r ∈ admissibleNormRadii C' p, ∀ σ, ∀ w ∈ idempotentBundleSections (e r) r,
    ρ σ (na w) = (MvPowerSeries.C (v σ) : MvPowerSeries (Fin g) C') • na (ρ σ w)

variable {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

def isAdmissibleBundleFactor (B : polydiscConnectionBundle p C' g act d) : Prop :=
  Continuous B.v ∧ B.v 1 = 1 ∧ ∀ σ, ‖B.v σ - 1‖ ≤ (p : ℝ)⁻¹

def connectionIterate (B : polydiscConnectionBundle p C' g act d) (k : ℕ) :
    (Fin B.n → MvPowerSeries (Fin g) C') → (Fin B.n → MvPowerSeries (Fin g) C') :=
  (⇑B.na)^[k]

def connectionSplittingBound (B : polydiscConnectionBundle p C' g act d) (la0 : ℝ) : Prop :=
  ∀ la : ℝ, la0 < la → ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (B.e r) r,
    ∃ K : ℝ, ∀ k : ℕ, vectorGaussNorm r (connectionIterate B k w) ≤ K * la ^ k

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
