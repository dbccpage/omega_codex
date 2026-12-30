import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalGlobalData
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
def dgR {n : ℕ} (H : Fin n → ℝ) : Sp n ℝ := mS (dg fun i => Units.mk0 (Real.exp (H i)) (Real.exp_ne_zero _))
def σR {n : ℕ} (g : Sp n ℝ) : ℝ := 1 + Real.log (1 + matrixEntrySupNorm g.val)
def KostantConvexity (n : ℕ) : Prop :=
  (∀ g : Sp n ℝ, ∃ k ∈ Kre n, ∃ k' ∈ Kre n, ∃ H, Antitone H ∧ (∀ i, 0 ≤ H i) ∧ g = k * dgR H * k') ∧
  ∀ x ∈ unipotentRadicalSp (wtB n) ℝ, ∀ (T H : Fin n → ℝ), ∀ k ∈ Kre n, ∀ k' ∈ Kre n, x * dgR T = k * dgR H * k' →
    T ∈ convexHull ℝ {T' | ∃ (π : Equiv.Perm (Fin n)) (e : Fin n → ℤˣ), T' = fun i => ((e i : ℤ) : ℝ) * H (π i)}
def InXi (n : ℕ) : Prop :=
  (∃ (C : ℝ) (d : ℕ), ∀ H : Fin n → ℝ, Antitone H → (∀ i, 0 ≤ H i) →
    HarishChandraXi (dgR H) ≤ C * Real.exp (-∑ i : Fin n, ((n : ℝ) - i) * H i) * (1 + ‖H‖) ^ d) ∧
  (∀ ν : Measure (unipotentRadicalSp (wtB n) ℝ), ν.IsHaarMeasure → ∃ (C : ℝ) (d : ℕ), ∀ T : Fin n → ℝ,
    ∫⁻ x, ENNReal.ofReal (HarishChandraXi (x.1 * dgR T) / σR (x.1 * dgR T) ^ d) ∂ν ≤
      ENNReal.ofReal (C * dhalf (dgR T))) ∧
  (∀ μ : Measure (Sp n ℝ), μ.IsHaarMeasure → ∀ ε > (0 : ℝ), Integrable (fun g => HarishChandraXi g ^ (2 + ε)) μ) ∧
  Continuous (HarishChandraXi (n := n)) ∧ (∀ k ∈ Kre n, ∀ k' ∈ Kre n, ∀ g, HarishChandraXi (k * g * k') = HarishChandraXi g) ∧
  ∀ Ω : Set (Sp n ℝ), IsCompact Ω → ∃ C : ℝ, ∀ g, ∀ y ∈ Ω, HarishChandraXi (g * y) ≤ C * HarishChandraXi g
def SmoothC {n : ℕ} (α : Sp n ℝ → ℂ) : Prop := HasCompactSupport α ∧
  ∃ a : (Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧
    ∀ g, α g = a fun i j => g.val i j
def InKFin (n : ℕ) : Prop := ∀ (σ : URep (Sp n ℝ)) (u : σ.E), σ.IsKFiniteVector (Kre n) u →
  (∃ D : (Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] σ.E, (∀ X, σ.IsKFiniteVector (Kre n) (D X)) ∧
    ∀ (γ : ℝ → Sp n ℝ) X, γ 0 = 1 → HasDerivAt (fun t i j => (γ t).val i j) X 0 →
      HasDerivAt (fun t => σ.ρ (γ t) u) (D X) 0) ∧
  ∀ μ : Measure (Sp n ℝ), μ.IsHaarMeasure → ∃ α, SmoothC α ∧ ∫ g, α g • σ.ρ g u ∂μ = u
def HarishChandraDiscreteSeriesCusp (n : ℕ) : Prop := ∀ (σ : URep (Sp n ℝ)) (μ : Measure (Sp n ℝ)), μ.IsHaarMeasure →
  (∀ u u', σ.IsKFiniteVector (Kre n) u → σ.IsKFiniteVector (Kre n) u' → Integrable (σ.co u u') μ) →
  ∀ u u', σ.IsKFiniteVector (Kre n) u → σ.IsKFiniteVector (Kre n) u' →
  ∀ j, 1 ≤ j → j ≤ n → ∀ ν : Measure (unipotentRadicalSp (maximalParabolicWeight n j) ℝ), ν.IsHaarMeasure → ∀ x y,
    Integrable (fun a => σ.co u u' (x * a.1 * y)) ν ∧ ∫ a, σ.co u u' (x * a.1 * y) ∂ν = 0
def InSchurOrth : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H), μ.IsHaarMeasure → μ.IsMulRightInvariant → ∀ σ : URep H,
  ((∃ u, u ≠ 0 ∧ MemLp (σ.co u u) 2 μ) → ∃ d : ℝ, 0 < d ∧ ∀ u u' x y, MemLp (σ.co u u') 2 μ ∧
    ∫ g, σ.co x y g * starRingEnd ℂ (σ.co u u' g) ∂μ = (d : ℂ)⁻¹ * inner ℂ u x * inner ℂ y u') ∧
  ∀ K : Subgroup H, IsCompact (K : Set H) → Dense {u | σ.IsKFiniteVector K u}
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
def InMeas (m : SymplecticMeasureData F S0 n) : Prop := m.μ.IsMulRightInvariant ∧
  (∀ wt, ∀ ν : Measure (adelicUnipotentRadicalSp (F := F) (n := n) S0 wt), ν.IsHaarMeasure → ν.IsMulRightInvariant) ∧ m.μ m.D < ⊤ ∧
  (∀ μ : Measure (Sp n ℝ), μ.IsHaarMeasure → μ.IsMulRightInvariant) ∧
  (∀ v : Pl F, ∀ μ : Measure (Sp n (Fv F v)), μ.IsHaarMeasure → μ.IsMulRightInvariant) ∧
  (∀ wt, ∀ μ : Measure (unipotentRadicalSp (n := n) wt ℝ), μ.IsHaarMeasure → μ.IsMulRightInvariant) ∧
  (∀ wt, ∀ v : Pl F, ∀ μ : Measure (unipotentRadicalSp (n := n) wt (Fv F v)), μ.IsHaarMeasure → μ.IsMulRightInvariant) ∧
  (∀ wt, ∀ μ : Measure (unipotentRadicalSp (n := n) wt (Af F S0)), μ.IsHaarMeasure → μ.IsMulRightInvariant) ∧
  ∀ (v : Pl F) (g : Sp n (Fv F v)), ∃ x ∈ unipotentRadicalSp (wtB n) (Fv F v), ∃ μ, ∃ k ∈ Kv n v,
    g = x * mS (tμ n v μ) * k
def htA (g : GA F S0 n) : ℝ := (∏ w, matrixEntrySupNorm (g.1.1 w).val) * (∏ v, matrixEntrySupNorm (g.1.2 v).val) *
  ∏ᶠ v, matrixEntrySupNorm (spMap (finiteAdeleEval v) g.2).val
def Moderate (φ : GA F S0 n → ℂ) : Prop := ∃ C r : ℝ, ∀ g, ‖φ g‖ ≤ C * (1 + htA g) ^ r
def IsAdelicTestFunction (α : GA F S0 n → ℂ) : Prop := ∃ (a : InfinitePlace F → Sp n ℝ → ℂ)
  (J : Subgroup (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)), (∀ w, SmoothC (a w)) ∧ IsOpen (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) ∧
  IsCompact (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) ∧
  ∀ g, α g = (∏ w, a w (g.1.1 w)) * (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)).indicator 1 (g.1.2, g.2)
def InCuspBdd (m : SymplecticMeasureData F S0 n) : Prop := ∀ φ α : GA F S0 n → ℂ, Continuous φ →
  (∀ γ ∈ ΓG S0 n, ∀ g, φ (γ * g) = φ g) → Cuspidal (ΓG S0 n) (𝒩G S0 n) φ → Moderate φ → IsAdelicTestFunction α →
  ∃ C, ∀ g, ‖∫ x, α x * φ (g * x) ∂m.μ‖ ≤ C
def InSpec (m : SymplecticMeasureData F S0 n) : Prop := ∀ A ∈ C2 (ΓG S0 n) (𝒩G S0 n) m.μ m.D,
  (∀ σ, IsCusp m σ → ∀ φ ∈ σ, ∫ g in m.D, A g * starRingEnd ℂ (φ g) ∂m.μ = 0) → A = 0
def FlathFactorizationSp (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) : Prop :=
  ∀ σ, IsCusp m σ → Generic ψ m σ → ∃ 𝒲, IsComp ψ m σ 𝒲
def InSph (ψ : GlobalAddCharacter F S0) (n : ℕ) : Prop := ∀ (v : Pf F S0) (𝒲 : Submodule ℂ (Sp n (Fv F v.1) → ℂ)),
  IsWhittakerModel₂ (ψ.loc v) 𝒲 → ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, IsNormalizedSphericalSp W → IsNormalizedSphericalSp W' → W = W'
def InSchur (F : Type) [Field F] [NumberField F] : Prop := ∀ (v : Pl F) (ι : Type) [Fintype ι]
  [DecidableEq ι] (δ : SqInt v ι) (g : GL ι (Fv F v)), (∀ h, g * h = h * g) → ∃ c : ℂ, δ.π g = c • 1
def InBruhat : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (N : Subgroup H), IsClosed (N : Set H) → ∀ ν : Measure N, ν.IsHaarMeasure → ν.IsMulRightInvariant →
  ∃ β : H → NNReal, Continuous β ∧ ∀ x, ∫⁻ a, β (a.1 * x) ∂ν = 1
def Kf (S0 : Finset (Pl F)) (n : ℕ) : Subgroup (FiniteAdelicSymplecticGroup F S0 n) :=
  Subgroup.closure {g | ∀ v, IsIntegralMatrix₃ v.1 (spMap (finiteAdeleEval v) g).val}
def AdelicIwasawaIntegration (S0 : Finset (Pl F)) (n : ℕ) : Prop := ∀ (μ : Measure (FiniteAdelicSymplecticGroup F S0 n))
  (ν : Measure (unipotentRadicalSp (wtB n) (Af F S0))) (t : (Pf F S0 →₀ (Fin n → ℤ)) → FiniteAdelicSymplecticGroup F S0 n),
  μ.IsHaarMeasure → ν.IsHaarMeasure → (∀ a v, spMap (finiteAdeleEval v) (t a) = mS (tμ n v.1 (a v))) →
  ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : FiniteAdelicSymplecticGroup F S0 n → ENNReal, Measurable φ → ∫⁻ g, φ g ∂μ =
    c * ∑' a, ENNReal.ofReal (∏ᶠ v, δinv n v.1 (a v)) *
      ∫⁻ k : Kf S0 n, ∫⁻ x, φ (x.1 * t a * k.1) ∂ν ∂normalizedHaar (Kf S0 n) Set.univ
def localHeisenbergAction {v : Pl F} (χ : AddChar (Fv F v) Circle) (a : Fin n ⊕ Fin n → Fv F v)
    (Φ : (Fin n → Fv F v) → ℂ) (x : Fin n → Fv F v) : ℂ :=
  (χ (x ⬝ᵥ (a ∘ Sum.inr) + (a ∘ Sum.inl) ⬝ᵥ (a ∘ Sum.inr) / 2) : ℂ) * Φ (x + a ∘ Sum.inl)
def InHeis (ψ : GlobalAddCharacter F S0) (n : ℕ) : Prop := ∀ (M : Mps ψ n) v x (Φ Φ' : SchwartzBruhatSpace n v.1) a,
  Φ'.1 = localHeisenbergAction (ψ.loc v) a Φ.1 →
  ((M v).ω x Φ').1 = localHeisenbergAction (ψ.loc v) (a ᵥ* (((M v).pr x)⁻¹).val) ((M v).ω x Φ).1
structure InputsAB (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) : Prop where
  kostant : KostantConvexity n
  xi : InXi n
  kFinite₂ : InKFin n
  hccusp : HarishChandraDiscreteSeriesCusp n
  orth : InSchurOrth
  meas : InMeas m
  bdd : InCuspBdd m
  spec : InSpec m
  flath : FlathFactorizationSp ψ m
  sph : InSph ψ n
  schur : InSchur F
  bruhat : InBruhat
  adelicIwasawaIntegration₂ : AdelicIwasawaIntegration S0 n
  heis : InHeis ψ n
def IsGenericAtExceptionalPlaces (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) : Prop :=
  (∃ σ', IsCusp m σ' ∧ Generic ψ m σ' ∧ ∀ w, Contains m σ' (σ0.re w) (realPlaceEmbeddingSp w)) ∧
  ∀ v : S0, ∃ lam : (σ0.fin v).E →ₗ[ℂ] ℂ, (∃ u, (σ0.fin v).IsKFiniteVector (Kv n v.1) u ∧ lam u ≠ 0) ∧
    ∀ x ∈ unipotentRadicalSp (wtB n) (Fv F v.1), ∀ u, (σ0.fin v).IsKFiniteVector (Kv n v.1) u →
      lam ((σ0.fin v).ρ x u) = (ψ.ψS v (genericCharacterArg 2⁻¹ x) : ℂ)⁻¹ * lam u
structure TestVec (σ0 : Sigma0 F S0 n κ) where
  u : ∀ w, (σ0.re w).E
  u' : ∀ w, (σ0.re w).E
  hu : ∀ w, (σ0.re w).IsKFiniteVector (Kre n) (u w) ∧ (σ0.re w).IsKFiniteVector (Kre n) (u' w)
  x : ∀ v, (σ0.fin v).E
  x' : ∀ v, (σ0.fin v).E
  hx : ∀ v, (σ0.fin v).IsKFiniteVector (Kv n v.1) (x v) ∧ (σ0.fin v).IsKFiniteVector (Kv n v.1) (x' v)
def haarAny (H : Type) [Group H] [TopologicalSpace H] [MeasurableSpace H] : Measure H :=
  Classical.epsilon fun μ : Measure H => μ.IsHaarMeasure
variable {σ0 : Sigma0 F S0 n κ}
open Classical in
def TestVec.wre (t : TestVec σ0) (ψ : GlobalAddCharacter F S0) (w : InfinitePlace F) (g : Mat n ℝ) : ℂ :=
  if h : g ∈ Sp n ℝ then ∫ a : unipotentRadicalSp (wtB n) ℝ, starRingEnd ℂ ((σ0.re w).co (t.u w) (t.u' w)
    (a.1 * ⟨g, h⟩)) * (ψ.re w (genericCharacterArg 2⁻¹ a.1))⁻¹ ∂haarAny _ else 0
open Classical in
def TestVec.wS (t : TestVec σ0) (ψ : GlobalAddCharacter F S0) (v : S0) (g : Mat n (Fv F v.1)) : ℂ :=
  if h : g ∈ Sp n (Fv F v.1) then ∫ a : unipotentRadicalSp (wtB n) (Fv F v.1), starRingEnd ℂ ((σ0.fin v).co (t.x v)
    (t.x' v) (a.1 * ⟨g, h⟩)) * (ψ.ψS v (genericCharacterArg 2⁻¹ a.1) : ℂ)⁻¹ ∂haarAny _ else 0
def TestVec.mR (t : TestVec σ0) (g : SAdicSymplecticGroup F S0 n) : ℂ := starRingEnd ℂ
  ((∏ w, (σ0.re w).co (t.u w) (t.u' w) (g.1 w)) * ∏ v, (σ0.fin v).co (t.x v) (t.x' v) (g.2 v))
def TestVec.app (t : TestVec σ0) (φ : GA F S0 n → ℂ) (g : GA F S0 n) : ℂ :=
  ∫ x, t.mR x * φ (g * (x, 1)) ∂haarAny (SAdicSymplecticGroup F S0 n)
end SymplecticTransfer
