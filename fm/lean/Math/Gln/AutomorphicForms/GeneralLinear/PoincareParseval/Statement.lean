import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.PoincareParseval
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

structure PlaceFactorProperties {k : Type} [Field k] [NumberField k] {K : Type} [NormedField K] (P : AdelicFactorPlace k K) (n : ℕ) : Prop where
  cont : Continuous (P.j (n := n)) ∧ Continuous (P.π (n := n)) ∧ Continuous (P.off (n := n))
  pj : ∀ x : GL (Fin n) K, P.π (P.j x) = x
  commuteOfProjEqOne : ∀ (y : G k n) x, P.π y = 1 → y * P.j x = P.j x * y
  off : (∀ g h : G k n, P.off (g * h) = P.off g * P.off h) ∧ (∀ h : G k n, P.π (P.off h) = 1) ∧ (∀ x : GL (Fin n) K, P.off (P.j x) = 1) ∧ (∀ h : G k n, P.π h = 1 → P.off h = h) ∧
    ∀ h : G k n, P.off h * P.j (P.π h) = h
  uni : (∀ y : GL (Fin n) K, Uni y → Uni (P.j y) ∧ sup 0 (P.j y) = P.s (sup 0 y)) ∧ ∀ y : G k n, Uni y → Uni (P.π y) ∧ Uni (P.off y) ∧ sup 0 y = sup 0 (P.off y) + P.s (sup 0 (P.π y))
  up : ∀ m (h : m ≤ n), (∀ x, P.j (up h x) = up h (P.j x)) ∧ ∀ g, P.π (up h g) = up h (P.π g)
  dg : (∀ t : Fin n → Kˣ, P.j (dg t) = dg fun i => P.ι (t i)) ∧ (∀ i z, P.j (blockScalarDiagonal i z : GL (Fin n) K) = blockScalarDiagonal i (P.ι z)) ∧
    (∀ x : GL (Fin n) K, GeneralLinearGroup.det (P.j x) = P.ι (GeneralLinearGroup.det x)) ∧ P.ι 1 = 1 ∧ ∀ s t, P.ι (s * t) = P.ι s * P.ι t
  ap : ∀ u, P.IsAwayFromPlace u → (∀ x : GL (Fin n) K, gv u (P.j x) = 1) ∧ ∀ y : GL (Fin n) (u.adicCompletion k), P.π (finitePlaceEmbedding u y) = 1
  inf : (∀ u, P.IsAwayFromPlace u) → (∀ x : GL (Fin n) K, jE (glInfiniteComponent (P.j x)) = P.j x) ∧ ∀ y : G k n, glInfiniteComponent y = 1 → P.π y = 1
def AllPlaceFactorProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] (K : Type) [NormedField K] (P : AdelicFactorPlace k K) (n : ℕ), PlaceFactorProperties P n
def FinitePlaceFactorExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k), ∃ P : AdelicFactorPlace k (v.adicCompletion k), (∀ x, P.s x = ev v x) ∧
  (∀ n, (P.j : GL (Fin n) _ →* _) = finitePlaceEmbedding v ∧ (P.π : G k n →* _) = gv v) ∧ ∀ u ≠ v, P.IsAwayFromPlace u
def InfinitePlaceFactorExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : InfinitePlace k) (τ : k →+* ℂ), InfinitePlace.mk τ = w →
  (∀ e : w.Completion ≃+* ℝ, ∃ P : AdelicFactorPlace k ℝ, P.Inf ∧ P.InfinitesimalCharacterCompatible τ ∧ ∀ n, (P.j : GL (Fin n) ℝ →* _) = infinitePlaceEmbedding w e) ∧
  ∀ e : w.Completion ≃+* ℂ, Continuous e → (∀ x : k, e (algebraMap k _ x) = τ x) → ∃ P : AdelicFactorPlace k ℂ, P.Inf ∧ P.InfinitesimalCharacterCompatible τ ∧ ∀ n, (P.j : GL (Fin n) ℂ →* _) = infinitePlaceEmbedding w e
def St_cof : Prop := ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] (n : ℕ),
  LocallyCompactSpace (GL (Fin n) R) ∧ SecondCountableTopology (GL (Fin n) R) ∧ (∀ Ω : Set (GL (Fin n) R), IsCompact Ω → IsClosed (UnipotentSaturation₂ Ω)) ∧
  ∃ χ : ℕ → GL (Fin n) R → ℝ, (∀ i, Continuous (χ i) ∧ IsLeftUnipotentInvariant (χ i) ∧ (∀ g, 0 ≤ χ i g ∧ χ i g ≤ 1) ∧ HasCompactSupportModUnipotent fun g => (χ i g : ℂ)) ∧ ∀ Ω, IsCompact Ω → ∀ᶠ i in atTop, ∀ g ∈ Ω, χ i g = 1
def UnipotentQuotientFiniteMeasure : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (Ω : Set (G k n)), IsCompact Ω → qm k n 0 (UnipotentSaturation₂ Ω) < ⊤ ∧
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ F : G k n → ℝ≥0∞, Measurable F → IsInvariantRationalUnipotentFromRow 0 F → ∫⁻ g in Ω, F g ∂Measure.haar ≤ C * ∫⁻ g in UnipotentSaturation₂ Ω, F g ∂qm k n 0
def ExistsDataOffFiniteSet : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)), HasIwahoriTypePlaces k m → ∃ D : AuxiliaryPlaceData k, D.IsAdmissibleAuxiliaryPlaces ∧ D.u₀ ∉ T ∧ D.u₁ ∉ T ∧ D.u₂ ∉ T ∧
  ∀ f : Form k, f.n = m → InCuspidalClass f f.φ → IwahoriForms.IwX D.u₁ D.t D.ξ f.φ → f.IsTemperedAtAlmostAllPlaces
def St_b1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (D : AuxiliaryPlaceData k) (W : G k m → ℂ), D.IsAdmissibleAuxiliaryPlaces → Continuous W → ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 W → W 1 ≠ 0 → ∃ b : G k m → ℂ, IsAdapted₂ D b ∧ b 1 ≠ 0
def TensorProductAdapted : Prop := ∀ (k : Type) [Field k] [NumberField k] (K : Type) [NormedField K] (P : AdelicFactorPlace k K) (m : ℕ) (D : AuxiliaryPlaceData k) (b : G k m → ℂ) (f : GL (Fin m) K → ℂ), P.IsAwayFromPlace D.u₀ → P.IsAwayFromPlace D.u₁ → P.IsAwayFromPlace D.u₂ → IsAdapted₂ D b →
  (Continuous f → TyN (fun x => psi (P.s x)) f → HasCompactSupportModUnipotent f → IsAdapted₂ D (P.placeTensor f b)) ∧ (∀ t, unipotentSaturationCutoff D.u₂ t (P.placeTensor f b) = P.placeTensor f (unipotentSaturationCutoff D.u₂ t b)) ∧ ∃ B : ℝ, ∀ h, b (P.off h) ≠ 0 → |lnd (P.off h)| ≤ B
def St_cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (D : AuxiliaryPlaceData k) (A : G k m → ℂ) t, D.IsAdmissibleAuxiliaryPlaces → t ≠ 0 → IsAdapted₂ D A → Continuous (unipotentSaturationCutoff D.u₂ t A) ∧ ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 (unipotentSaturationCutoff D.u₂ t A) ∧ HasCompactSupportModUnipotent (unipotentSaturationCutoff D.u₂ t A) ∧
  (2 ≤ m → Eqv D.u₀ D.δ D.ϖ (unipotentSaturationCutoff D.u₂ t A)) ∧ IwahoriForms.IwX D.u₁ D.t D.ξ⁻¹ (unipotentSaturationCutoff D.u₂ t A) ∧ ∃ C, ∀ g, ‖A g‖ ≤ C
def AdaptedMeasureIsQuotientMeasure : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) (m : ℕ) (D : AuxiliaryPlaceData k) (b : G k m → ℂ), P.Inf → IsAdapted₂ D b → b 1 ≠ 0 → UnipotentQuotientMeasureProperties (P.lam b)
def St_one : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (u : Pl k) (Ω : Set (G k m)), IsCompact Ω → ∃ t : u.adicCompletion k, t ≠ 0 ∧ ‖t‖ < 1 ∧ ∀ (γ : GL (Fin m) k) (h : G k m),
  h ∈ UnipotentSaturation₂ Ω → rat γ * h ∈ UnipotentSaturation₂ Ω → gv u h ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ u m t) → gv u (rat γ * h) ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ u m t) → Uni γ
def St_par : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (h : 0 < m), ∃ e : ℕ → ℕ → G k m → ℂ, (∀ n i, e n i = 0 ∨ IsCuspidalEigenform₂ h (e n i)) ∧ ∀ F, IsBoundedAutomorphicScalarFixed F →
  (∀ n, ∑' i, ‖∫ g, F g * e n i g ∂mu0 k m‖ₑ ^ 2 ≤ ∫⁻ g, ‖F g‖ₑ ^ 2 ∂mu0 k m) ∧
  (IsCuspidalFunction₂ F → ∫⁻ g, ‖F g‖ₑ ^ 2 ∂mu0 k m ≤ liminf (fun n => ∑' i, ‖∫ g, F g * e n i g ∂mu0 k m‖ₑ ^ 2) atTop)
def St_prj : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (h : 0 < m) (u : Pl k) t ξ (φ : G k m → ℂ), IwahoriForms.IsUnitaryCharactersOfLevel u t ξ → IsCuspidalEigenform₂ h φ → ∃ φ', (φ' = 0 ∨ IsCuspidalEigenform₂ h φ') ∧ IwahoriForms.IwX u t ξ φ' ∧
  ∀ F, IsBoundedAutomorphicScalarFixed F → IwahoriForms.IwX u t ξ⁻¹ F → ∫ g, F g * φ g ∂mu0 k m = ∫ g, F g * φ' g ∂mu0 k m
def AdaptedWeightedL2Inequality : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (h : 0 < m) (D : AuxiliaryPlaceData k) (ι : Type) [Fintype ι] (A₀ : G k m → ℂ) (A : ι → G k m → ℂ) (ω₀ : ℝ → ℝ≥0∞) (ω : ι → ℝ → ℝ≥0∞),
  D.IsAdmissibleAuxiliaryPlaces → IsAdapted₂ D A₀ → (∀ i, IsAdapted₂ D (A i)) → Measurable ω₀ → (∀ i, Measurable (ω i)) →
  (∀ t φ d₀ (d : ι → ℝ → ℂ), t ≠ 0 → IsCuspidalEigenform₂ h φ → IwahoriForms.IwX D.u₁ D.t D.ξ φ → Den (fun g => unipotentSaturationCutoff D.u₂ t A₀ g * φ g) d₀ → (∀ i, Den (fun g => unipotentSaturationCutoff D.u₂ t (A i) g * φ g) (d i)) →
    ∫⁻ x, ‖d₀ x‖ₑ ^ 2 * ω₀ x ≤ ∑ i, ∫⁻ x, ‖d i x‖ₑ ^ 2 * ω i x) →
  ∫⁻ g, ‖A₀ g‖ₑ ^ 2 * ω₀ (lnd g) ∂qm k m 0 ≤ ∑ i, ∫⁻ g, ‖A i g‖ₑ ^ 2 * ω i (lnd g) ∂qm k m 0
def St_low0 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) (m : ℕ) (h : 0 < m) (ν : Measure (GL (Fin m) 𝕜)) (W : G k m → ℂ), P.Inf → IsBiInvariantHaarMeasure ν → HasIwahoriTypePlaces k m →
  (∀ φ hφ, Form.IsTemperedAtAlmostAllPlaces ⟨m, h, φ, hφ⟩ → P.HasHalfIntegerInfinitesimalCharacter ⟨m, h, φ, hφ⟩ ν) → Continuous W → ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 W → W 1 ≠ 0 → ∃ lam, UnipotentQuotientMeasureProperties lam ∧ WeightedNormOperatorComparison ν lam

end GeneralLinearForms.PoincareParseval
