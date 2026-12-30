import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.Statements

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Module Filter Topology
open scoped Pointwise
def FiniteIdealsTestRayCharacters : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K], ∃ T : Finset (Ideal (𝓞 K)), (∀ I ∈ T, IsNonzeroCoprimeIdeal p I) ∧
  ∀ (A : Type) [CommGroup A] (d : Ideal (𝓞 K) → A), (∀ a : A, a ^ p = 1) → (∃ M, IsTrivialOnRay (p ^ M) d) → (∀ I ∈ T, om d I = 1) → ∀ I, IsNonzeroCoprimeIdeal p I → om d I = 1
def TotallyComplexRayCharacters : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsTotallyComplex K],
  {ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod p) | IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)) ∧ ∀ q : Ideal (𝓞 Ω), q.IsMaximal → (p : 𝓞 Ω) ∉ q → q.inertia (Ω ≃ₐ[K] Ω) ≤ ψ.ker}.Finite
def TA : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l N : ℕ) (q : Ideal (𝓞 Ω)) (g h : Ω ≃ₐ[ℚ] Ω) (W : OpenNormalSubgroup (Ω ≃ₐ[ℚ] Ω)), l.Prime → q.IsMaximal → (l : 𝓞 Ω) ∈ q →
  h • q = q → (∀ z : 𝓞 Ω, h • z - z ^ N ∈ q) → g ∈ q.inertia (Ω ≃ₐ[ℚ] Ω) → ∃ a, (h * g * h⁻¹ * (g ^ N)⁻¹) ^ l ^ a ∈ W
def CyclotomicCharacterAwayFromP : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => Continuous (cy p ℚ Ω) ∧ ∀ (N : ℕ) (q : Ideal (𝓞 Ω)) (h : Ω ≃ₐ[ℚ] Ω), q.IsMaximal → (p : 𝓞 Ω) ∉ q → (∀ z : 𝓞 Ω, h • z - z ^ N ∈ q) → (cy p ℚ Ω h : ℤ_[p]) = N
def AV (T : ∀ (K V : Type) [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V], (V →L[K] V) → Prop) : Prop :=
  ∀ (K V : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V] [CompleteSpace V] (P : V →L[K] V), T K V P
def LocallyFinitePartFiniteDim : Prop := AV fun K V _ _ _ P => ∀ (n : ℕ) (ev : V →L[K] (Fin n → K)), (∀ v, ‖v‖ ≤ max ‖P v‖ ‖ev v‖) → Function.Injective P → (∀ v, Tendsto (fun N => P^[N] v) atTop (𝓝 0)) →
  ∃ q : Polynomial K, q ≠ 0 ∧ ∀ W : Submodule K V, FiniteDimensional K W → (∀ v ∈ W, P v ∈ W) → ∀ v ∈ W, Polynomial.aeval P q v = 0
def IC : Prop := AV fun K V _ _ _ t => ∀ (p : ℕ) (e : K), p.Prime → ‖(p : K)‖ < 1 → ‖e - 1‖ < 1 → (∀ v, ‖t v‖ ≤ ‖v‖) → ∀ v, (∀ ε > 0, ∃ k, ‖t^[p ^ k] v - v‖ ≤ ε) →
  Tendsto (fun N => (t - e • (1 : V →L[K] V))^[N] v) atTop (𝓝 0)
def FinitePointsBoundAlmostInvariant : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Type) [Group X] [TopologicalSpace X] [Pf X] (t : X → X) (S : Set X),
  {φ : X →ₜ* Multiplicative (ZMod p) | (∀ x, φ (t x) = φ x) ∧ ∀ x ∈ S, φ x = 1}.Finite → ∃ (n : ℕ) (y : Fin n → X), ∀ (f : X → ℂ_[p]) (e : ℂ_[p]) (c : ℝ), 0 ≤ c → ‖e - 1‖ < 1 → Continuous f →
    (∀ g h, f (g * h) = f g + f h) → (∀ x ∈ S, f x = 0) → (∀ x, ‖f (t x) - e * f x‖ ≤ c) → (∀ j, ‖f (y j)‖ ≤ c) → ∀ x, ‖f x‖ ≤ c
def SectionOverOpenUnits : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [Pf G] (χ : G →* ℤ_[p]ˣ) (d : G), Continuous χ → ¬ IsOfFinOrder (χ d) →
  ∃ (r : ℕ) (σ : ℤ_[p]ˣ → G), ContinuousOn σ {u | PadicInt.toZModPow r (u : ℤ_[p]) = 1} ∧ ∀ u : ℤ_[p]ˣ, PadicInt.toZModPow r (u : ℤ_[p]) = 1 →
    σ u ∈ (Subgroup.zpowers d).topologicalClosure ∧ χ (σ u) = u ∧ ∀ v : ℤ_[p]ˣ, PadicInt.toZModPow r (v : ℤ_[p]) = 1 → σ (u * v) = σ u * σ v
section
variable (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
def Lo (g : Ω ≃ₐ[ℚ] Ω) : Prop := ∃ w : Ideal (𝓞 Ω), w.IsMaximal ∧ ((p : 𝓞 Ω) ∈ w ∧ g • w = w ∨ g ∈ w.inertia (Ω ≃ₐ[ℚ] Ω))
variable {p}
def Km (κ : Ω → (Ω ≃ₐ[ℚ] Ω) → ℤ_[p]) : Prop := ∀ k, ∃ ζ : Ω, IsPrimitiveRoot ζ (p ^ k) ∧ ∀ (ρ : Ω) g, ρ ≠ 0 → cy p ℚ Ω g = 1 → g (ρ ^ p ^ k) = ρ ^ p ^ k →
  g ρ = ζ ^ (PadicInt.toZModPow k (κ (ρ ^ p ^ k) g)).val * ρ
end
def InfiniteOrderCyclotomicElementStatement : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ (U : OpenNormalSubgroup (Ω ≃ₐ[ℚ] Ω)), ∀ d ∈ U, ¬ IsOfFinOrder (cy p ℚ Ω d) →
  {φ : ↥(U.toSubgroup ⊓ (cy p ℚ Ω).ker) →ₜ* Multiplicative (ZMod p) | (∀ g g', g'.1 = d * g.1 * d⁻¹ → φ g' = φ g) ∧ ∀ g, Lo p g.1 → φ g = 1}.Finite
def CyclotomicEigenvalueStatement : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ (U : OpenNormalSubgroup (Ω ≃ₐ[ℚ] Ω)), ∀ d ∈ U, ¬ IsOfFinOrder (cy p ℚ Ω d) → ∃ m > 0, ∀ e : ℂ_[p], IsOfFinOrder e → e ^ m ≠ 1 →
  ∀ f : ↥(U.toSubgroup ⊓ (cy p ℚ Ω).ker) → ℂ_[p], IsFiniteRankAdditiveMap ⊤ f → (∀ g, Lo p g.1 → f g = 0) → (∀ g g', g'.1 = d * g.1 * d⁻¹ → f g' = e * f g) → f = 0
def KX : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∃ κ : Ω → (Ω ≃ₐ[ℚ] Ω) → ℤ_[p], Km κ
def KummerCharacterProperties : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ κ : Ω → (Ω ≃ₐ[ℚ] Ω) → ℤ_[p], Km κ → ∀ x : Ω, x ≠ 0 → ContinuousOn (κ x) {g | cy p ℚ Ω g = 1 ∧ g x = x} ∧ ∀ g, cy p ℚ Ω g = 1 → g x = x →
  (∀ h, cy p ℚ Ω h = 1 → h x = x → κ x (g * h) = κ x g + κ x h) ∧ (∀ y, y ≠ 0 → g y = y → κ (x * y) g = κ x g + κ y g) ∧ (IsOfFinOrder x → κ x g = 0) ∧
  (∀ γ : Ω ≃ₐ[ℚ] Ω, κ (γ x) (γ * g * γ⁻¹) = cy p ℚ Ω γ * κ x g) ∧
  ∀ (ε : (𝓞 Ω)ˣ) (q : Ideal (𝓞 Ω)), ((ε : 𝓞 Ω) : Ω) = x → q.IsMaximal → (p : 𝓞 Ω) ∉ q → g ∈ q.inertia (Ω ≃ₐ[ℚ] Ω) → κ x g = 0
def KummerCharacterUnitLogarithm : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ (κ : Ω → (Ω ≃ₐ[ℚ] Ω) → ℤ_[p]) lg (τ : Ω →+* ℂ_[p]) w (n : ℕ) (ε : Fin n → (𝓞 Ω)ˣ) (c : Fin n → ℤ_[p]) (g : Ω ≃ₐ[ℚ] Ω), Km κ → IsPadicLogOnNormOne lg → IsPlaceOfEmbedding₃ τ w →
  g • w = w → cy p ℚ Ω g = 1 → (∀ i, g ((ε i : 𝓞 Ω) : Ω) = ((ε i : 𝓞 Ω) : Ω)) → ∑ i, (c i : ℚ_[p]) • lg (τ ((ε i : 𝓞 Ω) : Ω)) = 0 → ∑ i, c i * κ ((ε i : 𝓞 Ω) : Ω) g = 0
def IndependentUnitsIndependentCharacters : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ (κ : Ω → (Ω ≃ₐ[ℚ] Ω) → ℤ_[p]) (V : OpenSubgroup (Ω ≃ₐ[ℚ] Ω)) (n : ℕ) (ε : Fin n → (𝓞 Ω)ˣ) (c : Fin n → ℤ_[p]), Km κ →
  (∀ g ∈ V, ∀ i, g ((ε i : 𝓞 Ω) : Ω) = ((ε i : 𝓞 Ω) : Ω)) → (∀ a : Fin n → ℤ, IsOfFinOrder (∏ i, ε i ^ a i) → a = 0) →
  (∀ g ∈ V, cy p ℚ Ω g = 1 → ∑ i, c i * κ ((ε i : 𝓞 Ω) : Ω) g = 0) → c = 0
def DescentOfUnitRelations : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] lg (ι : F →+* ℂ_[p]) (n : ℕ) (ε : Fin n → (𝓞 F)ˣ) (L : Fin n → (F ≃ₐ[ℚ] F) → ℂ_[p]), IsPadicLogOnNormOne lg →
  (∀ i g, L i g = lg (ι (g ((ε i : 𝓞 F) : F)))) → LinearIndependent ℚ_[p] L → LinearIndependent ℂ_[p] L
def NoNewWeightOnePart : Prop := ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => ∀ (U : OpenNormalSubgroup (Ω ≃ₐ[ℚ] Ω)), ∃ r₀, ∀ r ≥ r₀, ∀ d ∈ U, PadicInt.toZModPow r (cy p ℚ Ω d : ℤ_[p]) = 1 → ∀ f : (Ω ≃ₐ[ℚ] Ω) → ℤ_[p],
  ContinuousOn f {g ∈ U | cy p ℚ Ω g = 1} → (∀ g ∈ U, cy p ℚ Ω g = 1 → (∀ h ∈ U, cy p ℚ Ω h = 1 → f (g * h) = f g + f h) ∧ (Lo p g → f g = 0) ∧
    (∀ y ∈ U, PadicInt.toZModPow (r + 1) (cy p ℚ Ω y : ℤ_[p]) = 1 → f (y * g * y⁻¹) = cy p ℚ Ω y * f g) ∧
    ∑ e ∈ Finset.range p, (cy p ℚ Ω (d ^ e) : ℤ_[p]) * f ((d ^ e)⁻¹ * g * d ^ e) = 0) → ∀ g ∈ U, cy p ℚ Ω g = 1 → f g = 0
end ProPGrothendieck.KummerCharacters₂.E
