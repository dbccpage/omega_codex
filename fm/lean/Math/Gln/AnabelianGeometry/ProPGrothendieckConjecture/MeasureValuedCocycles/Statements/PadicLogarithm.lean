import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.FrobeniusElements

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime]
def IsPadicLogOnNormOne (lg : ℂ_[p] → ℂ_[p]) : Prop := (∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → lg (u * v) = lg u + lg v) ∧
  ∀ u, ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) → ‖lg u - (u - 1)‖ ≤ p * ‖u - 1‖ ^ 2
def IsFiniteRankAdditiveMap {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) (f : G → ℂ_[p]) : Prop := IsOpen (U : Set G) ∧ ContinuousOn f U ∧
  (∀ g ∈ U, ∀ h ∈ U, f (g * h) = f g + f h) ∧ ∃ S : Submodule ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] S ∧ ∀ g ∈ U, f g ∈ S
variable {Ω : Type} [Field Ω]
def IsPlaceOfEmbedding₃ (τ : Ω →+* ℂ_[p]) (w : Ideal (𝓞 Ω)) : Prop := ∀ z : 𝓞 Ω, z ∈ w ↔ ‖τ z‖ < 1
def IsComplexConjugationMap (c : Ω → Ω) : Prop := ∃ φ : Ω →+* ℂ, ∀ z, φ (c z) = starRingEnd ℂ (φ z)
def wt (N : ℕ) (a b : ZMod N) : ℤ := ((a.val + b.val + (-(a + b)).val : ℕ) / N : ℕ)
variable [Algebra ℚ Ω]
def IsAdditiveCharacterType (a : ((Ω ≃ₐ[ℚ] Ω) → ℂ_[p]) → (Ω →+* ℂ_[p]) → ℂ_[p]) : Prop := ∀ U f, IsFiniteRankAdditiveMap U f →
  (∀ (c : ℂ_[p]) f', IsFiniteRankAdditiveMap U f' → a (c • f + f') = c • a f + a f') ∧ (a f = 0 → ∀ g ∈ U, f g = 0) ∧
  (∀ (g : Ω ≃ₐ[ℚ] Ω) τ, a (fun x => f (g⁻¹ * x * g)) τ = a f (τ.comp g)) ∧
  (∀ τ w (J : Subgroup (Ω ≃ₐ[ℚ] Ω)), IsPlaceOfEmbedding₃ τ w → J.relIndex (MulAction.stabilizer _ w) ≠ 0 → (∀ g ∈ J, g ∈ U → f g = 0) → a f τ = 0) ∧
  ∀ n : (Ω →+* ℂ_[p]) → ℤ, (∀ τ, a f τ = n τ) → ∃ k, ∀ τ (c : Ω ≃ₐ[ℚ] Ω), IsComplexConjugationMap c → n τ + n (τ.comp c) = k
variable {P : Type} [Group P] [TopologicalSpace P] (A : FreePair₂ p P)
def FreePair₂.cm : P := A.x (ofAdd 1) * A.y (ofAdd 1) * (A.x (ofAdd 1))⁻¹ * (A.y (ofAdd 1))⁻¹
def FreePair₂.IsNormalisedCrossedHom (u v : ℂ_[p]) (φ : P → ℂ_[p]) : Prop := ∃ ψ : P →* ℂ_[p], IsLocallyConstant ψ ∧ ψ (A.x (ofAdd 1)) = u ∧ ψ (A.y (ofAdd 1)) = v ∧
  Continuous φ ∧ (∀ g h, φ (g * h) = φ g + ψ g * φ h) ∧ φ A.cm = 1
def FreePair₂.IsNormalisedAction₂ (U : Subgroup (Ω ≃ₐ[ℚ] Ω)) (ρ : (Ω ≃ₐ[ℚ] Ω) → MulAut P) : Prop := IsOpen (U : Set (Ω ≃ₐ[ℚ] Ω)) ∧ (∀ g ∈ U, ∀ h ∈ U, ρ (g * h) = ρ g * ρ h) ∧
  ∃ f : (Ω ≃ₐ[ℚ] Ω) → P, ContinuousOn f U ∧ ∀ g ∈ U, A.IsNormalisedAutomorphism (ρ g, cy p ℚ Ω g) (f g)
def FreePair₂.HasCarryWeights (ρ : (Ω ≃ₐ[ℚ] Ω) → MulAut P) : Prop := ∀ (lg : ℂ_[p] → ℂ_[p]) (n : ℕ), IsPadicLogOnNormOne lg → ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ n) ∧
  ∀ (a b : ZMod (p ^ n)) (φ : (ZMod (p ^ n))ˣ → P → ℂ_[p]) (c : (ZMod (p ^ n))ˣ → ℂ_[p]), a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
    (∀ r : (ZMod (p ^ n))ˣ, A.IsNormalisedCrossedHom (ζ ^ (r.1 * a).val) (ζ ^ (r.1 * b).val) (φ r)) →
    (∀ g, PadicInt.toZModPow n (cy p ℚ Ω g : ℤ_[p]) = 1 → ∑ r, c r * lg (φ r (ρ g A.cm)) = 0) → ∑ r, c r * (wt _ (r.1 * a) (r.1 * b) - 1 : ℤ) = 0
def FreePair₂.ConjugateActionsAt (U : Subgroup (Ω ≃ₐ[ℚ] Ω)) (ρ ρ' : (Ω ≃ₐ[ℚ] Ω) → MulAut P) (w : Ideal (𝓞 Ω)) (u : ℤ_[p]ˣ) : Prop :=
  ∃ (α : MulAut P) (f : P) (J : Subgroup (Ω ≃ₐ[ℚ] Ω)), A.IsNormalisedAutomorphism (α, u) f ∧ J.relIndex (MulAction.stabilizer _ w) ≠ 0 ∧ ∀ g ∈ J, g ∈ U → ρ' g = α * ρ g * α⁻¹
variable {K E : Type} [Field K] [Algebra ℚ K] [Algebra K Ω] [IsScalarTower ℚ K Ω] [Group E] [TopologicalSpace E] {n : ℕ}
  {s : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (n + 2))}
def Gd (M : MarkedFreeProPExtension (cy p K Ω) s P E) : Prop := ∃ (A : FreePair₂ p P) (ρ : (Ω ≃ₐ[ℚ] Ω) → MulAut P) (U : Subgroup (Ω ≃ₐ[K] Ω)), A.x = M.c 0 ∧ A.y = M.c 1 ∧
  A.IsNormalisedAction₂ ⊤ ρ ∧ A.HasCarryWeights ρ ∧ IsOpen (U : Set (Ω ≃ₐ[K] Ω)) ∧ ∀ e, M.π e ∈ U → ∃ q, ∀ r, e * M.j r * e⁻¹ = M.j (q * ρ ((M.π e).restrictScalars ℚ) r * q⁻¹)
end
def PadicLogExistenceAndContinuity : Prop := ∀ (p : ℕ) [Fact p.Prime], (∃ lg : ℂ_[p] → ℂ_[p], IsPadicLogOnNormOne lg) ∧ ∀ lg : ℂ_[p] → ℂ_[p], IsPadicLogOnNormOne lg → ContinuousOn lg {u | ‖u‖ = 1} ∧
  (∀ u, ‖u‖ = 1 → (lg u = 0 ↔ IsOfFinOrder u)) ∧ (∀ (σ : ℂ_[p] →+* ℂ_[p]) u, (∀ z, ‖σ z‖ = ‖z‖) → ‖u‖ = 1 → lg (σ u) = σ (lg u)) ∧
  ∀ (S : Subalgebra ℚ_[p] ℂ_[p]) u, FiniteDimensional ℚ_[p] S → u ∈ S → ‖u‖ = 1 → lg u ∈ S
def PlacesOfPadicEmbeddings : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω],
  (∀ τ : Ω →+* ℂ_[p], ∃ w : Ideal (𝓞 Ω), w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w ∧ IsPlaceOfEmbedding₃ τ w) ∧ (∀ τ τ' : Ω →+* ℂ_[p], ∃ g : (Ω ≃ₐ[ℚ] Ω), τ' = τ.comp g) ∧
  ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → (∃ τ : Ω →+* ℂ_[p], IsPlaceOfEmbedding₃ τ w) ∧ ∀ u, ∃ g : (Ω ≃ₐ[ℚ] Ω), g • w = w ∧ cy p ℚ Ω g = u
def LA : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (lg : ℂ_[p] → ℂ_[p]) (A : 𝓞 K → ℂ_[p]), IsPadicLogOnNormOne lg →
  (∀ x y, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → IsNonzeroCoprimeIdeal p (Ideal.span {y}) → A (x * y) = A x + A y) →
  (∀ ε > 0, ∃ M : ℕ, ∀ x, (p : 𝓞 K) ^ M ∣ x - 1 → ‖A x‖ < ε) → ∃! a : (K →+* ℂ_[p]) → ℂ_[p], ∀ x, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → A x = ∑ τ, a τ * lg (τ x)
def LL : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (lg : ℂ_[p] → ℂ_[p]) (a : (K →+* ℂ_[p]) → ℂ_[p]) (τ₀ : K →+* ℂ_[p])
  (v₀ : Ideal (𝓞 K)), IsPadicLogOnNormOne lg → IsPlaceOfEmbedding₃ τ₀ v₀ → (∀ ε > 0, ∃ M : ℕ, ∀ x : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {x}) →
    (∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v → v = v₀ ∨ x - 1 ∈ v ^ M) → ‖∑ τ, a τ * lg (τ x)‖ < ε) → a τ₀ = 0
def UnitTypePurity : Prop := ∀ (K L : Type) [Field K] [NumberField K] [IsGalois ℚ K] [Field L] [CharZero L] (n : (K →+* L) → ℤ),
  (∀ ε : (𝓞 K)ˣ, IsOfFinOrder (∏ τ : K →+* L, τ ((ε : 𝓞 K) : K) ^ n τ)) → ∃ k, ∀ τ (c : K ≃ₐ[ℚ] K), IsComplexConjugationMap c → n τ + n (τ.comp c) = k
def TotallyComplexFieldPadicLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsTotallyComplex K]
  (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative ℂ_[p]), IsFiniteRankAdditiveMap ⊤ (fun g => (ψ g).toAdd) → ∃ d, Fd p ψ d ∧
    ((∀ x, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → om d (Ideal.span {x}) = 1) → ψ = 1) ∧ ∀ ε > 0, ∃ M : ℕ, ∀ x : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {x}) →
      (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → MulAction.stabilizer (Ω ≃ₐ[K] Ω) w ≤ ψ.ker ∨ x - 1 ∈ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) ^ M) →
      ‖(om d (Ideal.span {x})).toAdd‖ < ε
def ExistsGaloisFunctionEmbeddingMap : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω], ∃ a : ((Ω ≃ₐ[ℚ] Ω) → ℂ_[p]) → (Ω →+* ℂ_[p]) → ℂ_[p], IsAdditiveCharacterType a
def O2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (a : ((Ω ≃ₐ[ℚ] Ω) → ℂ_[p]) → (Ω →+* ℂ_[p]) → ℂ_[p])
  (D : Type) [CommGroup D] [Fintype D] (χ : (Ω ≃ₐ[ℚ] Ω) →* D) (f : D → (Ω ≃ₐ[ℚ] Ω) → ℂ_[p]) (s : D → ℂ_[p]) (τ₀ : Ω →+* ℂ_[p]), IsAdditiveCharacterType a → Function.Surjective χ →
  (∀ r, IsFiniteRankAdditiveMap χ.ker (f r)) → (∀ r g, ∀ x ∈ χ.ker, f r (g⁻¹ * x * g) = f (r * χ g) x) →
  (∀ c : D → ℂ_[p], (∀ x ∈ χ.ker, ∑ r, c r * f r x = 0) → ∑ r, c r * s r = 0) →
  ∃ e : D → ℂ_[p], ∀ r (g : (Ω ≃ₐ[ℚ] Ω)), a (∑ t, e t • f (r * t)) (τ₀.comp g) = s (r * χ g)
def FreePairRootsOfUnityLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) (n : ℕ) (u v : ℂ_[p]), u ^ p ^ n = 1 → v ^ p ^ n = 1 → u ≠ 1 →
  (∃ φ, A.IsNormalisedCrossedHom u v φ) ∧ ∀ φ, A.IsNormalisedCrossedHom u v φ → (∀ q, A.ex q = 1 → A.ey q = 1 → ‖φ q‖ ≤ 1 ∧ φ q ∈ Algebra.adjoin ℚ_[p] {u, v}) ∧
    ∀ b f φ', A.IsNormalisedAutomorphism b f → A.IsNormalisedCrossedHom (u ^ (PadicInt.toZModPow n (b.2 : ℤ_[p])).val) (v ^ (PadicInt.toZModPow n (b.2 : ℤ_[p])).val) φ' →
      ‖φ (b.1 A.cm)‖ = 1 ∧ ∀ q, A.ex q = 1 → A.ey q = 1 → φ (b.1 q) = φ (b.1 A.cm) * φ' q
def WeightReflectionIdentity : Prop := ∀ (N : ℕ) [NeZero N], (∀ a b : ZMod N, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → wt N a b + wt N (-a) (-b) = 3) ∧
  ∀ u : (ZMod N)ˣ, (∀ a b : ZMod N, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → wt N (u * a) (u * b) = wt N a b) → u = 1
def RationalGaloisActionLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P)
  (U : Subgroup (Ω ≃ₐ[ℚ] Ω)) (ρ ρ' : (Ω ≃ₐ[ℚ] Ω) → MulAut P), A.IsNormalisedAction₂ ⊤ ρ → A.HasCarryWeights ρ → A.IsNormalisedAction₂ U ρ' →
  (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∃ u, A.ConjugateActionsAt U ρ ρ' w u) → ∀ (w : Ideal (𝓞 Ω)) (c : (Ω ≃ₐ[ℚ] Ω)) u u', w.IsMaximal → (p : 𝓞 Ω) ∈ w →
    c = 1 ∨ IsComplexConjugationMap c → A.ConjugateActionsAt U ρ ρ' w u → A.ConjugateActionsAt U ρ ρ' (c • w) u' → u = u'
def RationalGaloisTowerLemma : Prop := ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra ℚ Ω] [IsScalarTower ℚ K Ω] (H : Subgroup (Ω ≃ₐ[ℚ] Ω)),
  (∀ g : Ω ≃ₐ[K] Ω, g.restrictScalars ℚ ∈ H) → (∀ c : (Ω ≃ₐ[ℚ] Ω), IsComplexConjugationMap c → c ∈ H) → ∀ w w' : Ideal (𝓞 Ω), w.IsMaximal → w'.IsMaximal →
  (w.comap (algebraMap (𝓞 K) (𝓞 Ω))).comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) =
    (w'.comap (algebraMap (𝓞 K) (𝓞 Ω))).comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) → ∃ h ∈ H, w' = h • w
def ExtensionPairActionLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω P E P' E' : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra ℚ Ω] [IsScalarTower ℚ K Ω]
  [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E']
  (n : ℕ) (s : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (n + 2))) (M : MarkedFreeProPExtension (cy p K Ω) s P E) (M' : MarkedFreeProPExtension (cy p K Ω) s P' E'), Gd M →
  (∀ v v' : Ideal (𝓞 (maximalRealSubfield K)), v.IsMaximal → v'.IsMaximal → (p : 𝓞 (maximalRealSubfield K)) ∈ v → (p : 𝓞 (maximalRealSubfield K)) ∈ v' → v = v') →
  (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∃ (u : ℤ_[p]ˣ) (J : Subgroup (Ω ≃ₐ[K] Ω)) (α : P ≃ₜ* P'),
    J.relIndex (MulAction.stabilizer _ w) ≠ 0 ∧ Eqv M M' (fun _ => u) J α) → ∃ (u : ℤ_[p]ˣ) (α : P ≃ₜ* P'), Eqv M M' (fun _ => u) ⊤ α
end ProPGrothendieck.MeasureValuedCocycles
