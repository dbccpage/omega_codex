import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification Module Filter
open scoped Pointwise
section
variable (p : ℕ) [Fact p.Prime] {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {r : ℕ}
abbrev IwasawaAlgebra₂ (r : ℕ) : Type := MvPowerSeries (Fin r) ℤ_[p]
def PPowerOrderCharacters (G : Type) [Group G] [TopologicalSpace G] : Set (G →* ℂ_[p]) := {θ | IsLocallyConstant θ ∧ ∃ k, θ ^ p ^ k = 1}
def FiniteOrderPoints₂ (r : ℕ) : Set (IwasawaAlgebra₂ p r →+* ℂ_[p]) := {e | (∀ c, e (.C c) = algebraMap ℚ_[p] _ c) ∧ ∃ k, ∀ i, e (1 + .X i) ^ p ^ k = 1}
variable {p}
def bn (v : Fin r → ℤ_[p]) : IwasawaAlgebra₂ p r := ∏ i, (PowerSeries.binomialSeries ℤ_[p] (v i)).subst (MvPowerSeries.X i)
def TwistedContinuousCocycles (θ : G → ℂ_[p]) : Submodule ℂ_[p] (G → ℂ_[p]) := Submodule.span _ {c | Continuous c ∧ ∀ u v, c (u * v) = c u + θ u * c v}
def IsCoboundaryOn₂ (θ c : G → ℂ_[p]) (A : Set G) : Prop := ∃ b, ∀ u ∈ A, c u = b * (θ u - 1)
def IsUniversalCharacterCocycle (α : G → Fin r → ℤ_[p]) {N : Type} [AddCommGroup N] [Module (IwasawaAlgebra₂ p r) N] (φ : G → N) : Prop := (∀ u v, φ (u * v) = φ u + bn (α u) • φ v) ∧
  ∀ k, IsLocallyConstant fun u => (IsLocalRing.maximalIdeal (IwasawaAlgebra₂ p r) ^ k • ⊤ : Submodule (IwasawaAlgebra₂ p r) N).mkQ (φ u)
variable (χ : G →* ℤ_[p]ˣ)
def xc (u : G) : ℂ_[p] := algebraMap ℚ_[p] _ (χ u : ℤ_[p])
def ForAlmostAllCyclotomicCharacters (T : (G →* ℂ_[p]) → Prop) : Prop := {θ ∈ PPowerOrderCharacters p G | (∀ u, χ u = 1 → θ u = 1) ∧ ¬ T θ}.Finite
def IsTransferFromAllLayers (α c : G → ℤ_[p]) : Prop := ∀ j, ∃ e : G → ZMod (p ^ j) → ℤ_[p], Continuous e ∧ ∀ u, ∑ᶠ t, e u t = c u ∧ ∀ v t, e (u * v) t = e u t + χ u * e v (t - PadicInt.toZModPow j (α u))
def L1 (h : ℕ) : Prop := (ContinuousCharactersModN p G).Finite ∧ (∃ u, χ u ≠ 1) ∧ finrank ℂ_[p] (TwistedContinuousCocycles (xc χ)) = h + 2 ∧ ∀ θ ∈ PPowerOrderCharacters p G, finrank ℂ_[p] (TwistedContinuousCocycles θ) = h + 1 ∧ (θ ≠ 1 → finrank ℂ_[p] (TwistedContinuousCocycles (xc χ * ⇑θ)) = h + 1)
def L2 : Prop := ∀ φ ∈ ContinuousCharactersModN p G, ∃ (α : G →ₜ* Multiplicative ℤ_[p]) (H : Subgroup G) (z : H →ₜ* Multiplicative ℤ_[p]), (∀ u, u ∈ H ↔ (p : ℤ_[p]) ∣ (α u).toAdd) ∧ ∀ u : H, (φ u).toAdd = ZMod.castHom (by simp) _ (PadicInt.toZMod (z u).toAdd)
def L3 (H : Subgroup G) : Prop := ∃ R : B.ContinuousTwistedCocycles₂ χ H →ₗ[ℚ_[p]] Dual ℚ_[p] (B.ContinuousTwistedCocycles₂ (1 : G →* ℤ_[p]ˣ) H), Function.Surjective R ∧ ∀ (c : B.ContinuousTwistedCocycles₂ χ H) (z : B.ContinuousTwistedCocycles₂ 1 H), (∀ α e : H → ℤ_[p], (∀ u, z.1 u = (α u : ℚ_[p]) ∧ c.1 u = (e u : ℚ_[p])) → IsTransferFromAllLayers (χ.comp H.subtype) α e → R c z = 0) ∧
  ∀ d ∈ Subgroup.normalizer (H : Set G), ∀ (c' : B.ContinuousTwistedCocycles₂ χ H) (z' : B.ContinuousTwistedCocycles₂ 1 H), (∀ u u' : H, u.1 = d * u' * d⁻¹ → z'.1 u = z.1 u' ∧ c'.1 u = (χ d : ℤ_[p]) * c.1 u') → R c' z' = R c z
def Lo : Prop := Continuous χ ∧ (∀ u, ‖(χ u : ℤ_[p]) - 1‖ < 1) ∧ ∃ h ≥ 2, ∀ H : Subgroup G, IsOpen (H : Set G) → L1 (χ.comp H.subtype) (h * H.index) ∧ L2 (p := p) (G := H) ∧ L3 χ H
variable (S : Set X)
def G1 : Prop := (ContinuousCharactersModN p G).Finite ∧ ∃ ρ, ForAlmostAllCyclotomicCharacters χ (fun θ => finrank ℂ_[p] (TwistedContinuousCocycles θ) = ρ + 1) ∧ ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ θ ∈ PPowerOrderCharacters p H, θ ≠ 1 → ρ * H.index + 1 ≤ finrank ℂ_[p] (TwistedContinuousCocycles θ)
def G2 : Prop := ∀ x ∈ S, (stabilizer G x).map χ = χ.range ∧ ForAlmostAllCyclotomicCharacters χ (fun θ => ∀ c ∈ TwistedContinuousCocycles θ, (∀ y ∈ S \ orbit G x, IsCoboundaryOn₂ θ c (stabilizer G y)) → IsCoboundaryOn₂ θ c ⊤) ∧
  ∀ y ∈ S \ orbit G x, ForAlmostAllCyclotomicCharacters χ fun θ => ∀ e ∈ TwistedContinuousCocycles (θ.comp (stabilizer G x).subtype), ∃ c ∈ TwistedContinuousCocycles θ, IsCoboundaryOn₂ θ c (stabilizer G y) ∧ ∀ u : stabilizer G x, c u = e u
variable (σ : G → G)
def IterateTrivialOnTwistedCohomology : Prop := ForAlmostAllCyclotomicCharacters χ fun θ => ∃ n > 0, ∀ c ∈ TwistedContinuousCocycles θ, IsCoboundaryOn₂ θ (c ∘ σ^[n] - c) ⊤
def IterateFixesPadicHomomorphisms : Prop := ∃ n > 0, ∀ (z : G →ₜ* Multiplicative ℤ_[p]) u, χ u = 1 → z (σ^[n] u) = z u
end
def FX : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ r (α : G →ₜ* Multiplicative (Fin r → ℤ_[p])), (ContinuousCharactersModN p G).Finite → ∃ (O : Type) (_ : AddCommGroup O) (_ : Module (IwasawaAlgebra₂ p r) O) (_ : Module.Finite (IwasawaAlgebra₂ p r) O) (φ : G → O), IsUniversalCharacterCocycle (toAdd ∘ α) φ ∧
  (∀ (N : Type) [AddCommGroup N] [Module (IwasawaAlgebra₂ p r) N] [Module.Finite (IwasawaAlgebra₂ p r) N] (ψ : G → N), IsUniversalCharacterCocycle (toAdd ∘ α) ψ → ∃! f : O →ₗ[IwasawaAlgebra₂ p r] N, f ∘ φ = ψ) ∧ Submodule.span (IwasawaAlgebra₂ p r) (Set.range φ) = ⊤ ∧
  ∀ e : IwasawaAlgebra₂ p r →+* ℂ_[p], (∀ c, e (.C c) = algebraMap ℚ_[p] _ c) → (∀ i, IsAlgebraic ℚ_[p] (e (.X i))) →
    (∃ t < 1, ∀ a ∈ IsLocalRing.maximalIdeal (IwasawaAlgebra₂ p r), ‖e a‖ ≤ t) → ∀ c, c ∈ TwistedContinuousCocycles (fun u => e (bn (α u).toAdd)) ↔ ∃ f : O →ₛₗ[e] ℂ_[p], f ∘ φ = c
def FiniteOrderPointsDense₄ : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), (∀ v v' : Fin r → ℤ_[p], bn (v + v') = bn v * bn v') ∧ (∀ (ζ : Fin r → ℂ_[p]) k, ζ ^ p ^ k = 1 → ∃! e, e ∈ FiniteOrderPoints₂ p r ∧ ∀ i, e (1 + .X i) = ζ i) ∧
  (∀ e ∈ FiniteOrderPoints₂ p r, ∃ t < 1, ∀ a ∈ IsLocalRing.maximalIdeal (IwasawaAlgebra₂ p r), ‖e a‖ ≤ t) ∧ ∀ f : IwasawaAlgebra₂ p r, ((∀ e ∈ FiniteOrderPoints₂ p r, e f = 0) → f = 0) ∧ ∀ v, (∃ i, IsUnit (v i)) → Prime (bn v - 1) ∧ ((∀ e ∈ FiniteOrderPoints₂ p r, e (bn v) = 1 → e f = 0) → bn v - 1 ∣ f)
def EigenvaluesFromTraces : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (Q : Polynomial (IwasawaAlgebra₂ p r)) (w : IwasawaAlgebra₂ p r), Q.Monic → (w = 1 ∨ ∃ v ≠ 0, w = bn v - 1) → (∀ e ∈ FiniteOrderPoints₂ p r, e w ≠ 0 → ∃ k, ∀ z, Q.eval₂ e z = 0 → z ^ p ^ k = 1) →
  ∃ (k : ℕ) (T : Finset (Fin r → ℤ_[p])), Q ∣ (∏ v ∈ T, (.X ^ p ^ k - .C (bn v))) ^ Q.natDegree
def ModulesNearTrivialCharacter : Prop := ∀ (p : ℕ) [Fact p.Prime] (r h : ℕ) (O : Type) [AddCommGroup O] [Module (IwasawaAlgebra₂ p r) O] [Module.Finite (IwasawaAlgebra₂ p r) O] (d : O →ₗ[IwasawaAlgebra₂ p r] IwasawaAlgebra₂ p r) (J : O ≃ₗ[IwasawaAlgebra₂ p r] O) (e₁ : IwasawaAlgebra₂ p r →+* ℂ_[p]), 3 ≤ r →
  LinearMap.range d = Ideal.span (Set.range .X) → (∀ x, d (J x) = d x) → e₁ ∈ FiniteOrderPoints₂ p r → (∀ i, e₁ (.X i) = 0) → (∃ n > 0, ∀ (f : O →ₛₗ[e₁] ℂ_[p]) x, f (((J.1 ^ n - 1) ^ 2 : End _ O) x) = 0) →
  (∀ e ∈ FiniteOrderPoints₂ p r, finrank ℂ_[p] (O →ₛₗ[e] ℂ_[p]) = h ∧ (e ≠ e₁ → ∃ n > 0, ∀ (f : O →ₛₗ[e] ℂ_[p]) x, e (d x) = 0 → f ((J ^ n) x) = f x)) → (∃ n > 0, ∀ (f : O →ₛₗ[e₁] ℂ_[p]) x, f ((J ^ n) x) = f x) ∧
  (r = h → (∀ (f : O →ₛₗ[e₁] ℂ_[p]) x, f (J x) = f x) → ∃ v, ∀ e ∈ FiniteOrderPoints₂ p r, ∀ (f : O →ₛₗ[e] ℂ_[p]) x, e (d x) = 0 → f (J x) = e (bn v) * f x)
def ForallCharactersAndAutomorphisms (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G], (G →* ℤ_[p]ˣ) → (G → G) → Prop) : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (χ : G →* ℤ_[p]ˣ) (σ : G ≃ₜ* G), Lo χ → (∀ u, χ (σ u) = χ u) → T p G χ σ
def ForallOpenSubgroupIterates {G : Type} [Group G] [TopologicalSpace G] (σ : G → G) (T : ∀ H : Subgroup G, (H → H) → Prop) : Prop := ∀ (H : Subgroup G) (τ : H → H), IsOpen (H : Set G) → ∀ n > 0, (∀ u, (τ u).1 = σ^[n] u) → T H τ
def N5 : Prop := ForallCharactersAndAutomorphisms fun _ _ _ _ _ χ σ => IterateTrivialOnTwistedCohomology χ σ → IterateFixesPadicHomomorphisms χ σ
def L6 : Prop := ForallCharactersAndAutomorphisms fun p _ _ _ _ χ σ => ForallOpenSubgroupIterates σ (fun H => IterateFixesPadicHomomorphisms (χ.comp H.subtype)) → PowerFixesPadicHoms p ⊤ σ
def L7 : Prop := ForallCharactersAndAutomorphisms fun p _ G _ _ _ σ => ForallOpenSubgroupIterates σ (fun H _ => PowerFixesPadicHoms p H σ) → (∀ (z : G →ₜ* Multiplicative ℤ_[p]) u, z (σ u) = z u) → ∃ g, ∀ H : Subgroup G, (∀ u, u ∈ H ↔ ∀ z : G →ₜ* Multiplicative ℤ_[p], (p : ℤ_[p]) ∣ (z u).toAdd) →
  ∀ (z : H →ₜ* Multiplicative ℤ_[p]) (u u' : H), u'.1 = g⁻¹ * σ u * g → z u' = z u
def L8 : Prop := ForallCharactersAndAutomorphisms fun p _ _ _ _ _ σ => ForallOpenSubgroupIterates σ (fun H _ => PowerFixesPadicHoms p H σ) → FixesPadicHomsModP p ⊤ σ → IsInnerOnProPQuotient p ⊤ σ
def GlobalCohomologyTriviality : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (X : Type) [MulAction G X] (χ : G →* ℤ_[p]ˣ) (t : Finset X) (S : Set X) (σ : G ≃ₜ* G), Continuous χ → S = ⋃ x ∈ t, orbit G x → (∀ u, χ (σ u) = χ u) → G1 χ → G2 χ S →
  (∀ x ∈ S, IsClosed (stabilizer G x : Set G) ∧ Lo (χ.comp (stabilizer G x).subtype) ∧ (S \ orbit G x).Nonempty ∧ ∃ g : G, ∀ u, σ u • g • x = g • x ↔ u • x = x) →
  ∀ x ∈ S, ∀ τ : stabilizer G x → stabilizer G x, (∀ u, (τ u).1 = σ u) → IterateTrivialOnTwistedCohomology (χ.comp (Subgroup.subtype _)) τ
def ForallOpenGaloisSubgroups (T : ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [TopologicalSpace G] [MulAction G X], (G →* ℤ_[p]ˣ) → Set X → Subgroup G → Prop) : Prop := ForAllKummerExtensionData fun p _ K M _ _ _ =>
  ∀ U : OpenSubgroup (M ≃ₐ[K] M), (∀ g ∈ U, ∀ z : M, z ^ p = 1 → g z = z) → T p (M ≃ₐ[K] M) (Ideal (𝓞 M)) (cy p K M) {x | IsPlaceOver₃ p x} U.toSubgroup
def A1 : Prop := ForallOpenGaloisSubgroups fun _ _ G _ _ _ _ χ S U => ∀ x ∈ S, ∃ h ≥ 2, ∀ H ≤ U ⊓ stabilizer G x, IsClosed (H : Set G) → ∀ n ≠ 0, n = H.relIndex (U ⊓ stabilizer G x) → L1 (χ.comp H.subtype) (h * n)
def A2 : Prop := ForallOpenGaloisSubgroups fun p _ G _ _ _ _ _ S U => ∀ x ∈ S, L2 (p := p) (G := ↥(U ⊓ stabilizer G x))
def A3 : Prop := ForallOpenGaloisSubgroups fun _ _ G _ _ _ _ χ S U => ∀ x ∈ S, ∀ H : Subgroup ↥(U ⊓ stabilizer G x), IsOpen (H : Set ↥(U ⊓ stabilizer G x)) → L3 (χ.comp (Subgroup.subtype _)) H
def A4 : Prop := ForallOpenGaloisSubgroups fun _ _ G _ _ _ _ χ _ U => G1 (χ.comp U.subtype) ∧ ∀ n, {V : Subgroup G | IsOpen (V : Set G) ∧ V.index = n}.Finite
def A5 : Prop := ForallOpenGaloisSubgroups fun _ _ G _ _ _ _ χ S U => ∃ V ≤ U, IsOpen (V : Set G) ∧ G2 (χ.comp V.subtype) S
def TwoPlacesAreSmall : Prop := NumberFieldCase₂.ForallWeightData fun p _ Ω _ _ Φ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ H V₀ : Subgroup (NumberFieldCase₂.RatGaloisGroup Ω), IsClosed (H : Set (NumberFieldCase₂.RatGaloisGroup Ω)) → H ≤ V₀ → IsOpen (V₀ : Set (NumberFieldCase₂.RatGaloisGroup Ω)) → (∀ l ∈ V₀, ∀ x ∈ H, l * x * l⁻¹ ∈ H) →
  (∀ (y : (𝓞 Ω)ˣ) k, (∀ x ∈ H, x • y.1 ^ p ^ k = y.1 ^ p ^ k) → ∀ x ∈ H, x • y.1 = y.1) → (∀ g : NumberFieldCase₂.RatGaloisGroup Ω, (stabilizer _ (g • Φ.w) ⊓ V₀ ⊔ H).index = 0) → ∃ V, H ≤ V ∧ V ≤ V₀ ∧ IsOpen (V : Set (NumberFieldCase₂.RatGaloisGroup Ω)) ∧
  ∀ [Fintype (NumberFieldCase₂.RatGaloisGroup Ω ⧸ V)] (x x' : NumberFieldCase₂.RatGaloisGroup Ω ⧸ V) A, (∀ f ∈ A, ∀ y, f y ≠ 0 → y ∈ orbit Φ.D x ∪ orbit Φ.D x') → ∀ᶠ r in atTop, ∀ E ∈ ({Φ.C (NumberFieldCase₂.tw p (NumberFieldCase₂.qt V) r), Φ.UnitLogarithmSpan (NumberFieldCase₂.tw p (NumberFieldCase₂.qt V) r)} : Set _), E ⊓ NumberFieldCase₂.bc (NumberFieldCase₂.nw r A) = ⊥
def OfG : Prop := (FiniteOrderPointsDense₄ → FX ∧ EigenvaluesFromTraces) ∧ (FiniteOrderPointsDense₄ → EigenvaluesFromTraces → ModulesNearTrivialCharacter) ∧ (FiniteOrderPointsDense₄ → FX → EigenvaluesFromTraces → N5) ∧ (FiniteOrderPointsDense₄ → FX → ModulesNearTrivialCharacter → L6 ∧ L7) ∧ (L7 → L8) ∧ (A1 → A3) ∧ (TwoPlacesAreSmall → A1 → A5) ∧
  (A1 → A2 → A3 → A4 → A5 → GlobalCohomologyTriviality → N5 → L6 → L8 → FiniteOrderOnDecompositionGroups ∧ InnerOfTrivialModP) ∧ (A4 → InnerOfTrivialModP → FinitelyManyOuterAutomorphisms)
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
