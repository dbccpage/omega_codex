import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.PowerSeriesStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.PlacesStatements

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open MulAction Multiplicative ProPGrothendieck.RestrictedRamification Module Filter Matrix Topology
section
variable {p : ℕ} [Fact p.Prime] {G Y : Type} [Group G] [TopologicalSpace G] [Fintype Y] [DecidableEq Y] {n : ℕ}
def IsGroupAlgebraToSeries (ι : IwasawaAlgebra₂ p (n + 1) →+* MvPowerSeriesOverPadicSeries p n) : Prop := (∀ c, ι (.C c) = algebraMap ℚ_[p] _ c) ∧ ∀ v, ι (bn v) = th (fun i => (v i.succ : ℚ_[p])) (v 0)
variable (α : G → Fin (n + 1) → ℤ_[p]) (D : Subgroup G)
def UniversalCharacterSeries (u : G) : MvPowerSeriesOverPadicSeries p n := th (fun i => (α u i.succ : ℚ_[p])) (α u 0)
def SeriesValuedCocycles : Set (G → MvPowerSeriesOverPadicSeries p n) := {c | (∀ k m, ContinuousOn (fun u => PowerSeries.coeff k (MvPowerSeries.coeff m (c u))) D) ∧ ∀ u ∈ D, ∀ v ∈ D, c (u * v) = c u + UniversalCharacterSeries α u * c v}
def CocyclesFreeOnValues (g : Y → G) : Prop := ∃ Φ : Y → G → MvPowerSeriesOverPadicSeries p n, (∀ y, g y ∈ D ∧ Φ y ∈ SeriesValuedCocycles α D ∧ ∀ x, Φ y (g x) = if x = y then 1 else 0) ∧ ∀ c ∈ SeriesValuedCocycles α D, ∀ u ∈ D, c u = ∑ y, Φ y u * c (g y)
variable (f : IwasawaAlgebra₂ p (n + 1))
def P1 : Prop := ∃ k, ∀ e : D → IwasawaAlgebra₂ p (n + 1), IsUniversalCharacterCocycle (α ∘ (↑)) e → ∃ c, IsUniversalCharacterCocycle α c ∧ ∀ u : D, c u = f ^ k * e u
def P2 (T : Set (Subgroup G)) : Prop := ∃ k, ∀ (N : Type) [AddCommGroup N] [Module (IwasawaAlgebra₂ p (n + 1)) N] [Module.Finite (IwasawaAlgebra₂ p (n + 1)) N] (c : G → N), IsUniversalCharacterCocycle α c →
  (∀ E ∈ T, ∃ b, ∀ u ∈ E, c u = (bn (α u) - 1) • b) → ∃ b, ∀ u, f ^ k • c u = (bn (α u) - 1) • b
end
def IwasawaAlgebraEmbedsInSeries : Prop := ForallOddPrimesAndRanks fun p _ n => ∃ ι : IwasawaAlgebra₂ p (n + 1) →+* MvPowerSeriesOverPadicSeries p n, IsGroupAlgebraToSeries ι ∧ Function.Injective ι ∧ (∀ f, ι f ∈ SubspaceMeasureRing ⊤ ∧ ∀ k, f.coeff (.single 0 k) ≠ 0 → (MvPowerSeries.constantCoeff (ι f)).order ≤ k) ∧
  (∀ k m j, ∀ᶠ N in atTop, ∀ f ∈ IsLocalRing.maximalIdeal (IwasawaAlgebra₂ p (n + 1)) ^ N, ‖PowerSeries.coeff k (MvPowerSeries.coeff m (ι f))‖ ≤ (p : ℝ) ^ (-j : ℤ)) ∧ ∀ γ : GL (Fin n) ℤ_[p],
  ∃ s : IwasawaAlgebra₂ p (n + 1) ≃+* IwasawaAlgebra₂ p (n + 1), (∀ v, s (bn v) = bn (Fin.cons (v 0) (γ.1 *ᵥ Fin.tail v))) ∧ ∀ f, ι (s f) = ls (γ.1.map (↑)) (ι f)
def PadicLogarithmsStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [AddCommGroup E] [Module ℚ_[p] E] [Module ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E] (L : Submodule ℤ_[p] E) (g : End ℚ_[p] E), L.FG → Submodule.span ℚ_[p] (L : Set E) = ⊤ →
  g '' L = L → ∃ ν : End ℚ_[p] E, ∀ v, (ν v = 0 → ∃ N > 0, (g ^ N) v = v) ∧ ∀ l : Dual ℚ_[p] E, Tendsto (fun N : ℕ => l ((g ^ N.factorial) v - v) / N.factorial) atTop (𝓝 (l (ν v)))
def FT : Prop := ∀ (R K M : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K] [AddCommGroup M] [Module R M] [Module.Finite R M] (π : R →+* PowerSeries K) (t l : ℕ), t ≤ finrank R M →
  (∀ k (I : Ideal (PowerSeries K)), I = Ideal.span {.X ^ k} → finrank K (M →ₛₗ[(Ideal.Quotient.mk I).comp π] (PowerSeries K ⧸ I)) ≤ t * k + l) → ∃ f, (π f).order ≤ l ∧
  ∃ (a : M →ₗ[R] (Fin t → R)) (b : (Fin t → R) →ₗ[R] M), b ∘ₗ a = f • LinearMap.id ∧ a ∘ₗ b = f • LinearMap.id
def FiniteIwasawaModuleStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (IwasawaAlgebra₂ p 1) M] [Module.Finite (IwasawaAlgebra₂ p 1) M] [Module ℤ_[p] M] [IsScalarTower ℤ_[p] (IwasawaAlgebra₂ p 1) M], ∃ l, ∀ j k (A : Submodule ℚ_[p] (M →ₗ[ℤ_[p]] ℚ_[p])),
  (∀ z ∈ A, ∀ x, z ((bn (r := 1) (fun _ => (p : ℤ_[p]) ^ j) - 1) ^ k • x) = 0) → Module.rank ℚ_[p] A ≤ (finrank (IwasawaAlgebra₂ p 1) M * p ^ j * k + l : ℕ)
def ForAllPadicTorusMaps (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] (n : ℕ), (G → Fin (n + 1) → ℤ_[p]) → Prop) : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ n (α : G →ₜ* Multiplicative (Fin (n + 1) → ℤ_[p])), T p G n (toAdd ∘ α)
def FreeAtTrivialCharacter : Prop := ForAllPadicTorusMaps fun p _ G _ _ n α => ∀ (D : Subgroup G) (χ : D →* ℤ_[p]ˣ) h, IsClosed (D : Set G) → L1 χ h → ∃ (g : Fin (h + 1) → D) (f : IwasawaAlgebra₂ p (n + 1)), CocyclesFreeOnValues α D (fun y => g y) ∧ MvPowerSeries.constantCoeff f ≠ 0 ∧
  (∀ y, ∃ e : D → IwasawaAlgebra₂ p (n + 1), IsUniversalCharacterCocycle (α ∘ (↑)) e ∧ ∀ x, e (g x) = if x = y then f else 0) ∧ ∀ (N : Type) [AddCommGroup N] [Module (IwasawaAlgebra₂ p (n + 1)) N] [Module.Finite (IwasawaAlgebra₂ p (n + 1)) N] (c : D → N), IsUniversalCharacterCocycle (α ∘ (↑)) c → c ∘ g = 0 → f • c = 0
open Classical in
def CocycleConnection : Prop := ForAllPadicTorusMaps fun p _ G _ _ n α => ∀ (I Y : Type) [Fintype Y] (pl : Y → I) (D : I → Subgroup G) (g : Y → G) (σ : G ≃ₜ* G) (h : I → G) (γ : GL (Fin n) ℤ_[p]) (Z : Set (Y → MvPowerSeriesOverPadicSeries p n)),
  (∀ u, α (σ u) = Fin.cons (α u 0) (γ.1 *ᵥ Fin.tail (α u))) → (∀ i, IsClosed (D i : Set G) ∧ CocyclesFreeOnValues α (D i) (fun y : pl ⁻¹' {i} => g y) ∧ ∀ u, (h i)⁻¹ * σ u * h i ∈ D i ↔ u ∈ D i) →
  Z = {z | (∃ c ∈ SeriesValuedCocycles α ⊤, (∀ u, c u ∈ SubspaceMeasureRing ⊤) ∧ z = c ∘ g) ∨ ∃ i, z = fun y => if pl y = i then UniversalCharacterSeries α (g y) - 1 else 0} → ∃ (ν : Matrix (Fin n) (Fin n) ℚ_[p]) (B : Matrix Y Y (MvPowerSeriesOverPadicSeries p n)) (c : I → ℚ_[p]) (v : I → Fin n → ℚ_[p]),
    (∀ u, ν *ᵥ u = 0 → ∃ N > 0, (γ ^ N).1.map (↑) *ᵥ u = u) ∧ (∀ x y, (pl x ≠ pl y → B x y = 0) ∧ ∀ b, (∀ u ∈ D (pl x), dS b (UniversalCharacterSeries α u) = 0) → dS b (B x y) = 0) ∧
    ∀ N : (Y → MvPowerSeriesOverPadicSeries p n) → Y → MvPowerSeriesOverPadicSeries p n, (∀ z y, N z y = ∑ j, .X j * dS (ν j) (z y) + (B *ᵥ z) y) → N (fun y => UniversalCharacterSeries α (g y) - 1) = 0 ∧ ∀ z ∈ Z, (fun y => am (N z y + (c (pl y) • ss + lf (v (pl y))) * z y)) ∈ LL Z
def UniformBoundForLayers : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (X : Type) [MulAction G X] (χ : G →* ℤ_[p]ˣ) (t : Finset X) (S : Set X), Continuous χ → S = ⋃ x ∈ t, orbit G x → G1 χ → G2 χ S →
  (∀ x ∈ S, IsClosed (stabilizer G x : Set G) ∧ Lo (χ.comp (stabilizer G x).subtype) ∧ (S \ orbit G x).Nonempty) → ∀ x ∈ S, ∃ l, ∀ H ≥ χ.ker, IsOpen (H : Set G) → ∀ n (α : H →ₜ* Multiplicative (Fin (n + 1) → ℤ_[p])),
  (∀ u, (α u).toAdd 0 = 0 ↔ χ u = 1) → ∃ f : IwasawaAlgebra₂ p (n + 1), (∃ k ≤ l, f.coeff (.single 0 k) ≠ 0) ∧ P1 (toAdd ∘ α) (stabilizer H x) f ∧ P2 (toAdd ∘ α) f (stabilizer H '' (S \ orbit G x))
def OfM : Prop := (K1 → FiniteOrderPointsDense₄ → IwasawaAlgebraEmbedsInSeries) ∧ (K1 → FiniteOrderPointsDense₄ → FX → IwasawaAlgebraEmbedsInSeries → FT → FreeAtTrivialCharacter) ∧ (K1 → PadicLogarithmsStatement → CocycleConnection) ∧ (FiniteOrderPointsDense₄ → FX → FT → FiniteIwasawaModuleStatement → UniformBoundForLayers) ∧ (K1 → FiniteOrderPointsDense₄ → FX → IwasawaAlgebraEmbedsInSeries → FreeAtTrivialCharacter → CocycleConnection → UniformBoundForLayers → SubspaceFamilyCoreStatement → GlobalCohomologyTriviality)
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
