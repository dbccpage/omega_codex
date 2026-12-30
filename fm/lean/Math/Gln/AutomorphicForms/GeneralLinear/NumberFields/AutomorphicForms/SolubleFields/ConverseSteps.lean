import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ConverseData
import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.InfinitesimalCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart01
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.HighlyRamifiedCharacters.Statement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)
variable (k : Type) [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k]

structure Setting where
  A : UniformInfinitePlaces k ℂ (InfinitePlace k)
  usual : ComplexPlaces.ArU A
  μ : Measure ℂ
  dual : IsSelfDualMeasure μ
  Φ : Form k → InfinitePlace k → Multiset CharacterEntry
  lists : ComplexPlaceParameterProperties A μ Φ
  u : Pl k
  δ : (u.adicCompletion k)ˣ
  ϖ : (u.adicCompletion k)ˣ
  level : HasAddCharConductorMaximalIdeal u δ
  unif : Unif u ϖ
  unr : ‖δ.val‖ * ‖ϖ.val‖ = 1
def St_setting : Prop := Nonempty (Setting k)
variable {k} {r : ℕ}
def PartialEulerProduct₂ (S : Finset (Pl k)) (γ : Sys k) (s : ℂ) : ℂ := ∏' v : {v // v ∉ S}, (eulerFactorPolynomial (γ v) (qs v.1 s))⁻¹
def pair (b τ : Sys k) : Sys k := fun v => ten (b v) (τ v)
namespace Setting
variable (E : Setting k)
def Typed (F : G k r → ℂ) : Prop := Eqv E.u E.δ E.ϖ F ∧ ∀ x g, glInfiniteComponent x = 1 → gv E.u x = 1 → (∀ v, gv v x ∈ KO v r) → F (g * x) = F g
def Test (f : Form k) (τ : Sys k) : Prop := IsPositiveScalarInvariant f.φ ∧ E.Typed (fun g => conj (f.φ g)) ∧ Par f {E.u} τ
structure Level (X : Subgroup (G k r)) (ξ : G k r → ℂ) : Prop where
  mem : ∀ x, x ∈ X ↔ glInfiniteComponent x = 1 ∧ (∃ t, InJ E.u E.δ t (gv E.u x)) ∧ ∀ v ≠ E.u, gv v x ∈ KO v r
  cpt : IsCompact (X : Set (G k r))
  near : ∃ M, IsModulus₂ {E.u} M ∧ ‖pv E.u M.val‖ < 1 ∧ ∀ y, Near Set.univ 0 M y → y ∈ X ∧ ξ y = 1
  val : ∀ x t, InJ E.u E.δ t (gv E.u x) → ξ x = chi E.u E.δ E.ϖ t (gv E.u x)
  mul : ∀ x ∈ X, ‖ξ x‖ = 1 ∧ lnd x = 0 ∧ ∀ y ∈ X, ξ (x * y) = ξ x * ξ y
  typed : ∀ F, E.Typed F ↔ Ety X ξ F
end Setting
def St_type (E : Setting k) (r : ℕ) : Prop := 2 ≤ r → ∃ (X : Subgroup (G k r)) (ξ : _), E.Level X ξ
def St_scalar (E : Setting k) : Prop := ∀ (f : Form k) τ (z : (Ad k)ˣ) (c : ℚ) (t : ℝ), 2 ≤ f.n → E.Test f τ → pinf z.val = algebraMap ℝ _ t →
  (∀ v, ‖pv v z.val‖ = ‖(c : v.adicCompletion k)‖) → ∀ g, f.φ (blockScalarDiagonal f.n z * g) = f.φ g

structure Data (E : Setting k) (r : ℕ) where
  two : 2 ≤ r
  c : ℕ
  S : Finset (Pl k)
  above : DeepCharacters.IsPlacesOverModulus c S
  mem : E.u ∈ S
  unr : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S
  b : Sys k
  circ : ∀ v ∉ S, (b v).card = r + 1 ∧ ∀ z ∈ b v, ‖z‖ = 1
  β : InfinitePlace k → List CharacterEntry
  len : ∀ w, (β w).length = r + 1
namespace Data
variable {E : Setting k} (D : Data E r)
def Y (f : Form k) : Multiset CharacterEntry := ∑ w, entrySums (D.β w) (E.Φ f w)
def dual (τ : Sys k) (s : ℂ) : ℂ := (D.c : ℂ) ^ (r * Module.finrank ℚ k * (s - 1 / 2)) * PartialEulerProduct₂ D.S (SatakeSystemBackground.cj (pair D.b τ)) s
def Steady : Prop := ∃ C ≠ (0 : ℂ), ∀ f τ, f.n = r → E.Test f τ → ∃ Λ, IsEntireFiniteOrderInStrips Λ ∧ FarRight fun s =>
  Λ s * GaussianGammaProductLeft ℂ (D.Y f) s = PartialEulerProduct₂ D.S (pair D.b τ) s ∧ Λ (1 - s) * GaussianGammaProductRight ℂ (D.Y f) (1 - s) = C * D.dual τ s
def W (sh : G k (r + 1) → ℂ) (f : InfinitePlace k → GL (Fin (r + 1)) ℂ → ℂ) (g : G k (r + 1)) : ℂ := (∏ w, Wf E.μ 1 (D.β w) (f w) (gA E.A w g)) * sh g
def family : Set (G k (r + 1) → ℂ) := {W | ∃ sh f, IsSphericalWhittakerOff 1 D.S D.b sh ∧ (∀ w, f w ∈ NormalisedPrincipalSeries (D.β w)) ∧ W = D.W sh f}
structure Weights (a a' : G k r → ℂ) : Prop where
  wt : IsWhittakerTypeWeight D.S 1 a ∧ IsWhittakerTypeWeight D.S (-1) a'
  one : a 1 = 1
  typed : E.Typed a ∧ E.Typed (a' ∘ transposeInverse₃)
  supp : ∀ h, a h ≠ 0 → ∃ y, Uni y ∧ (∃ t, InJ E.u E.δ t (gv E.u (y * h))) ∧ ∀ v ∈ D.S, v ≠ E.u → gv v (y * h) ∈ KO v r
  eq : ∃ z : (Ad k)ˣ, (∀ v ∈ D.S, pv v z.val = D.c) ∧ ∀ h, a' h = a (wl r * transposeInverse₃ h * blockScalarDiagonal r z⁻¹)
end Data
def Factored (E : Setting k) (h : 0 < r) (v : G k r → ℂ) (τ : Sys k) (κ : G k r → ℂ) (W' : InfinitePlace k → GL (Fin r) ℂ → ℂ) : Prop :=
  ∃ hv : IsCuspForm v, E.Test ⟨r, h, v, hv⟩ τ ∧ WhittakerFactorsAtInfinity E.A (-1) v κ W' ∧
    ∀ w, ∃ L : List CharacterEntry, (L : Multiset CharacterEntry) = E.Φ ⟨r, h, v, hv⟩ w ∧ ∃ F ∈ NormalisedPrincipalSeries L, W' w = Wf E.μ (-1) L F
def translates {n : ℕ} (W : G k n → ℂ) : Set (G k n → ℂ) := Set.range fun y g => W (g * y)

variable {E : Setting k} (D : Data E r)
def St_spherical : Prop := ∃ sh : G k (r + 1) → ℂ, IsSphericalWhittakerOff 1 D.S D.b sh
def St_gauge : Prop := ∀ W ∈ D.family, (∀ x, (fun g => W (g * jE x)) ∈ D.family) ∧ (∀ z, ∃ e : ℂ, ∀ g, W (blockScalarDiagonal (r + 1) z * g) = e * W g) ∧
  (∃ e : ℕ, ∀ (z : (EE k)ˣ) g, ‖W (jE (blockScalarDiagonal (r + 1) z) * g)‖ ≤ (‖z.val‖ + ‖z.inv‖) ^ e * ‖W g‖) ∧ (∀ W' ∈ translates W, IsDominatedByGauge D.S W' ∧ ConverseTheoremPreliminaries.Fam D.S 1 W') ∧
  ∀ a a', IsWhittakerTypeWeight D.S 1 a → IsWhittakerTypeWeight D.S (-1) a' → IsGaugeDominated (rs W a) ∧ IsUnipotentEquivariant₃ 1 (rs W a) ∧ IsGaugeDominated (rs (du W) a') ∧ IsUnipotentEquivariant₃ (-1) (rs (du W) a')
def St_weight : Prop := ∃ a a', D.Weights a a'
def St_cell (E : Setting k) (r : ℕ) : Prop := ∀ (ν : Measure (GL (Fin r) ℂ)) (X : Subgroup (G k r)) (x : G k r) M, NuK ν → IsCompact (X : Set (G k r)) → (∀ y ∈ X, glInfiniteComponent y = 1) →
  IsModulus₂ Set.univ M → (∀ y, Near Set.univ 0 M y → y ∈ X) → glInfiniteComponent x = 1 → ∃ e > (0 : ℝ), ∀ (F : G k r → ℂ) (B : ℂ) (Ψ : InfinitePlace k → GL (Fin r) ℂ → ℂ), Measurable F → IsInvariantUnipotentTrivialColumns 0 F →
    (∀ h, F h ≠ 0 → ∃ y g, ∃ κ ∈ X, Uni y ∧ h = y * jE g * x * κ) → (∀ g, ∀ κ ∈ X, F (jE g * x * κ) = B * ∏ w, Ψ w (E.A.gI w g)) →
    (∀ w, Measurable (Ψ w) ∧ INi E.μ ν (Ψ w)) → ∫ h, F h ∂qm k r 0 = e * B * ∏ w, UnipotentQuotientIntegral₄ E.μ ν (Ψ w)
def St_zeta : Prop := ∀ a a' ν h, D.Weights a a' → NuK ν → ∃ e > (0 : ℝ), ∃ e' > (0 : ℝ), ∀ sh f v τ κ W', IsSphericalWhittakerOff 1 D.S D.b sh → (∀ w, f w ∈ NormalisedPrincipalSeries (D.β w)) → Factored E h v τ κ W' → FarRight fun s =>
  zt (-1) (rs (D.W sh f) a) v (s - 1 / 2) = e * κ 1 * PartialEulerProduct₂ D.S (pair D.b τ) s * ∏ w, ze E.μ ν r.le_succ (Wf E.μ 1 (D.β w) (f w)) (W' w) s ∧
  zt 1 (rs (du (D.W sh f)) a') (v ∘ transposeInverse₃) (s - 1 / 2) = e' * κ 1 * D.dual τ s * ∏ w, zd E.μ ν (Wf E.μ 1 (D.β w) (f w)) (W' w) (1 - s)
def St_entire : Prop := D.Steady → ∀ a a' h, D.Weights a a' → ∃ C : ℂ, ∀ W ∈ D.family, ∀ v τ κ W', Factored E h v τ κ W' →
  ∃ Z, IsEntireFiniteOrderInStrips Z ∧ FarRight fun s => zt (-1) (rs W a) v s = Z s ∧ zt 1 (rs (du W) (C • a')) (v ∘ transposeInverse₃) s = Z (-s)
def St_span (E : Setting k) (r : ℕ) : Prop := ∀ (h : 0 < r) (F : G k r → ℂ), 2 ≤ r → Continuous F → IsCuspidalFunction₂ F → IntegrableOnDetBands F → E.Typed F →
  (∀ v τ κ W' x y, Factored E h v τ κ W' → bd (fun g => F g * v g) x y = 0) → F = 0
def Equal (a a' : G k r → ℂ) : Prop := IsWhittakerTypeWeight D.S 1 a ∧ IsWhittakerTypeWeight D.S (-1) a' ∧ ∀ W ∈ D.family, DD W a a' = 0
def St_equal : Prop := D.Steady → ∃ a a', Equal D a a' ∧ a 1 = 1 ∧ E.Typed a
def WeightedGluing : Prop := ∀ a a', Equal D a a' → ∀ W ∈ D.family, Continuous (uw a W) ∧ (∃ M, IsModulus₂ D.S M ∧ (∀ v ∈ D.S, ‖pv v M.val‖ < 1) ∧ GluingInvariances D.S M (uw a W) (ub a' W)) ∧
  ∀ v ∉ D.S, ∃ l : ℂ, ∀ ϖ, Unif v ϖ → ∀ g, hecke v (blockScalarDiagonal 1 ϖ) (uw a W) g = l * uw a W g
def St_invariant : Prop := ∀ a a', Equal D a a' → E.Typed a → ∀ W ∈ D.family, Aut D.S a (translates W)
def St_converse : Prop := D.Steady → LanglandsGroupStatements.IsWeaklyAutomorphic D.b

end GeneralLinearForms.OneLevel
