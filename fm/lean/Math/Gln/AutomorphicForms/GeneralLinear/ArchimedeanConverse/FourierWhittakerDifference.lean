import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EntireContinuation
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckePolynomials
import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.SatakeHeights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def eH (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (i : ℕ) (F : G k m → ℂ) (h : G k m) : ℂ := ((√(q u) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ * hecke u (blockScalarDiagonal i ϖ)⁻¹ F h
def oH (u u' : Pl k) (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) (F : G k m → ℂ) : G k m → ℂ :=
  peL (L2 m) (Sum.elim (fun i : Fin m => eH u ϖ (i.val + 1)) fun i : Fin m => eH u' ϖ' (i.val + 1)) P F
def DD (W : G k (m + 1) → ℂ) (a₁ b₁ : G k m → ℂ) (h : G k m) : ℂ := sumOverUnipotentCosets (rs W a₁) h - sumOverUnipotentCosets (rs (du W) b₁) (transposeInverse₃ h)
def HasTypeOnDetOne (v : Pl k) (δ ϖ : (v.adicCompletion k)ˣ) (D : G k m → ℂ) : Prop := ∀ u x g, InJ v δ u x → x.val.det = 1 → D (g * finitePlaceEmbedding v x) = chi v δ ϖ u x * D g
structure Two (S : Finset (Pl k)) (u u' : Pl k) (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ) (p f f' : ℕ) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) (d : ℕ) : Prop where
  off : u ∉ S ∧ u' ∉ S ∧ u ≠ u'
  unif : Unif u ϖ ∧ Unif u' ϖ'
  q : p.Prime ∧ 0 < f ∧ 0 < f' ∧ RamanujanSelberg.q u = (p : ℝ) ^ f ∧ RamanujanSelberg.q u' = (p : ℝ) ^ f'
  ne : P ≠ 0
  hom : MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun i : Fin m => (i.val + 1) * f) fun i : Fin m => (i.val + 1) * f') P d
  van : ∀ (β β' : Fin m → ℂ) (t : ℂ), (∃ i j, i ≠ j ∧ β i = t ^ f * β j) → (∃ i j, i ≠ j ∧ β' i = t ^ f' * β' j) →
    MvPolynomial.eval (Sum.elim (fun i : Fin m => (Finset.univ.val.map β).esymm (i.val + 1)) fun i : Fin m => (Finset.univ.val.map β').esymm (i.val + 1)) P = 0

def HeckePolynomialKillsBandIntegrals : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) S u u' ϖ ϖ' p f f' P d (D v : G k m → ℂ) (β β' : Multiset ℂ), 0 < m → Two (m := m) S u u' ϖ ϖ' p f f' P d → Continuous D → IsInvariantRationalUnipotentFromRow m D → IntegrableOnDetBands D →
  (∀ x ∈ KO u m, ∀ g, D (g * finitePlaceEmbedding u x) = D g) → (∀ x ∈ KO u' m, ∀ g, D (g * finitePlaceEmbedding u' x) = D g) → Continuous v → (∃ C, ∀ h, ‖v h‖ ≤ C) → IsInvariantRationalUnipotentFromRow m v → Sat u v β → Sat u' v β' → (0 : ℂ) ∉ β → (0 : ℂ) ∉ β' →
  Continuous (oH u u' ϖ ϖ' P D) ∧ IsInvariantRationalUnipotentFromRow m (oH u u' ϖ ϖ' P D) ∧ IntegrableOnDetBands (oH u u' ϖ ϖ' P D) ∧ ∀ a b : ℝ, bd (fun h => oH u u' ϖ ϖ' P D h * v h) a b =
    (√(p : ℝ) ^ d : ℂ)⁻¹ * MvPolynomial.eval (Sum.elim (fun i : Fin m => β.esymm (i.val + 1)) fun i : Fin m => β'.esymm (i.val + 1)) P * bd (fun h => D h * v h) (a + d * Real.log p) (b + d * Real.log p)
def HeckePolynomialVanishesAtSatake : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) S u u' ϖ ϖ' p f f' P d (g : Form k) (b : Sys k), Two (m := m) S u u' ϖ ϖ' p f f' P d → ProductsExactOff S → g.n = m → Par g S b → ¬ g.IsTemperedAtAlmostAllPlaces →
  MvPolynomial.eval (Sum.elim (fun i : Fin m => (b u).esymm (i.val + 1)) fun i : Fin m => (b u').esymm (i.val + 1)) P = 0
def CuspidalOfLocalType : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (v : Pl k) δ ϖ (D : G k m → ℂ), HasAddCharConductorMaximalIdeal v δ → Unif v ϖ → Continuous D → IsInvariantRationalUnipotentFromRow m D → HasTypeOnDetOne v δ ϖ D → IsCuspidalFunction₂ D
def FourierWhittakerDifferenceProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (W : G k (m + 1) → ℂ) a₁ b₁ u₀ δ ϖ₀, 2 ≤ m → IsGaugeDominated (rs W a₁) → IsUnipotentEquivariant₃ 1 (rs W a₁) → IsGaugeDominated (rs (du W) b₁) → IsUnipotentEquivariant₃ (-1) (rs (du W) b₁) →
  Fam S 1 W → (∀ u ∉ S, ∀ x ∈ KO u (m + 1), ∀ g, W (g * finitePlaceEmbedding u x) = W g) → IsWhittakerTypeWeight S 1 a₁ → IsWhittakerTypeWeight S (-1) b₁ → u₀ ∈ S → HasAddCharConductorMaximalIdeal u₀ δ → Unif u₀ ϖ₀ → HasTypeOnDetOne u₀ δ ϖ₀ a₁ → HasTypeOnDetOne u₀ δ ϖ₀ (b₁ ∘ transposeInverse₃) →
  Continuous (DD W a₁ b₁) ∧ IsCuspidalFunction₂ (DD W a₁ b₁) ∧ IntegrableOnDetBands (DD W a₁ b₁) ∧ (∀ u ∉ S, ∀ x ∈ KO u m, ∀ g, DD W a₁ b₁ (g * finitePlaceEmbedding u x) = DD W a₁ b₁ g) ∧ ∃ M₀, IsModulus₂ S M₀ ∧ Lev Set.univ M₀ (DD W a₁ b₁)
def HeckePolynomialAnnihilatesDifference : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (h0 : 0 < m) (S : Finset (Pl k)) (W : G k (m + 1) → ℂ) a₁ b₁ u₀ δ ϖ₀ u u' ϖ ϖ' p f f' P d, 2 ≤ m → ProductsExactOff S →
  Two (m := m) S u u' ϖ ϖ' p f f' P d → IsGaugeDominated (rs W a₁) → IsUnipotentEquivariant₃ 1 (rs W a₁) → IsGaugeDominated (rs (du W) b₁) → IsUnipotentEquivariant₃ (-1) (rs (du W) b₁) → Fam S 1 W → (∀ u ∉ S, ∀ x ∈ KO u (m + 1), ∀ g, W (g * finitePlaceEmbedding u x) = W g) → IsWhittakerTypeWeight S 1 a₁ → IsWhittakerTypeWeight S (-1) b₁ →
  u₀ ∈ S → HasAddCharConductorMaximalIdeal u₀ δ → Unif u₀ ϖ₀ → HasTypeOnDetOne u₀ δ ϖ₀ a₁ → HasTypeOnDetOne u₀ δ ϖ₀ (b₁ ∘ transposeInverse₃) →
  (∀ φ hφ M (𝒰 : Submodule ℂ (AdelicBoundedContinuous k m)) L (b : Sys k) κ', (⟨m, h0, φ, hφ⟩ : Form k).IsTemperedAtAlmostAllPlaces → IsClosedInvariantFormSpace ⟨m, h0, φ, hφ⟩ M 𝒰 → (∀ v ∈ 𝒰, ∀ u ∉ S, Sat u v (b u)) → IsArchimedeanParameterList volume A ⟨m, h0, φ, hφ⟩ L → HasPrincipalSeriesWhittakerModel volume A (-1) L 𝒰 → MdK A L 𝒰 κ' →
    ∀ v ∈ 𝒰, ∀ F, WhittakerFactorisation₂ A L v κ' F → ∃ (E : ℂ → ℂ) (σ : ℝ), IsEntireFiniteOrderInStrips E ∧ ∀ s : ℂ, σ < s.re → zt (-1) (rs W a₁) v s = E s ∧ zt 1 (rs (du W) b₁) (v ∘ transposeInverse₃) s = E (-s)) →
  ∀ h, oH u u' ϖ ϖ' P (DD W a₁ b₁) h = 0

end GeneralLinearForms.ArchimedeanConverse
