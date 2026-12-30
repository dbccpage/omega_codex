import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckeSeriesDefs
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AlgebraicAnalyticLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def Itv {k : Type} [Field k] [NumberField k] {m : ℕ} {u : Pl k} (x : GL (Fin m) (u.adicCompletion k)) : Prop := ∀ a b, ‖x.val a b‖ ≤ 1

def HeckeSumsFiniteRepresentatives : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (u : Pl k) ϖ (i : ℕ), Unif u ϖ → i ≤ m → ∃ s s' : Finset (GL (Fin m) (u.adicCompletion k)),
  (∀ x ∈ s, Itv x⁻¹ ∧ ‖x.val.det‖ = q u ^ i) ∧ (∀ x ∈ s', Itv x ∧ ‖x.val.det‖ = (q u ^ i)⁻¹) ∧ ∀ F : G k (m + 1) → ℂ, IsSmallerCompactInvariant u F →
    IsSmallerCompactInvariant u (ep u ϖ i F) ∧ IsSmallerCompactInvariant u (ep' u ϖ i F) ∧ ∀ g, hecke u (blockScalarDiagonal i ϖ)⁻¹ (fun h : G k m => F (g * uh h)) 1 = ∑ x ∈ s, F (g * uh (finitePlaceEmbedding u x)) ∧
      hecke u (blockScalarDiagonal i ϖ) (fun h : G k m => F (g * uh h)) 1 = ∑ x ∈ s', F (g * uh (finitePlaceEmbedding u x))
def St_hpR : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (u : Pl k) ϖ, Unif u ϖ → ∃ C : ℝ, ∀ j : ℕ, ∃ μ μ' : GL (Fin m) (u.adicCompletion k) →₀ ℂ,
  (∀ x ∈ μ.support, Itv x⁻¹ ∧ ‖x.val.det‖ = q u ^ j) ∧ (∀ x ∈ μ'.support, Itv x ∧ ‖x.val.det‖ = (q u ^ j)⁻¹) ∧
  (μ.sum fun _ c => ‖c‖) ≤ C ^ j ∧ (μ'.sum fun _ c => ‖c‖) ≤ C ^ j ∧ ∀ F : G k (m + 1) → ℂ, IsSmallerCompactInvariant u F →
    IsSmallerCompactInvariant u (hp (ep u ϖ) m j F) ∧ IsSmallerCompactInvariant u (hp (ep' u ϖ) m j F) ∧ ∀ g, hp (ep u ϖ) m j F g = (μ.sum fun x c => c * F (g * uh (finitePlaceEmbedding u x))) ∧
      hp (ep' u ϖ) m j F g = μ'.sum fun x c => c * F (g * uh (finitePlaceEmbedding u x))
def St_inv : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (X : Dat k m), X.Bas → (∀ γ g, X.A (rat γ * g) = X.A g ∧ X.B (rat γ * g) = X.B g) ∧ ∀ g κ, Near X.S 0 X.M κ →
  (HasLastRowZeroOffDiagonal (gv X.v κ) → X.A (g * κ) = X.A g) ∧ ((∀ i : Fin m, (gv X.v κ).val i.castSucc (Fin.last m) = 0) → X.B (g * κ) = X.B g)
def St_Bcv : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (X : Dat k m), X.Bas → X.Dec → ContinuousOn X.B (SmallerGroupLocus X.S) ∧
  ∀ g₀, Ofs X.S g₀ → ∀ (ν : ℕ) (b : ℝ), ∃ (C : ℝ) (r : ℕ), ∀ (y : GL (Fin (m + 1)) (EE k)) (h : G k m), lnd h ≤ b →
    ‖X.B (uh h * (jE y * g₀))‖ ≤ C * nm y ^ r * Real.exp (ν * lnd h)
def St_Acv : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (X : Dat k m), X.Bas → X.Van → ∀ g ∈ CentreMirabolicLocus X.S, ∀ a : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ (h : G k m) (x : Fin m → Ad k), a ≤ lnd h →
  hp (ep X.v X.ϖ) m j X.Φ (uh h * (col m x * g)) = 0
def HeckeSumPairingEigenvalue : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (u : Pl k) ϖ (i : ℕ) (F φ : G k m → ℂ) (β : Multiset ℂ), 0 < m → Unif u ϖ → i ≤ m →
  Continuous F → Continuous φ → IsInvariantRationalUnipotentFromRow m F → IsInvariantRationalUnipotentFromRow m φ → (∀ a b : ℝ, ∃ C, ∀ h, lnd h ∈ Set.Icc a b → ‖F h‖ ≤ C) → (∃ C, ∀ h, ‖φ h‖ ≤ C) →
  (∀ x ∈ KO u m, ∀ g, F (g * finitePlaceEmbedding u x) = F g) → Sat u φ β → (0 : ℂ) ∉ β → ∀ a b : ℝ,
  bd (fun h => hecke u (blockScalarDiagonal i ϖ)⁻¹ F h * φ h) a b = √(q u) ^ (i * (m - i)) * β.esymm i * bd (fun h => F h * φ h) (a + i * Real.log (q u)) (b + i * Real.log (q u)) ∧
  bd (fun h => hecke u (blockScalarDiagonal i ϖ) F h * φ h) a b =
    √(q u) ^ (i * (m - i)) * (β.map (·⁻¹)).esymm i * bd (fun h => F h * φ h) (a - i * Real.log (q u)) (b - i * Real.log (q u))
def SphericalFormNonzeroSatake : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (u : Pl k) (f : Form k) φ, InCuspidalClass f φ → (∀ x ∈ KO u f.n, ∀ g, φ (g * finitePlaceEmbedding u x) = φ g) →
  ∃ β, Sat u φ β ∧ (0 : ℂ) ∉ β
def SphericalBandIntegrablePairing : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (h0 : 0 < m) (T : Finset (Pl k)) (D : G k m → ℂ) (a b : ℝ), Continuous D → IsInvariantRationalUnipotentFromRow m D → IntegrableOnDetBands D →
  (∀ u ∈ T, ∀ x ∈ KO u m, ∀ g, D (g * finitePlaceEmbedding u x) = D g) → (∀ φ hφ (β : Sys k), Pure ⟨m, h0, φ, hφ⟩ → (∀ u ∈ T, Sat u φ (β u) ∧ (0 : ℂ) ∉ β u) → bd (fun h => D h * φ h) a b = 0) →
  ∀ φ hφ, Pure ⟨m, h0, φ, hφ⟩ → bd (fun h => D h * φ h) a b = 0
def SeriesDifferenceProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (X : Dat k m) (T : Finset (Pl k)) u₀ δ ϖ₀, X.Bas → X.Dec → X.Van → X.HasTypeAtAuxiliaryPlace u₀ δ ϖ₀ → T ⊆ X.S → (∀ u ∈ T, IsSmallerCompactInvariant u X.Φ) → ∀ g ∈ Y1 X.S,
  Continuous (fun h => X.A (uh h * g) - X.B (uh h * g)) ∧ IsInvariantRationalUnipotentFromRow m (fun h => X.A (uh h * g) - X.B (uh h * g)) ∧
  (∀ a b : ℝ, ∃ C, ∀ h, lnd h ∈ Set.Icc a b → ‖X.A (uh h * g) - X.B (uh h * g)‖ ≤ C) ∧ Eqv u₀ δ ϖ₀ (fun h => X.A (uh h * g) - X.B (uh h * g)) ∧
  ∀ u ∈ T, ∀ x ∈ KO u m, ∀ h, X.A (uh (h * finitePlaceEmbedding u x) * g) - X.B (uh (h * finitePlaceEmbedding u x) * g) = X.A (uh h * g) - X.B (uh h * g)
def HeckeTranslatePureFormPairing : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (X : Dat k m) (h0 : 0 < m) φ hφ (β : Multiset ℂ), X.Bas → X.Dec → Pure ⟨m, h0, φ, hφ⟩ → Sat X.v φ β → (0 : ℂ) ∉ β → ∀ g ∈ Y1 X.S, ∀ (j : ℕ) (a b : ℝ),
  bd (fun h => hp (ep X.v X.ϖ) m j X.Φ (uh h * g) * φ h) a b = (√(q X.v) ^ j : ℂ)⁻¹ * hs (fun i => β.esymm i) m j *
    bd (fun h => X.Φ (uh h * g) * φ h) (a + j * Real.log (q X.v)) (b + j * Real.log (q X.v)) ∧
  bd (fun h => hp (ep' X.v X.ϖ) m j X.Φ (uh h * g) * φ h) a b = √(q X.v) ^ j * hs (fun i => (β.map (·⁻¹)).esymm i) m j *
    bd (fun h => X.Φ (uh h * g) * φ h) (a - j * Real.log (q X.v)) (b - j * Real.log (q X.v))
def SeriesPureFormPairing : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (X : Dat k m) (h0 : 0 < m) φ hφ (β : Multiset ℂ), X.Bas → X.Dec → X.Van → Pure ⟨m, h0, φ, hφ⟩ → Sat X.v φ β → (0 : ℂ) ∉ β → ∀ g ∈ Y1 X.S,
  ((∀ a b, bd (fun h => X.Φ (uh h * g) * φ h) a b = 0) ∨ (β.Nodup ∧ ∀ z ∈ β, ∀ s : ℂ, X.α * z * qs X.v s = 1 →
    ∫ h, X.Φ (uh h * g) * φ h * exp ((s - 1 / 2) * lnd h) ∂qm k m m = 0)) → ∀ a b, bd (fun h => (X.A (uh h * g) - X.B (uh h * g)) * φ h) a b = 0
def SeriesAgreeOnMirabolicLocus : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (X : Dat k m) (T : Finset (Pl k)) u₀ δ ϖ₀, 2 ≤ m → X.Bas → X.Dec → X.Van → X.HasTypeAtAuxiliaryPlace u₀ δ ϖ₀ → X.v ∈ T → T ⊆ X.S → (∀ u ∈ T, IsSmallerCompactInvariant u X.Φ) → X.PairingVanishingAlternative T →
  ∀ g ∈ Y1 X.S, X.A g = X.B g

end GeneralLinearForms.EigenvectorFromZeros
