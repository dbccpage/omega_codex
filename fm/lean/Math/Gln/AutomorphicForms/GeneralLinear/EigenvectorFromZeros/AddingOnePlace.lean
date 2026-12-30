import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.RankinSelbergZeros

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.ReductionTheory

def ZetaIntegralInsertPlaceReduction : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S a l (F Θ : G k (J + 1 + 1) → ℂ) aw (φ₀ : G k (J + 1) → ℂ) (h : IsCuspForm φ₀) (Sg : Finset (Pl k)) (u : Pl k),
  WeightedWhittakerHypotheses c S a l F Θ aw → S ⊆ Sg → u ∉ Sg → ∀ g ∈ Y1 S, ∀ φ, InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ φ →
  ∃ g' ∈ Y1 S, ∃ (x : Fin (J + 1) → u.adicCompletion k) (φ' : G k (J + 1) → ℂ) (w : ℂ) (t : ℝ), gv u g' = 1 ∧ InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ φ' ∧
    ∀ s, PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F g) φ (insert u Sg) s = w * exp (s * t) * PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F (g' * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x))) φ' (insert u Sg) s

def ZetaIntegralInsertPlaceExpansion : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S a l (F Θ : G k (J + 1 + 1) → ℂ) aw (φ : AdelicBoundedContinuous k (J + 1)) (Sg : Finset (Pl k)) (u : Pl k) ϖ,
  WeightedWhittakerHypotheses c S a l F Θ aw → Unif u ϖ → IsInvariantRationalUnipotentFromRow (J + 1) φ → S ⊆ Sg → u ∉ Sg → ∀ g ∈ Y1 S, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
  HasSum (fun lam : Fin (J + 1) → ℤ => (q u : ℂ) ^ twoRhoPairing lam * ∫ h in {h | ∀ w ∉ Sg, NK w h}, RestrictedWhittakerTranslate c F g (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h) * co (-c) 0 φ (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h) *
      exp ((s - 1 / 2) * lnd (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h)) ∂qm k (J + 1) 0) (PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F g) φ (insert u Sg) s)

def ZetaIntegralInsertPlaceTempered : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S a l (F Θ : G k (J + 1 + 1) → ℂ) aw (E ρ : ℝ) (φ₀ : G k (J + 1) → ℂ) (h : IsCuspForm φ₀) (Sg : Finset (Pl k)) (u : Pl k) ϖ,
  WeightedWhittakerHypotheses c S a l F Θ aw → Unif u ϖ → 0 ≤ E → Rb k E → (⟨J + 1, J.succ_pos, φ₀, h⟩ : Form k).IsTemperedAtAlmostAllPlaces → q u ^ (l + E) < ρ → S ⊆ Sg → u ∉ Sg →
  ∀ g' ∈ Y1 S, gv u g' = 1 → ∀ (x : Fin (J + 1) → u.adicCompletion k) φ, InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ φ →
  ∃ (M' : (Ad k)ˣ) (N : ℕ) (e : Fin N → G k (J + 1) → ℂ) (b : (Fin (J + 1) → ℤ) → Fin N → ℂ) (C σ : ℝ), ‖pv u M'.val‖ < 1 ∧ (∀ r, InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ (e r)) ∧
    (∀ lam r, 0 ≤ lam → ‖b lam r‖ ≤ C * ρ ^ (∑ i, lam i)) ∧ (∀ lam r, ¬ 0 ≤ lam → b lam r = 0) ∧ ∀ s : ℂ, σ < s.re → ∀ lam : Fin (J + 1) → ℤ,
    (q u : ℂ) ^ twoRhoPairing lam * ∫ h in {h | ∀ w ∉ Sg, NK w h}, RestrictedWhittakerTranslate c F (g' * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h) * co (-c) 0 φ (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h) *
      exp ((s - 1 / 2) * lnd (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h)) ∂qm k (J + 1) 0 =
    ∑ r, b lam r * qs u s ^ (∑ i, lam i) * ∫ h in {h | (∀ w ∉ insert u Sg, NK w h) ∧ ∃ y, Uni y ∧ K1 u M' (y * gv u h)}, RestrictedWhittakerTranslate c F g' h * co (-c) 0 (e r) h * exp ((s - 1 / 2) * lnd h) ∂qm k (J + 1) 0

end GeneralLinearForms.EigenvectorFromZeros
