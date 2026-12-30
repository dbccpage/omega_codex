import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AddingOnePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.ReductionTheory

def TranslatedWhittakerTorusValue : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S a l (F Θ : G k (J + 1 + 1) → ℂ) aw (u : Pl k) ϖ, WeightedWhittakerHypotheses c S a l F Θ aw → Unif u ϖ → u ∉ S →
  ∃ s : (Fin (J + 1 + 1) → ℤ) → ℂ, Pieri (a u) s ∧ s 0 = 1 ∧ ∀ g' ∈ Y1 S, gv u g' = 1 → (∀ h, ∀ κ ∈ KO u (J + 1), RestrictedWhittakerTranslate c F g' (h * finitePlaceEmbedding u κ) = RestrictedWhittakerTranslate c F g' h) ∧
    ∀ (x : Fin (J + 1) → u.adicCompletion k) (lam : Fin (J + 1) → ℤ) (h : G k (J + 1)), gv u h ∈ KO u (J + 1) →
    RestrictedWhittakerTranslate c F (g' * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h) =
      psi (algebraMap k _ c * ev u ((ϖ ^ lam (Fin.last J) : (u.adicCompletion k)ˣ).val * ((gv u h).val *ᵥ x) (Fin.last J))) *
        (s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) * ((√(q u) : ℂ) ^ twoRhoPairing (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ))⁻¹) * RestrictedWhittakerTranslate c F g' h
def IntegralReductionToCongruenceLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (J : ℕ) (Sg : Finset (Pl k)) (u : Pl k) (M' : (Ad k)ˣ) (T : Finset (GL (Fin (J + 1)) (u.adicCompletion k))) (c₁ : ℕ) (f : G k (J + 1) → ℂ),
  u ∉ Sg → ‖pv u M'.val‖ < 1 → (∀ κ ∈ T, κ ∈ KO u (J + 1)) → (∀ κ ∈ KO u (J + 1), (T.filter fun κ' => K1 u M' (κ * κ')).card = c₁) → Measurable f → IsInvariantUnipotentTrivialColumns 0 f →
  IntegrableOn f {h | ∀ w ∉ Sg, NK w h} (qm k (J + 1) 0) →
  MeasurableSet {h : G k (J + 1) | (∀ w ∉ insert u Sg, NK w h) ∧ ∃ y, Uni y ∧ K1 u M' (y * gv u h)} ∧
  (c₁ : ℂ) * ∫ h in {h | ∀ w ∉ Sg, NK w h}, f h ∂qm k (J + 1) 0 =
    ∫ h in {h | (∀ w ∉ insert u Sg, NK w h) ∧ ∃ y, Uni y ∧ K1 u M' (y * gv u h)}, ∑ κ ∈ T, f (h * finitePlaceEmbedding u κ⁻¹) ∂qm k (J + 1) 0
def CongruenceCosetRepresentativeSet : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (u : Pl k) (M : (Ad k)ˣ), ‖pv u M.val‖ ≤ 1 → ∃ T : Finset (GL (Fin n) (u.adicCompletion k)), (∀ κ ∈ T, κ ∈ KO u n) ∧
  (∃ κ ∈ T, ∀ a b, ‖(κ.val - 1) a b‖ ≤ ‖pv u M.val‖) ∧ ∀ Ξ : GL (Fin n) (u.adicCompletion k) → ℂ,
    (∀ κ ∈ KO u n, ∀ y ∈ KO u n, (∀ a b, ‖(y.val - 1) a b‖ ≤ ‖pv u M.val‖) → Ξ (κ * y) = Ξ κ) → ∀ p ∈ KO u n, ∑ κ ∈ T, Ξ (p * κ) = ∑ κ ∈ T, Ξ κ ∧ ∑ κ ∈ T, Ξ (κ * p) = ∑ κ ∈ T, Ξ κ
def TranslatedIntegrandIntegrable : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S a l (F Θ : G k (J + 1 + 1) → ℂ) aw, WeightedWhittakerHypotheses c S a l F Θ aw → ∀ g ∈ CentreMirabolicLocus S, ∃ σ : ℝ,
  ∀ (φ : G k (J + 1) → ℂ) (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (lam : Fin (J + 1) → ℤ) (s : ℂ), Continuous φ → (∃ C, ∀ x, ‖φ x‖ ≤ C) → IsInvariantRationalUnipotentFromRow (J + 1) φ → σ < s.re →
  ∀ f : G k (J + 1) → ℂ, (f = fun h => RestrictedWhittakerTranslate c F g (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h) * co (-c) 0 φ (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h) * exp ((s - 1 / 2) * lnd (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h))) →
    Continuous f ∧ IsInvariantUnipotentTrivialColumns 0 f ∧ Integrable f (qm k (J + 1) 0)
def TemperedWhittakerTorusTermBound : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) (c : k) (E ρ : ℝ) (φ₀ : G k (J + 1) → ℂ) (h : IsCuspForm φ₀) (u : Pl k) ϖ, IsUnramifiedCharacterOff c {u}ᶜ → Unif u ϖ → 0 ≤ E → Rb k E →
  (⟨J + 1, J.succ_pos, φ₀, h⟩ : Form k).IsTemperedAtAlmostAllPlaces → q u ^ E < ρ → ∀ (x : Fin (J + 1) → u.adicCompletion k) φ, InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ φ →
  ∃ (M' : (Ad k)ˣ) (T : Finset (GL (Fin (J + 1)) (u.adicCompletion k))) (c₁ N : ℕ) (e : Fin N → G k (J + 1) → ℂ) (β : (Fin (J + 1) → ℤ) → Fin N → ℂ) (C : ℝ), ‖pv u M'.val‖ < 1 ∧ 0 < c₁ ∧
    (∀ κ ∈ T, κ ∈ KO u (J + 1)) ∧ (∀ κ ∈ KO u (J + 1), (T.filter fun κ' => K1 u M' (κ * κ')).card = c₁) ∧ (∀ r, InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ (e r)) ∧
    (∀ lam r, 0 ≤ lam → ‖β lam r‖ ≤ C * ρ ^ (∑ i, lam i)) ∧ ∀ lam : Fin (J + 1) → ℤ, Antitone lam → 0 ≤ lam → ∀ y : G k (J + 1), K1 u M' (gv u y) →
    (∑ κ ∈ T, psi (algebraMap k _ c * ev u ((ϖ ^ lam (Fin.last J) : (u.adicCompletion k)ˣ).val * ((gv u y * κ⁻¹).val *ᵥ x) (Fin.last J))) *
      co (-c) 0 φ (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹))) * (√(q u) : ℂ) ^ twoRhoPairing lam = ∑ r, β lam r * co (-c) 0 (e r) y

end GeneralLinearForms.EigenvectorFromZeros
