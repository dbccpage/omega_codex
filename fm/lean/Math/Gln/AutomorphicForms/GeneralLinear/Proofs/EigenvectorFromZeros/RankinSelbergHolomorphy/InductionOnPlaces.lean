import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.IntegralFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {J n : ℕ}

theorem exists_boundedContinuous_of_isCuspForm {φ : G k n → ℂ} (h : IsCuspForm φ) : ∃ φb : AdelicBoundedContinuous k n, ⇑φb = φ ∧ IsInvariantRationalUnipotentFromRow n φb := by
  obtain ⟨C, hC⟩ := h.bdd
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup φ h.cont C hC, rfl, fun γ g _ => h.inv γ g⟩

variable [IsTotallyReal k] [AdeleTopologyProperties k]

theorem hol_all (hb : RankinSelbergIntegralEntire) (hs : RankinSelbergIntegralTemperedCase) {c : k} {S : Finset (Pl k)} {a : Sys k} {l : ℝ}
    {F Θ : G k (J + 1 + 1) → ℂ} {aw : G k (J + 1) → ℂ} (W : WeightedWhittakerHypotheses c S a l F Θ aw) {E x : ℝ} (φ₀ : G k (J + 1) → ℂ)
    (h : IsCuspForm φ₀) (hE : 0 ≤ E) (hR : Rb k E) (hT : (⟨J + 1, J.succ_pos, φ₀, h⟩ : Form k).IsTemperedAtAlmostAllPlaces) (hx : l + E < x)
    (T : Finset (Pl k)) : ∀ g ∈ Y1 S, ∀ φ, InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ φ → Hol x (PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F g) φ (S ∪ T)) := by
  induction T using Finset.induction_on with
  | empty =>
    intro g hg φ hφ
    obtain ⟨hc, -, -⟩ := hφ
    obtain ⟨φb, e, hi⟩ := exists_boundedContinuous_of_isCuspForm hc
    have := hb k J c S a l F Θ aw φb W hi g hg
    rw [e] at this
    rw [Finset.union_empty]
    exact ⟨_, this.differentiableOn, 0, fun _ _ => rfl⟩
  | insert u T _ ih =>
    rw [Finset.union_insert]
    by_cases hu : u ∈ S ∪ T
    · rw [Finset.insert_eq_of_mem hu]; exact ih
    · exact hs k J c S a l F Θ aw E x φ₀ h (S ∪ T) u W hE hR hT hx Finset.subset_union_left hu ih

end GeneralLinearForms.Proofs₂.RankinSelbergHolomorphy
