import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.CentralCharacterTwist
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

namespace CuspidalOrthogonality
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Proofs₂.LocalZetaIntegral
theorem cusp {φ : G k n → ℂ} (hcf : IsCuspForm φ) (x : G k n) : IsCuspForm fun g => φ (g * x) := by
  have cu := (adelicAnalysis_cusp_holds k n _).1 hcf
  refine (adelicAnalysis_cusp_holds k n _).2 (hcf.cont.comp (continuous_id.mul continuous_const)) ⟨fun γ g hγ => ?_, fun i hi hn g => ?_⟩ (fun z => ?_)
    (hcf.bdd.imp fun B hB g => hB _) fun e => hcf.ne ?_
  · beta_reduce; rw [mul_assoc]; exact cu.1 γ _ hγ
  · simpa only [mul_assoc] using cu.2 i hi hn (g * x)
  · obtain ⟨c, hc'⟩ := hcf.cen z
    exact ⟨c, fun g => by beta_reduce; rw [mul_assoc]; exact hc' _⟩
  · funext g
    simpa using congrFun e (g * x⁻¹)
theorem agree {φ : G k n → ℂ} (h : IsEigenform φ) (x : G k n) : Agree φ fun g => φ (g * x) := by
  have C := adelicAnalysis_aux_three_holds k n
  filter_upwards [h.2, C.ae x] with v ⟨a, h2⟩ hv
  refine ⟨a, h2, ?_⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = x * (finitePlaceEmbedding v (gv v x))⁻¹ := ⟨_, rfl⟩
  have xv : gv v x' = 1 := by rw [hx', map_mul, map_inv, (C.jF v _).2.1, mul_inv_cancel]
  have e : (fun g => φ (g * x)) = fun g => φ (g * x') := by
    funext g
    have : x = x' * finitePlaceEmbedding v (gv v x) := by rw [hx', inv_mul_cancel_right]
    conv_lhs => rw [this]
    rw [← mul_assoc]
    exact h2.2.1 _ hv _
  rw [e]
  refine ⟨h2.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · beta_reduce
    rw [mul_assoc, ← comm_v C xv, ← mul_assoc]
    exact h2.2.1 κ hκ _
  · have := h2.2.2 ϖ hϖ i hi (g * x')
    beta_reduce
    rw [← this]
    unfold hecke
    refine finsum_mem_congr rfl fun h _ => ?_
    beta_reduce
    rw [mul_assoc g, ← comm_v C xv, ← mul_assoc]
open GeneralLinearForms.MultOne in
theorem of_sc (hn : 0 < n) (hη : IsUnitary η) {φ ψ : G k n → ℂ} (a : IsEigenform φ) (b : IsEigenform ψ) (c : Central η φ) (d : Central η ψ)
    (h : sc φ ψ ≠ 0) : Agree φ ψ := by
  obtain ⟨u, hu⟩ := exists_u hn hη
  obtain ⟨w, hw⟩ := exists_boundedContinuous_coe_eq (cusp_tw u a.1)
  obtain ⟨w', hw'⟩ := exists_boundedContinuous_coe_eq (cusp_tw u b.1)
  have := CuspFormClasses.agree_of_inner_ne_zero hn (mem_centralInvariantCuspForms (hw ▸ cusp_tw u a.1) (hw ▸ hu φ c)) (mem_centralInvariantCuspForms (hw' ▸ cusp_tw u b.1) (hw' ▸ hu ψ d)) (fun e => h ?_)
    (hw ▸ (eig_tw u a).2) (hw' ▸ (eig_tw u b).2)
  · simpa only [hw, hw', tw_tw] using agree_tw (-u) this
  have t : ∀ x : G k n, tw u φ x * conj (tw u ψ x) = φ x * conj (ψ x) := fun x => by
    have : chi u x * conj (chi u x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, chi_norm]; simp
    simp only [tw_apply, map_mul]
    linear_combination (φ x * conj (ψ x)) * this
  simp only [GodementJacquet.ip, hw, hw', t] at e
  rw [sc, m1, integral_smul_measure, e, smul_zero]
end CuspidalOrthogonality

open CuspidalOrthogonality in
theorem cuspidal_spectrum_orthogonality (hn : 0 < n) (hμ : IsInvariant μ) (hη : IsUnitary η) (h2 : QuotientProbabilityMeasure μ) : St_or n η := by
  intro φ y h
  refine ⟨⟨cusp h y, fun z c hc g => by beta_reduce; rw [mul_assoc]; exact hc _, fun _ _ ε hε => ⟨_, Submodule.subset_span ⟨φ, rfl, y, rfl⟩, by simpa using hε⟩⟩,
    fun ψ a b c d e => MultOne.CuspFormClasses.trans (cusp h y).ne (agree a y) (of_sc hn hη ⟨cusp h y, (agree a y).mono fun _ ⟨x, _, s⟩ => ⟨x, s⟩⟩ b (fun z g => ?_) d e)⟩
  beta_reduce; rw [mul_assoc]; exact c _ _
end GeneralLinearForms.Spectrum
