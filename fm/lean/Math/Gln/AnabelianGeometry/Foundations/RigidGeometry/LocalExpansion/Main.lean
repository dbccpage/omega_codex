import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.Denominators
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.GaloisInvariance
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.CoefficientField
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace LocalExpansionCoefficients
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {wj : M.SpecialFibrePlace} {tj : F}
private def finiteExtensionSup (a c : FinitePadicSubfield l) : FinitePadicSubfield l := ⟨a.1 ⊔ c.1, by have := a.2; have := c.2; infer_instance⟩
private lemma galoisFixing_antitone {k1 k2 : FinitePadicSubfield l} (h : k1.1 ≤ k2.1) {σ : Au l} (hσ : IsIsometryFixingField k2 σ) : IsIsometryFixingField k1 σ := ⟨hσ.1, fun a ha => hσ.2 a (h ha)⟩
section I
variable (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) (hH : IsDiscParameter M k τ wj tj)
include h1 h2 hCn hH
theorem isRegularOverDisc_galois_and_cf {a : F} (ha : IsRegularOverDisc M wj a) {σ : Au l} (hσ : IsIsometryFixingField k σ) :
    IsRegularOverDisc M wj ((τ σ).σ a) ∧ ∀ n, b.j (cf h1 h2 hCn hH ((τ σ).σ a) n) = σ (b.j (cf h1 h2 hCn hH a n)) := by
  have hLw := galoisKeepsRegularOverDisc_holds l Ω κ F b M k τ wj tj hH σ hσ
  choose c' hc'1 hc'2 using fun n => hH.ra.1.cst σ hσ (cf h1 h2 hCn hH a n)
  have hT : (τ σ).σ tj = tj := (hH.fx σ hσ).1
  have hun := eq_taylorCoeff_of_remainder h1 h2 hCn hH c' (hLw a ha) (fun N => ⟨(τ σ).σ ((stp h1 h2 hCn hH)^[N] a), hLw _ (itL h1 h2 hCn hH ha N), by
    have e := congrArg (τ σ).σ (it h1 h2 hCn hH a N)
    rw [map_sub, map_sum] at e
    simp only [map_mul, map_pow, hT, hc'1] at e
    exact e⟩)
  refine ⟨hLw a ha, fun n => ?_⟩
  rw [← hun, hc'2]
theorem exists_finiteExtension_taylorCoeff_mem (hAx : AxLemma₄) {a : F} (ha : IsRegularOverDisc M wj a) : ∃ k' : FinitePadicSubfield l, ∀ n, b.j (cf h1 h2 hCn hH a n) ∈ k'.1 := by
  obtain ⟨k1, hk1⟩ := hH.ra.1.smooth₅ a
  refine ⟨finiteExtensionSup k k1, fun n => ?_⟩
  set x := b.j (cf h1 h2 hCn hH a n)
  have hfix : ∀ σ, IsIsometryFixingField (finiteExtensionSup k k1) σ → σ x = x := by
    intro σ hσ
    have h3 := (isRegularOverDisc_galois_and_cf h1 h2 hCn hH ha (galoisFixing_antitone le_sup_left hσ)).2 n
    rw [hk1 σ (galoisFixing_antitone le_sup_right hσ)] at h3
    exact h3.symm
  obtain ⟨C, hC⟩ := hAx l
  have halg : Algebra.IsAlgebraic ℚ_[l] (finiteExtensionSup k k1).1 := by
    haveI := (finiteExtensionSup k k1).2
    infer_instance
  have hcl := PowerSeriesOnDisc.isClosed_finiteExtension (finiteExtensionSup k k1)
  have hmem : x ∈ closure ((finiteExtensionSup k k1).1 : Set ℂ_[l]) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hD : 0 < ε / (2 * (|C| + 1)) := by positivity
    obtain ⟨y, hy, hxy⟩ := hC (finiteExtensionSup k k1).1 halg x _ hD (fun σ hiso hK => by
      rw [hfix σ ⟨hiso, hK⟩, sub_self, norm_zero]; exact hD.le)
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm]
    calc ‖x - y‖ ≤ C * (ε / (2 * (|C| + 1))) := hxy
      _ ≤ |C| * (ε / (2 * (|C| + 1))) := mul_le_mul_of_nonneg_right (le_abs_self C) hD.le
      _ < ε := by
        rw [mul_div_assoc']
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg C]
  exact hcl.closure_subset hmem
end I
theorem regularDiscExpansion_holds (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) (hAx : AxLemma₄) : RegularDiscExpansion := by
  intro l _ Ω κ F _ _ _ _ b M k τ wj tj hH
  exact ⟨cf h1 h2 hCn hH,
    { it := fun a ha N => ⟨_, itL h1 h2 hCn hH ha N, it h1 h2 hCn hH a N⟩
      un := fun a c' ha h => eq_taylorCoeff_of_remainder h1 h2 hCn hH c' ha h
      ad := fun a a' ha ha' n => taylorCoeff_add₂ h1 h2 hCn hH n ha ha'
      mu := fun a a' ha ha' n => taylorCoeff_mul₂ h1 h2 hCn hH n ha ha'
      cs := fun z n => taylorCoeff_algebraMap h1 h2 hCn hH z n
      ct := fun n => taylorCoeff_parameter h1 h2 hCn hH n
      lw := ⟨isRegularOverDisc_parameter h1 h2 hCn hH, isRegularOverDisc_algebraMap h1 h2 hCn hH, fun a a' ha ha' => ⟨isRegularOverDisc_add₂ h1 h2 hCn hH ha ha', isRegularOverDisc_mul₂ h1 h2 hCn hH ha ha'⟩⟩
      bd := fun a ha => bd h1 h2 hCn hH ha
      ob := fun a ha => ⟨fun hV n => (iterate_stp_mem_and_cf_mem h1 h2 hCn hH ha hV n).2, mem_V_of_cf_mem h1 h2 hCn hH ha⟩
      rs := fun a ha haV c0 hc0 => rs h1 h2 hCn hH ha haV c0 hc0
      vl := fun P a _ ha => vl h1 h2 hCn hH P ha
      pt := fun P hP => pt h1 h2 hCn hH hP
      ev := fun P z hP hv a v ha hav => ev h1 h2 hCn hH hP hv ha hav
      dn := polesOverDiscCleared_holds h1 h2 hCn l Ω κ F b M k τ wj tj hH
      ga := fun a σ ha hσ => isRegularOverDisc_galois_and_cf h1 h2 hCn hH ha hσ
      fd := fun a ha => exists_finiteExtension_taylorCoeff_mem h1 h2 hCn hH hAx ha }⟩
end LocalExpansionCoefficients
end PadicSections.G.LocalCurveModels
