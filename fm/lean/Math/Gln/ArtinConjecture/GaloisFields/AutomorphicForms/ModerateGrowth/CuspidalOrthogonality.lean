import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WignerLemma
import Gln.Functoriality.SmallRank.Adeles.WeightedCovolume.NormOneProjection
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.SiegelSetVolume
set_option autoImplicit false
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate ENNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.ReproducedFormModerateGrowth
open scoped ArtinGalois.ArchimedeanStandardDatum
open UnitaryBaseChange UnitaryTraceFormula SymplecticTransfer EisensteinContinuation.N
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
set_option synthInstance.maxHeartbeats 400000 in
theorem integral_mul_conj_cuspForm_eq_zero (d : ArtinGalois.ArchimedeanStandardDatum.LatticeDatumChoices₃ E n) (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (κ : ℂ) (cF : Continuous F) (hne : ∃ a, F a ≠ 0)
    (invF : ∀ γ ∈ d.g.Γ, ∀ a, F (γ * a) = F a) (cenF : ∀ (t : ℝ) g, F (g * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) = Complex.exp (κ * t) * F g)
    (orth : ∀ φ ∈ C2S d.g.Γ d.g.μ d.g.D ∅, Cuspidal d.g.Γ d.g.𝒩 φ → ∫ a in d.g.D, F a * conj (φ a) ∂d.g.μ = 0)
    (μ₁ : Measure (AutomorphicRepresentationsGL.G1 E (Fin (n + 1)))) (D₁ : Set (AutomorphicRepresentationsGL.G1 E (Fin (n + 1)))) (hμ₁ : μ₁.IsHaarMeasure)
    (hD₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E (Fin (n + 1))) D₁ μ₁) (φ : AutomorphicRepresentationsGL.G1 E (Fin (n + 1)) → ℂ) (cφ : Continuous φ)
    (invφ : ∀ γ ∈ AutomorphicRepresentationsGL.Γ1 E (Fin (n + 1)), ∀ g, φ (γ * g) = φ g)
    (cusp : SymplecticTransfer.Cuspidal (AutomorphicRepresentationsGL.Γ1 E (Fin (n + 1))) (AutomorphicRepresentationsGL.𝒩 E (Fin (n + 1))) φ) (hb : ∃ M, ∀ g, ‖φ g‖ ≤ M) :
    ∫ g in D₁, AutomorphicRepresentationsGL.res1 F g * conj (φ g) ∂μ₁ = 0 := by
  obtain ⟨a0, ha0⟩ := hne
  obtain ⟨M, hM⟩ := hb
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  have := hμ₁
  have L0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hD : IsFundamentalDomain (SimpleTraceFormula.Gam E (n + 1) (Real.log 2)) d.D d.μ := d.hD d.μ
  have h1 : IsFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E (Fin (n + 1))) D₁ μ₁ := hD₁
  have csF : SimpleTraceFormula.CuspidalSpectrum.HasSplitCentralExponent₂ κ F := fun t g => by rw [AutomorphicRepresentationsGL.adelicScalar_comm]; exact cenF t g
  have hs : Complex.exp (κ * (Real.log 2 : ℝ)) = 1 := by
    have a := csF (Real.log 2) a0
    rw [invF _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) a0] at a
    exact (mul_right_cancel₀ ha0 ((one_mul _).trans a)).symm
  have re0 := SimpleTraceFormula.CuspidalSpectrum.re0 L0 hs
  have nrm1 : ∀ t : ℝ, ‖Complex.exp (κ * t)‖ = 1 := fun t => by
    rw [Complex.norm_exp]; simp [re0]
  let φ' : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ := SimpleTraceFormula.CuspidalSpectrum.ex κ φ
  have csφ : SimpleTraceFormula.CuspidalSpectrum.HasSplitCentralExponent₂ κ φ' := SimpleTraceFormula.CuspidalSpectrum.ex_cs φ
  have rφ : AutomorphicRepresentationsGL.res1 φ' = φ := SimpleTraceFormula.CuspidalSpectrum.res_ex φ
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField E (n + 1) μ₁ D₁ hμ₁ hD₁).1
  have mem1 : AutomorphicRepresentationsGL.res1 φ' ∈ SymplecticTransfer.C2 (AutomorphicRepresentationsGL.Γ1 E (Fin (n + 1))) (AutomorphicRepresentationsGL.𝒩 E (Fin (n + 1))) μ₁ D₁ := by
    rw [rφ]
    have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using fin⟩
    exact ⟨cφ, invφ, MemLp.of_bound cφ.aestronglyMeasurable M (ae_of_all _ hM), cusp⟩
  have mem := (SimpleTraceFormula.CuspidalSpectrum.c2_iff d.hS L0 hD h1 hs csφ).2 mem1
  have memS : φ' ∈ C2S d.g.Γ d.g.μ d.g.D ∅ := ⟨mem.1, mem.2.1, mem.2.2.1, fun U hU => absurd hU (Set.notMem_empty U)⟩
  have bd : ∀ a, ‖φ' a‖ ≤ M := fun a => by
    show ‖SimpleTraceFormula.CuspidalSpectrum.ex κ φ a‖ ≤ M
    rw [SimpleTraceFormula.CuspidalSpectrum.ex_ap, norm_mul, nrm1, one_mul]
    exact hM _
  have key := orth φ' memS ((SimpleTraceFormula.CuspidalSpectrum.cusp_iff d.hS L0 csφ).2 (by rw [rφ]; exact cusp))
  let Ψ : AutomorphicRepresentationsGL.G1 E (Fin (n + 1)) → ℂ := fun y => AutomorphicRepresentationsGL.res1 F y * conj (φ y)
  have cΨ : Continuous Ψ := (cF.comp continuous_subtype_val).mul (Complex.continuous_conj.comp cφ)
  have invΨ : ∀ γ ∈ AutomorphicRepresentationsGL.Γ1 E (Fin (n + 1)), ∀ g, Ψ (γ * g) = Ψ g := fun γ hγ g => by
    obtain ⟨γ', e⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hγ
    show F (γ.1 * g.1) * conj (φ (γ * g)) = F g.1 * conj (φ g)
    rw [← e, invF _ (Subgroup.mem_sup_left ⟨γ', rfl⟩), invφ γ hγ]
  have eq : ∀ a, F a * conj (φ' a) = Ψ (AutomorphicRepresentationsGL.pj a) := fun a => by
    have e1 : F a = Complex.exp (κ * AutomorphicRepresentationsGL.tG a) * F (AutomorphicRepresentationsGL.pj a).1 := by
      conv_lhs => rw [← congrFun csF.eq a, SimpleTraceFormula.CuspidalSpectrum.ex_ap]
      rfl
    have e2 : φ' a = Complex.exp (κ * AutomorphicRepresentationsGL.tG a) * φ (AutomorphicRepresentationsGL.pj a) := SimpleTraceFormula.CuspidalSpectrum.ex_ap _ _
    have e3 : Complex.exp (κ * AutomorphicRepresentationsGL.tG a) * conj (Complex.exp (κ * AutomorphicRepresentationsGL.tG a)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, nrm1]; simp
    rw [e1, e2, map_mul]
    show _ = F (AutomorphicRepresentationsGL.pj a).1 * conj (φ (AutomorphicRepresentationsGL.pj a))
    linear_combination (F (AutomorphicRepresentationsGL.pj a).1 * conj (φ (AutomorphicRepresentationsGL.pj a))) * e3
  obtain ⟨k, k0, hk⟩ := UnitaryTraceFormula.ArchimedeanDiagonalIntegration.integral_comp_normOne_projection d.hS L0 hD h1
  have h3 := hk Ψ cΨ invΨ
  have h4 : ∫ x in d.D, Ψ (AutomorphicRepresentationsGL.pj x) ∂d.μ = 0 := by
    rw [← key]
    exact integral_congr_ae (ae_of_all _ fun a => (eq a).symm)
  rw [h4] at h3
  have : (k : ℝ) ≠ 0 := by exact_mod_cast k0
  exact (smul_eq_zero.1 h3.symm).resolve_left this
end ArtinGaloisProofs.ReproducedFormModerateGrowth
