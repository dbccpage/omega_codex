import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsLemma.SmoothedTwists
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace GeneralLinearForms.OneLevel.Span
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Main.Top

theorem complete {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} (h : 0 < m) (D : G k m → ℂ) (hc : Continuous D) (hcu : IsCuspidalFunction₂ D) (hli : IntegrableOnDetBands D)
    (hp : ∀ φ hφ (a b : ℝ) M, Eigen (⟨m, h, φ, hφ⟩ : Form k) → IsPositiveScalarInvariant φ → IsModulus₂ Set.univ M → Lev Set.univ M φ →
      ∫ g in {g | lnd g ∈ Set.Icc a b}, D g * φ g ∂qm k m m = 0) : D = 0 := by
  have hb := s_converseTheoremPreliminaries_St_base
  have hcv := s_KernelsHeckeCharacters_St_cv1
  have hsa := s_KernelsHeckeCharacters_St_sa2
  by_contra hD
  have := (slice_measure_integration k m h).1
  obtain ⟨a, b, D₁, c1, cu1, z1, i1, ne1, e1⟩ := averagingOverRealScalars_holds k m D h hc hcu hli hD
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 ne1
  obtain ⟨U, hU, hn⟩ := s_KernelsHeckeCharacters_St_nz k m D₁ g₀ c1 hg₀
  obtain ⟨M, α, hM, hα, hs⟩ := s_KernelsHeckeCharacters_St_ker k m U hU
  obtain ⟨C, hC⟩ := s_KernelsHeckeCharacters_godementBound k m M α h hα
  have bnd : ∀ F : G k m → ℂ, Continuous F → IsCuspidalFunction₂ F → IsPositiveScalarInvariant F → Integrable F (mu0 k m) → ∃ B : ℝ, ∀ g, ‖cv α F g‖ ≤ B := by
    intro F cF uF zF iF
    have fin : ∫⁻ g, ‖F g‖ₑ ∂mu0 k m < ⊤ := iF.2
    refine ⟨(ENNReal.ofReal C * ∫⁻ g, ‖F g‖ₑ ∂mu0 k m).toReal, fun g => ?_⟩
    rw [← toReal_enorm (cv α F g)]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin.ne) (hC F cF uF zF g)
  have orth : ∀ φ : G k m → ℂ, AdaptedFunctions.IsCuspidalEigenform₂ h φ → ∫ g, cv α D₁ g * φ g ∂mu0 k m = 0 := by
    rintro φ ⟨hφ, ⟨_, hS, _⟩, hz⟩
    have hS' : ∀ᶠ v in cofinite, ∃ x, Sat v φ x ∧ Sat v φ x := hS
    obtain ⟨B, hB⟩ := hφ.bdd
    have cu : IsCuspidalFunction₂ φ := (hb.cusp k m φ).1 hφ
    obtain ⟨c2, l2, cu2, z2, -⟩ := hcv k m M α φ hα hφ.cont
    obtain ⟨B', hB'⟩ := bnd φ hφ.cont cu hz (Integrable.of_bound hφ.cont.aestronglyMeasurable B (ae_of_all _ hB))
    have s1 : ∫ g, cv α D₁ g * φ g ∂mu0 k m = ∫ g, D₁ g * cv α φ g ∂mu0 k m :=
      (hsa k m D₁ (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.cont B hB) h c1 cu1.1 z1 i1 cu.1 hz).2.2 M α hα
    have s2 : ∫ g, D₁ g * cv α φ g ∂mu0 k m = ∫ g in {g | lnd g ∈ Set.Icc a b}, D g * cv α φ g ∂qm k m m :=
      e1 (BoundedContinuousFunction.ofNormedAddCommGroup (cv α φ) c2 B' hB') (cu2 cu).1 (z2 hz)
    rw [s1, s2]
    by_cases h0 : cv α φ = 0
    · simp [h0]
    have hφ' : IsCuspForm (cv α φ) :=
      (hb.cusp k m _).2 c2 (cu2 cu) (fun z => (hφ.cen z).imp fun _ hx g => GodementJacquet.SmoothedTwistedCuspForms.cv_dia_mul hx g) ⟨B', hB'⟩ h0
    have hE : ∀ᶠ v in cofinite, ∃ x, Sat v (cv α φ) x :=
      (hS'.and (GodementJacquet.SmoothedTwistedCuspForms.eventually_norm_pv_eq_one_of_md hb hM)).mono fun v hv => hv.1.imp fun _ hx => GodementJacquet.SmoothedTwistedCuspForms.satake_cv hb hcv hα hφ.cont v hv.2 hx.1
    exact hp (cv α φ) hφ' a b M hE (z2 hz) hM l2
  obtain ⟨c2, -, cu2, z2, -⟩ := hcv k m M α D₁ hα c1
  obtain ⟨B, hB⟩ := bnd D₁ c1 cu1 z1 i1
  obtain ⟨e, he, hF⟩ := s_PoincareParseval_St_par k m h
  have h1 := (hF (cv α D₁) ⟨c2, ⟨B, hB⟩, (cu2 cu1).1, z2 z1⟩).2 (cu2 cu1)
  have h2 : ∀ n i, ∫ g, cv α D₁ g * e n i g ∂mu0 k m = 0 := fun n i => (he n i).elim (fun h0 => by simp [h0]) (orth _)
  have h3 : ∫⁻ g, ‖cv α D₁ g‖ₑ ^ 2 ∂mu0 k m = 0 := by simpa [h2] using h1
  have h4 : ∫ g, ‖cv α D₁ g‖ ^ 2 ∂mu0 k m = 0 := by
    have mm : Measurable fun g => ‖cv α D₁ g‖ₑ ^ 2 := c2.measurable.enorm.pow_const 2
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(lintegral_eq_zero_iff mm).1 h3] with g hg
    simpa using hg
  have h5 := (hsa k m D₁ (BoundedContinuousFunction.ofNormedAddCommGroup (cv α D₁) c2 B hB) h c1 cu1.1 z1 i1 (cu2 cu1).1 (z2 z1)).2.1 h4
  have h6 : cv α D₁ = 0 := funext fun g => DFunLike.congr_fun h5 g
  exact hn M α hα hs (by rw [h6]; simp [cv])

end GeneralLinearForms.OneLevel.Span
