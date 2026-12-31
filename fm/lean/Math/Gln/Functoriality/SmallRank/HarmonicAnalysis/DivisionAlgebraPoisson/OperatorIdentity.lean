import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.Statement
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TensorTrace
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Norm
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
open scoped NumberField Topology Classical InnerProductSpace
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.PoissonOperatorIdentity
open BoundedConductorFiniteness
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4000000 in
theorem fourierOperatorIdentity_of_poissonSummation (poi : AdelicModulusPoissonSummation) (so : AdelicGroupProperties) (sf : DivisionIdeleGroupProperties) (dv : DivisionAlgebraUnitsProperties) : FourierOperatorIdentity := by
  intro n E _ _ _ B _ _ _ A S h1 hce hr hd hsp _ _ μ' _ D' hD' f X hX
  obtain ⟨ab, ψ, hab, hpos, hrat, h2, hdet, habS, hψ, hrest⟩ := poi n E B A S h1 hce hr hd hsp μ' D' hD' f
  refine ⟨ψ, hψ, fun μ ν hμ hν => ?_⟩
  obtain ⟨-, -, hlg, hmt, hcf, -, -, -, -, hΓ, ⟨D0, -, ⟨Q, hQ, hDQ⟩, hfd⟩, -⟩ := sf n E B A S h1 hce hr hd hsp
  have hfin : μ' D' < ⊤ := by
    rw [hD'.measure_eq (hfd μ')]; exact (measure_mono hDQ).trans_lt hQ.measure_lt_top
  haveI : ∀ w : Pl E, LG (LocalAlgebraAt B w)ˣ := hlg
  haveI : LG (ArchimedeanGL₄ E n) := Soft.locallyCompactGroup_archimedeanGL
  haveI : LG (FiniteAdelicGLAwayFrom₂ n S) := Soft.locallyCompactGroup_glAwayFromS S
  haveI : ∀ w : S, (ν w).IsHaarMeasure := hν
  obtain ⟨m₀, hm₀, hmap⟩ := meas so sf n E B A S h1 hce hr hd hsp μ' D' hD' f ν hν
  haveI := hm₀
  haveI := X.nontriv
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : X.E)
  have hU : {g | ‖X.ρ g u₀ - u₀‖ < ‖u₀‖ / 2} ∈ 𝓝 (1 : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) :=
    IsOpen.mem_nhds (isOpen_lt ((X.cont u₀).sub continuous_const).norm continuous_const)
      (by simp [norm_pos_iff.2 hu₀])
  obtain ⟨Φ, Φ', ε, hε, hΦc, hΦ'c, hΦre, hΦ1, hΦU, hI, hP⟩ := hrest μ hμ _ hU
  obtain ⟨hint, σ₀, hσ⟩ := hI m₀ hm₀
  have hσ' : ∀ σ ≥ σ₀, Integrable (fun g => Φ' g * (Real.exp (-(σ * Real.log (ab (f.j g)))) : ℂ)) m₀ :=
    fun σ hσ0 => (hσ σ hσ0).congr (.of_forall fun g => by
      simp only [Real.rpow_def_of_pos (hpos _)]; ring_nf)
  have hN : (0 : ℝ) < max σ₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨fun s => (((Real.exp (-s) : ℝ) : ℂ)) • Op (LocalHarmonicAnalysis.ur X) m₀ (al f ab Φ ε s),
    fun t => Op (LocalHarmonicAnalysis.ur X) m₀ (fun g => Φ' g * (wh ε (Real.log (ab (f.j g)) + t) : ℂ)), ?_, ?_, ?_⟩
  · simp only [neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
    refine F0_ne X hu₀ hΦc hΦre hΦ1 (ℓ := fun g => Real.log (ab (f.j g)) + 0)
      (((hab.comp j_cont).log fun g => (hpos _).ne').add continuous_const) (by simp) hε
      (fun g hg hl => hΦU g hg (by simpa using hl)) (continuous_integrable_weightedFactor hab hpos hΦc hε hint 0).2
  · exact G_bd X hε hσ'
  · intro m hm T hT s u
    obtain ⟨a, b, hPm⟩ := hP m hm
    have hl : ∀ w : S, 1 < SymplecticTransfer.qv w.1 ∧ (∀ x : (LocalAlgebraAt B w.1)ˣ, ∃ k : ℤ, nm w.1 (x : LocalAlgebraAt B w.1) = SymplecticTransfer.qv w.1 ^ k) ∧
        ∀ m, 1 ≤ m → (∀ x : (LocalAlgebraAt B w.1)ˣ, (x : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 m → nm w.1 (x : LocalAlgebraAt B w.1) = 1) ∧
          Measurable (fun x : (LocalAlgebraAt B w.1)ˣ => (PrincipalUnitSet w.1 m).indicator 1 (x : LocalAlgebraAt B w.1) : (LocalAlgebraAt B w.1)ˣ → ℂ) ∧
          Integrable (fun x : (LocalAlgebraAt B w.1)ˣ => (PrincipalUnitSet w.1 m).indicator 1 (x : LocalAlgebraAt B w.1) : (LocalAlgebraAt B w.1)ˣ → ℂ) (ν w) ∧
          Continuous (FT (ψ w) (μ w) ((PrincipalUnitSet w.1 m).indicator 1)) ∧
          (∃ k₀ : ℤ, ∀ x : (LocalAlgebraAt B w.1)ˣ, FT (ψ w) (μ w) ((PrincipalUnitSet w.1 m).indicator 1) ((x⁻¹ : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) ≠ 0 →
            SymplecticTransfer.qv w.1 ^ k₀ ≤ nm w.1 (x : LocalAlgebraAt B w.1)) ∧
          ∃ C, ∀ k, Integrable (auxiliaryTransform w.1 (ψ w) (μ w) m k) (ν w) ∧ ∫ x, ‖auxiliaryTransform w.1 (ψ w) (μ w) m k x‖ ∂(ν w) ≤ C :=
      fun w => by
        haveI := hmt w.1
        haveI : FiniteDimensional (Fv E w.1) (LocalAlgebraAt B w.1) :=
          Module.finite_of_finrank_pos (by rw [(hcf w.1).2]; positivity)
        haveI : BorelSpace (LocalAlgebraAt B w.1) := ⟨rfl⟩
        exact loc dv E w.1 n (LocalAlgebraAt B w.1) (by omega) (hd w.1 w.2) (hcf w.1).1 (hcf w.1).2 (ψ w) (μ w) (ν w)
          (hψ w) (hμ w) (hν w)
    have hnm : ∀ w : S, Continuous fun x : (LocalAlgebraAt B w.1)ˣ => nm w.1 (x : LocalAlgebraAt B w.1) := fun w => by
      haveI := hmt w.1
      haveI : FiniteDimensional (Fv E w.1) (LocalAlgebraAt B w.1) :=
        Module.finite_of_finrank_pos (by rw [(hcf w.1).2]; positivity)
      exact (DivisionAlgebraNormShell.facts w.1 (n := n) (by omega) (hd w.1 w.2) (hcf w.1).1 (hcf w.1).2).2.1.comp Units.continuous_val
    choose k₀ hk0 using fun w => ((hl w).2.2 (m w) (hm w)).2.2.2.2.1
    choose C hC using fun w => ((hl w).2.2 (m w) (hm w)).2.2.2.2.2
    obtain ⟨g0, hg1, hg2⟩ := hX
    exact core hD' ker zer X hT (spl so sf n E B A S h1 hce hr hd hsp μ' D' hD' f X T hT ν m₀ hν hm₀ hmap) hfin hΓ
      hab hpos hrat h2 habS ⟨g0, hdet g0 hg1, hg2⟩ hmap hΦc hΦ'c hε hint hN (hσ' _ (le_max_left _ _)) hPm
      (fun w => (hl w).1) (fun w => (hl w).2.1) (fun w => ((hl w).2.2 (m w) (hm w)).1)
      (fun w => ((hl w).2.2 (m w) (hm w)).2.1) (fun w => ((hl w).2.2 (m w) (hm w)).2.2.1)
      (fun w => ((hl w).2.2 (m w) (hm w)).2.2.2.1) hk0 hC hnm s u
end SimpleTraceFormula.PoissonOperatorIdentity
