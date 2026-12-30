import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.Eigenforms

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.Link.A
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Main.Top
open FormsAsCovers.Infinity FormsAsCovers.Infinity.True.ResonantSeries RamanujanBound.Cusp.Spectrum
open LanglandsGroupStatements
open scoped Classical Matrix.Norms.Operator

theorem s_cls : St_cls := by
  intro k _ _ m N S α φ hN h0 hf hl
  have := s_Ra_adelesLocallyCompact k
  let E : EigenformK (m + 1) k := ofReleaseK ⟨φ, S, α, Grand.Cusp.isCuspForm_iff.2 ⟨h0, hf.toIsCusp⟩, hf.satake⟩
  have hφ : RamanujanSelberg.IsCuspForm φ := (adelicAnalysis_cusp_holds k _ E.φ).2 E.cusp.cont (cuK E.cusp) (eigenform_centre_acts_by_scalar _ m.succ_pos E) E.cusp.bdd E.cusp.ne
  have sat (v) (hv : v ∉ S) : Sat v φ (E.params v) := by
    have hs := E.sat v hv
    refine ⟨by simp [EigenformK.params], hs.unr, fun ϖ hϖ i hi g => ?_⟩
    show hecke v (blockScalarDiagonal i ϖ) E.φ g = √(q v) ^ (i * (m + 1 - i)) * (E.params v).esymm i * E.φ g
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [((s_Ve_uniformiserAndDetCompatibility k _ v).2.2.2.2.2 E.φ ϖ hs.unr g).2, GeneralLinearForms.Proofs₂.TwistCentralCharacter.esymm_zero', zero_mul, pow_zero, one_mul, one_mul]
    · rw [EigenformK.params, Finset.esymm_map_val]
      exact hs.eig ϖ hϖ i h0 hi g
  obtain ⟨M, a, hM, ha, hU⟩ := s_KernelsHeckeCharacters_St_ker k (m + 1) _ (eventually_principal (n := m + 1) (E := k) hN)
  refine ⟨hφ, hφ, S.eventually_cofinite_notMem.mono fun v hv => ⟨_, sat v hv, sat v hv⟩, M, hM, fun z g hz => hl.level z ?_ g⟩
  have h1 : RamanujanBound.Cusp.compArch z = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hz.1))
  have h2 : a z ≠ 0 := by
    rw [← mul_one z, ha.lev z 1 hz]; exact ha.pos.1.ne'
  have h3 : (archGL (RamanujanBound.Cusp.compArch z))⁻¹ * z ∈ principal (m + 1) N k := hU h2
  rwa [h1, map_one, inv_one, one_mul] at h3

end GeneralLinearForms.Link.A
