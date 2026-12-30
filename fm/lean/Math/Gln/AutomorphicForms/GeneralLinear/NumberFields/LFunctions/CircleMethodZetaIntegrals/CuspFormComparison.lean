import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Statement
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison
import Gln.AutomorphicForms.GeneralLinear.Assembly.Eigenforms.ConstantTermIntegral
import Gln.GaussianModel.AllRanks.CuspForms.CentralCharacter
import Gln.GaussianModel.AllRanks.CuspForms.Operations

noncomputable section
namespace GeneralLinearForms.Arcs.LocalZetaIntegralTheory
open NumberField Filter RamanujanSelberg Matrix MeasureTheory GeneralLinearForms.Main.Top GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.ConverseTheoremPreliminaries
open RamanujanBound.Cusp.Spectrum
open scoped Classical Matrix.Norms.Operator
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

theorem sat_of {v : Pl E} {φ : G E r → ℂ} {b : Fin r → ℂ} (hs : RamanujanBound.Statement.HasSatake v φ b) : Sat v φ (Finset.univ.val.map b) := by
  refine ⟨by simp, hs.1, fun ϖ hϖ i hi g => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [((s_Ve_uniformiserAndDetCompatibility E _ v).2.2.2.2.2 φ ϖ hs.1 g).2, GeneralLinearForms.Proofs₂.TwistCentralCharacter.esymm_zero', zero_mul, pow_zero, one_mul, one_mul]
  · have e : (RamanujanBound.Statement.heckeMatrix ϖ i : GL (Fin r) _) = blockScalarDiagonal i ϖ := by
      refine Units.ext (congrArg diagonal (funext fun a => ?_))
      exact apply_ite Units.val _ _ _
    have := hs.2 ϖ hϖ i h0 hi g
    rw [e] at this
    rw [Finset.esymm_map_val]
    exact this

theorem cusp_of [AdeleTopologyProperties E] {α : Pl E → Fin r → ℂ} {φ : G E r → ℂ} (h : InClass α φ) (h0 : φ ≠ 0) : IsCuspForm φ := by
  obtain ⟨⟨S, hf⟩, -⟩ := h
  have hc := Grand.Cusp.isCuspForm_iff.2 ⟨h0, hf.1⟩
  refine (adelicAnalysis_cusp_holds E r φ).2 hf.1.1 ⟨fun γ g _ => hf.1.3 γ g, fun i hi hin g => ?_⟩ (fun z => ?_) hf.1.2 h0
  · borelize (LanglandsGroupStatements.Cls E)
    have : CompactSpace (LanglandsGroupStatements.Cls E) := LanglandsGroupStatements.compact_cls
    let μ : Measure (Fin r → Fin r → LanglandsGroupStatements.Cls E) := Measure.addHaar
    have e1 := hc.5 μ i hi hin g
    simp only [Main.SatakeParameterComparison.unipotent_eq] at e1
    have e := (LanglandsGroupStatements.integral_const_term hf.1.1 hf.1.2 hf.1.3 μ i g).symm.trans e1
    exact (smul_eq_zero.1 e).resolve_left (measureReal_univ_ne_zero)
  · obtain ⟨ω, hω⟩ := Grand.Cusp.exists_character S α
    refine ⟨_, fun g => Eq.trans ?_ (hω φ hf z g)⟩
    congr 2
    refine Units.ext ?_
    show diagonal _ = Matrix.scalar _ _
    rw [Matrix.scalar_apply]
    congr 1
    funext a
    simp

theorem sat_ae {α : Pl E → Fin r → ℂ} {φ : G E r → ℂ} (h : InClass α φ) : ∀ᶠ v in cofinite, Sat v φ (Finset.univ.val.map (α v)) := by
  obtain ⟨⟨S, hf⟩, -⟩ := h
  exact S.eventually_cofinite_notMem.mono fun v hv => sat_of (hf.2 v hv)

theorem cl_of [AdeleTopologyProperties E] {α : Pl E → Fin r → ℂ} {φ ψ : G E r → ℂ} (pos : 0 < r) (hφ : InClass α φ) (h : IsCuspForm φ) (hψ : InClass α ψ) (h0 : ψ ≠ 0) :
    InCuspidalClass ⟨r, pos, φ, h⟩ ψ := by
  refine ⟨cusp_of hψ h0, ((sat_ae hφ).and (sat_ae hψ)).mono fun v hv => ⟨_, hv⟩, ?_⟩
  obtain ⟨-, N, hN, hl⟩ := hψ
  obtain ⟨ε, M, hε, hM, hU⟩ := (adelicAnalysis_aux_three_holds E r).nhd' _ (eventually_principal (n := r) (E := E) hN)
  refine ⟨M, hM, fun z g hz => hl z ?_ g⟩
  have h1 : RamanujanBound.Cusp.compArch z = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hz.1))
  have h3 : (archGL (RamanujanBound.Cusp.compArch z))⁻¹ * z ∈ principal r N E := hU z ⟨hz.1.trans hε.le, hz.2⟩
  rwa [h1, map_one, inv_one, one_mul] at h3

theorem psi_eq (v : Pl E) (x : v.adicCompletion E) : psi (ev v x) = (Automorphic.Tate.psi (RamanujanBound.Statement.adeleAt v x) : ℂ) := by
  obtain ⟨ξ, hξ, -⟩ := (adelic_analysis_strong_approximation E).1 (ev v x)
  obtain ⟨a, -, -, b, c⟩ := adelic_analysis_additive_character E
  have B := adelic_analysis_basis_statement E
  have e : pinf (algebraMap E (Ad E) ξ + ev v x) = mixedEmbedding E ξ := by rw [map_add, (B.alg ξ).1, (B.ev v x).1, add_zero]
  have h1 := c _ hξ.2
  rw [a, b, one_mul, e] at h1
  have h2 := Automorphic.Tate.psi_integral (z := algebraMap E (Ad E) ξ + ev v x) hξ.2
  rw [AddChar.map_add_eq_mul, Automorphic.Tate.psi_algebraMap, one_mul] at h2
  have e' : GaussianFoundations.Ideles.arch (algebraMap E (Ad E) ξ + ev v x) = mixedEmbedding E ξ := e
  rw [e', Automorphic.Tate.tr_embedding] at h2
  rw [h1, show RamanujanBound.Statement.adeleAt v x = ev v x from rfl, h2, ee, GeneralLinearForms.Proofs₂.QuadraticExtensionData.trace_mixedEmbedding₂, Real.fourierChar_apply]
  congr 1; push_cast; ring

theorem jFin_eq (v : Pl E) : (finitePlaceEmbedding v : _ →* G E r) = RamanujanBound.Statement.matrixAt v := rfl

theorem sat_ne {v : Pl E} {φ : G E r → ℂ} {b : Multiset ℂ} (hs : Sat v φ b) (h0 : φ ≠ 0) : 0 ∉ b := by
  intro hb
  obtain ⟨⟨ϖ, hϖ⟩, -, -, -, -, p⟩ := s_Ve_uniformiserAndDetCompatibility E r v
  refine h0 (funext fun g => ?_)
  have h1 := hs.2.2 ϖ hϖ r le_rfl (g * (finitePlaceEmbedding v (blockScalarDiagonal r ϖ))⁻¹)
  rw [(p φ ϖ hs.2.1 _).1, inv_mul_cancel_right] at h1
  have : b.esymm r = 0 := by
    rw [← hs.1, Multiset.esymm, Multiset.powersetCard_self]
    simpa using hb
  rw [h1, this]; simp

end GeneralLinearForms.Arcs.LocalZetaIntegralTheory
