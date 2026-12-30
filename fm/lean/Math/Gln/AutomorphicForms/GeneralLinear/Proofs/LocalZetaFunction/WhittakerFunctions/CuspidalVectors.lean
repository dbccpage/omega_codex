import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCuspidalVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cusp → WhittakerRays.St_sph → WhittakerRays.St_half → St_cau → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → ClassFormIsLevelVector := by
  intro _ _ hsph hhalf hcau _ hq1 _ _ _ _ _ _ _ k _ _ _ _ f φ S M hCl hMd hLev hSat
  obtain ⟨hcf, hsame, -⟩ := id hCl
  obtain ⟨ω, hω, hAu⟩ := hcau k f φ ∅ hCl
  have hφs : φ ∈ spn ∅ φ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  have hA := hAu φ hφs
  let f' : Form k := ⟨f.n, f.pos, φ, hcf⟩
  have hE : Eigen f' := hsame.mono fun u ⟨a, _, ha⟩ => ⟨a, ha⟩
  refine ⟨fun u => if h : ∃ a, Sat u φ a then h.choose else 0, hA.1, hA.2.1, fun z => ⟨ω z, hω z, hA.2.2 z⟩, hcf.ne, ⟨hMd, hLev⟩, fun u hu => ?_⟩
  have hex := hSat u hu
  simp only [dif_pos hex]
  have hs := hex.choose_spec
  have hray := hsph k u f' _ hE hs
  refine ⟨hs, Multiset.prod_ne_zero fun h0 => (hray 0 h0).1 rfl, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := (hray z hz).1
  have hh := hhalf k u f' z (hray z hz)
  have hq : 2 ≤ q u := (hq1 k).1 u
  have hL : 0 < Real.log (q u) := Real.log_pos (by linarith)
  unfold ht at hh
  rw [div_lt_iff₀ hL] at hh
  have : Real.log ‖z‖ ≤ Real.log (q u) := by linarith
  exact (Real.log_le_log_iff (norm_pos_iff.2 hz0) (by linarith)).1 this

end GeneralLinearForms.Proofs₂.WhittakerCuspidalVectors
