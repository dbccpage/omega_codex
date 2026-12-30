import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsLemma.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SmoothedCuspForms.SmoothedTwists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SmoothedTwistedCuspForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k] {M : (Ad k)ˣ} {α : G k m → ℝ}

theorem satake_cv (hb : St_base) (h1 : KernelsHeckeCharacters.KernelConvolutionProperties) (hK : KernelsHeckeCharacters.Ker M α) {F : G k m → ℂ} (hF : Continuous F) (v : Pl k)
    (hM : ‖pv v M.val‖ = 1) {a : Multiset ℂ} (h : Sat v F a) : Sat v (cv α F) a := by
  have H := h1 k m M α F hK hF
  refine ⟨h.1, fun x hx g => H.2.1 _ g (GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition.near_finEmbed_of_mem_maximalCompact (hb.bas k) (hb.cmp k m) v M hM x hx), fun ϖ hϖ i hi g => ?_⟩
  rw [← H.2.2.2.2.2 v ϖ hϖ i hi h.2.1]
  have e : hecke v (blockScalarDiagonal i ϖ) F = ((√(q v) : ℂ) ^ (i * (m - i)) * a.esymm i) • F := funext fun g => h.2.2 ϖ hϖ i hi g
  rw [e, convolution_smul₂]; rfl
end

theorem smoothedEigenformTwists_of_rapidDecay : ConverseTheoremPreliminaries.St_base → St_ht → St_ht2 → KernelsHeckeCharacters.KernelConvolutionProperties → SmoothedCuspidalRapidDecay → RapidDecayStability → SmoothedEigenformTwists := by
  intro hb ht ht2 h1 hgd hrd k _ _ _ m h φ hφ M α y hP hM hK
  obtain ⟨η, hη, descentField1, -⟩ := (hb.chr k).1 ⟨m, h, φ, hφ⟩
  replace descentField1 : ∀ z g, φ (blockScalarDiagonal m z * g) = η z * φ g := descentField1
  have hl := hb.ln k
  set c : ℂ := -(y.re : ℂ) with hc
  have c0 : Continuous (tw y φ) := tw_cont hb y hφ.cont
  have H0 := h1 k m M α _ hK c0
  have H1 := h1 k m M α _ hK H0.1
  have cu0 : IsCuspidalFunction₂ (tw y φ) := cu_tw_of_cu hb y ((hb.cusp k m φ).1 hφ)
  obtain ⟨r, mg0⟩ := exists_hasModerateGrowthOfOrder_tw hb ht ht2 y hφ.cont hφ.bdd
  have mg1 := (hgd k m r M α _ h hK mg0).1
  have rd2 : IsRapidlyDecreasingOnBands (cv α (cv α (tw y φ))) := (hgd k m r M α _ h hK mg1).2 (H0.2.2.1 cu0)
  have rde : IsRapidlyDecreasingOnBands (tw c (cv α (cv α (tw y φ)))) := (hrd k m _ rd2).2.1 c
  have cen : ∀ z g, tw c (cv α (cv α (tw y φ))) (blockScalarDiagonal m z * g) =
      (η * ch hl m y * ch hl m c) z * tw c (cv α (cv α (tw y φ))) g := fun z g =>
    tw_cen hb c (cv_dia_mul (cv_dia_mul (tw_cen hb y (descentField1 z)))) g
  have hω : IsChar (η * ch hl m y * ch hl m c) := isChar_mul_ch_mul_ch_neg_re hl m y hη
  have hE := hP.and (eventually_norm_pv_eq_one_of_md hb hM)
  have hfin := Filter.eventually_cofinite.1 hE
  have hS : ∀ v ∉ (hfin.toFinset : Set (Pl k)), (∃ a, Sat v φ a) ∧ ‖pv v M.val‖ = 1 := fun v hv => by
    by_contra hn; exact hv (by simpa using hn)
  refine ⟨hfin.toFinset, fun v => if hv : ∃ a, Sat v φ a then
      ((hv.choose.map (· * exp (-y * Real.log (q v)))).map (· * exp (-c * Real.log (q v)))) else 0,
    η * ch hl m y * ch hl m c, hω, ?_⟩
  show ModerateGrowthLevelVector _ _ _ (tw c (cv α (cv α (tw y φ))))
  refine ⟨⟨tw_cont hb c H1.1, ?_⟩, ⟨cu_tw_of_cu hb c (H1.2.2.1 (H0.2.2.1 cu0)), cen, fun v hv => ?_⟩,
    ⟨M, hM, tw_lev hb c H1.2.1⟩, rde⟩
  · obtain ⟨C, hC⟩ := ((hrd k m _ rde).2.2.2 h fun z g => by rw [cen, norm_mul, hω.abs, one_mul]).1
    exact ⟨C, fun g => by simpa using hC g⟩
  · obtain ⟨hv1, hv2⟩ := hS v hv
    simp only [dif_pos hv1]
    exact tw_sat hb v c (satake_cv hb h1 hK H0.1 v hv2 (satake_cv hb h1 hK c0 v hv2 (tw_sat hb v y hv1.choose_spec)))

end GeneralLinearForms.GodementJacquet.SmoothedTwistedCuspForms
