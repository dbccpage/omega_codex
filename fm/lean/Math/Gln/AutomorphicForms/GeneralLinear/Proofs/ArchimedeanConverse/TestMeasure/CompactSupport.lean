import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.CompactModuloUnipotent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (infinite_component_eq_one_of_near_zero)
open GeneralLinearForms.Proofs₂.ConverseTestMeasure (cv act_convolution whittakerType_act lev_le cS_spec)

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_f1 → SymmetricFunctions.LocalIwasawaDecomposition₃ → WhittakerDiagonalLocalInvariance → RamifiedOperatorDualSide := by
  intro B hf hiw hjq k _ _ _ _ m S u₀ δ ϖ₀ M X χ M₁ μc M' U μX hu mx cut mean Λ hT hL
  have hc := B.cmp k m
  have hΦ : ∀ x ∈ X, ∀ g, act (cv μX μc) Λ (g * uh x) = χ x * act (cv μX μc) Λ g := by
    rw [act_convolution]
    exact mean.2.2 _ (cut.2.2.2.2 Λ (lev_le mx.md.2 hL)).1
  have PT : IsPartialWhittakerType 1 S 0 (act (cv μX μc) Λ) := whittakerType_act hT _
  have e : (fun h => act μX (act μc Λ) (wl (m + 1) * transposeInverse₃ (uh (EisensteinSums.cS S h)))) = fun h => act (cv μX μc) Λ (TT (EisensteinSums.cS S h)) := by rw [act_convolution]; rfl
  rw [e]
  refine ⟨fun g h hgh => by rw [cS_eq hc S hgh], fun y g hy hS => ?_, ⟨M₁, mx.md.1, fun y g hy => ?_⟩, ?_⟩
  · show act (cv μX μc) Λ (TT (EisensteinSums.cS S (y * g))) = _ * act (cv μX μc) Λ (TT (EisensteinSums.cS S g))
    rw [cS_l hc S hS, TT_l, PT _ _ (((B.mat (Ad k) (m + 1)).z0 _).2.1.1 (rho_uni B.mat y hy).1) (on_rho B.mat hS), (rho_uni B.mat y hy).2]
    congr 2
    simp
  · show act (cv μX μc) Λ (TT (EisensteinSums.cS S (g * y))) = act (cv μX μc) Λ (TT (EisensteinSums.cS S g))
    rw [cS_r hc S ⟨infinite_component_eq_one_of_near_zero hy, hy.2.1⟩, TT_mul, hΦ _ (mx.lev _ (near_transposeInverse B hy)).1, (mx.lev _ (near_transposeInverse B hy)).2, one_mul]
  · have loc : ∀ v : Pl k, ∃ C : Set (GL (Fin m) (v.adicCompletion k)), v ∈ S → IsCompact C ∧ ∀ h : G k m, act (cv μX μc) Λ (TT h) ≠ 0 → ∃ y j, Uni y ∧ j ∈ C ∧ gv v h = y * j := by
      intro v
      by_cases hv : v ∈ S
      · obtain ⟨C, h1, h2⟩ := localK B hf hiw hjq hv mx (cv μX μc) hT hL hΦ
        exact ⟨C, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨∅, fun h => absurd h hv⟩
    choose Cv hCv using loc
    obtain ⟨C, c1, c2⟩ := asm B S Cv fun v hv => (hCv v hv).1
    refine ⟨C, c1, fun g hg => c2 g fun v hv => ?_⟩
    obtain ⟨y, j, a1, a2, a3⟩ := (hCv v hv).2 _ hg
    rw [(cS_spec hc S g).2, if_pos hv] at a3
    exact ⟨y, j, a1, a2, a3⟩

end GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
