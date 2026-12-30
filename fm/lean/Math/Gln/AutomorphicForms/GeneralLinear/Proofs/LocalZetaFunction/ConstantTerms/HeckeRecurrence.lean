import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ConstantTerms.TransposeInverse
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ConstantTerms.ElementarySymmetric
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConstantTermHeckeRecurrence₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.Proofs₂.LongWeylElement

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.AllBlockMatrixIdentities → GammaMultiplicativity.DualSatakeParametersInverse → AdelicAnalysis.St_bas → AdelicAnalysis.St_avg → ReductionTheory.St_mat → GodementJacquet.St_pol → GodementJacquet.ConstantTermModerateGrowth → GeneralLinearForms.LocalZetaFunction.HeckeKillsConstantTerm → GeneralLinearForms.LocalZetaFunction.ConstantTermVanishingExtends → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 →
    GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GeneralLinearForms.LocalZetaFunction.St_mod → GeneralLinearForms.LocalZetaFunction.ModulusWithGivenComponent → GeneralLinearForms.LocalZetaFunction.LevelIffLocalLevel → GeneralLinearForms.LocalZetaFunction.St_d1 := by
  intro hb hl hmir _ hA hm polarization_condition _ hkil hz hc _ _ _ _ _ _ _ _ k _ _ _ u m ϖ 𝔥 a hϖ h𝔥 hac ha0
  choose F1 P1 c1 hP1 hc1 hv1 he1 hX1 using fun r : Fin m => perp hb hl hm hc polarization_condition hkil u m ϖ 𝔥 a hϖ h𝔥 (r.val + 1) (by omega)
  choose F2 P2 c2 hP2 hc2 hv2 he2 hX2 using fun r : Fin m => perp hb hl hm hc polarization_condition hkil u m ϖ 𝔥 (a.map (·⁻¹)) hϖ h𝔥 (r.val + 1) (by omega)
  have hvp : ∀ F' : Fin m → MvPolynomial ℕ ℂ, (∀ r, ∀ j ∈ (F' r).vars, j ≤ m) → ∀ j ∈ (∏ r, F' r).vars, j ≤ m := by
    intro F' h j hj
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_prod _ hj)
    exact h r j hr
  refine ⟨(∏ r, F1 r) * dl m (∏ r, F2 r), ?_, ⟨m + m, Fin.addCases (motive := fun _ => ℂ[X]) P1 P2, Fin.addCases (motive := fun _ => ℂ) c1 c2,
    Fin.addCases (motive := fun _ => ℕ) (fun r => r.val + 1) (fun r => r.val + 1), Fin.addCases (motive := fun _ => ℤ) (fun _ => 1) (fun _ => -1), ?_, ?_⟩, ?_⟩
  · intro j hj
    rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hj) with h | h
    · exact (hvp F1 hv1 j h).trans m.le_succ
    · exact vars_dual_le m _ j h
  · intro r
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · simp only [Fin.addCases_left]
      exact ⟨hP1 r, hc1 r, by omega, by omega, by norm_num⟩
    · simp only [Fin.addCases_right]
      exact ⟨hP2 r, hc2 r, by omega, by omega, by norm_num⟩
  · intro β hβ h0
    rw [Fin.prod_univ_add, map_mul, ev_low m _ (hvp F1 hv1), eval_dual_eq_eval_esymm_inv m _ (hvp F2 hv2) β hβ h0, map_prod, map_prod]
    simp only [Fin.addCases_left, Fin.addCases_right]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => ?_
      rw [he1 r β hβ]
      simp only [zpow_one]
    · refine Finset.prod_congr rfl fun r _ => ?_
      rw [he2 r _ (by rw [Multiset.card_map, hβ]), prod_inv]
  · intro c Φ hΦ hq hs
    constructor
    · refine hz k u m c _ (continuous_heckeAction u _ Φ hΦ) (heckeAction_rational_invariant u _ Φ hq) fun p hp0 hp g hg => ?_
      obtain ⟨r, rfl⟩ : ∃ r : Fin m, p = r.val + 1 := ⟨⟨p - 1, by omega⟩, by simp; omega⟩
      obtain ⟨θ, h₀, hrk, hk0, hy⟩ := hX1 r Φ hΦ hq hs g hg
      have e : ct (r.val + 1) (hkH u (𝔥 ((∏ r, F1 r) * dl m (∏ r, F2 r))) Φ) g = act (𝔥 ((∏ r, F1 r) * dl m (∏ r, F2 r))) θ h₀ := by
        refine (constantTerm_finsupp_sum hA Φ hΦ _ (fun y => up m.le_succ (finitePlaceEmbedding u y)) g).trans ?_
        simp only [hy]; rfl
      rw [e, kill h𝔥 θ hrk (F1 r) _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ r)).mul_right _) hk0]; rfl
    · refine hz k u m c _ ((continuous_heckeAction u _ Φ hΦ).comp GeneralLinearForms.Proofs₂.AdelicGLUnimodular.continuous_invTranspose₅) (rational_invariant_comp_transposeInverse _ (heckeAction_rational_invariant u _ Φ hq)) fun p hp0 hp g hg => ?_
      obtain ⟨r, rfl⟩ : ∃ r : Fin m, p = r.val + 1 := ⟨⟨p - 1, by omega⟩, by simp; omega⟩
      have hΦ' : Continuous (Φ ∘ transposeInverse₃) := hΦ.comp GeneralLinearForms.Proofs₂.AdelicGLUnimodular.continuous_invTranspose₅
      obtain ⟨θ, h₀, hrk, hk0, hy⟩ := hX2 r (Φ ∘ transposeInverse₃) hΦ' (rational_invariant_comp_transposeInverse _ hq) (hmir k (m + 1) u Φ a hs ha0) g hg
      rw [hkH_comp_tinv, constantTerm_finsupp_sum hA (Φ ∘ transposeInverse₃) hΦ' _ (fun y => up m.le_succ (finitePlaceEmbedding u (transposeInverse₃ y))) g]
      simp only [hy]
      have e := congrFun (h𝔥.dual ((∏ r, F1 r) * dl m (∏ r, F2 r)) θ hrk) h₀
      have e0 : act (𝔥 (dl m ((∏ r, F1 r) * dl m (∏ r, F2 r)))) θ = 0 := by
        rw [map_mul, h𝔥.mul _ _ _ hrk, dd hc h𝔥 θ hrk, kill h𝔥 θ hrk (F2 r) _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)) hk0, act_zero]
      rw [e0] at e
      refine Eq.trans ?_ e
      show _ = Finsupp.sum _ fun y c => c * θ (transposeInverse₃ (transposeInverse₃ h₀ * y))
      simp only [invTranspose_mul₁₁, invTranspose_invTranspose₉]

end GeneralLinearForms.Proofs₂.ConstantTermHeckeRecurrence₂
