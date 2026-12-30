import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.IntegralWeights.JetFunctionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.IntegralWeights.IntegralEigenvalues

namespace AbsoluteGrothendieck.DepthThreeToAllJets.IntegralWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules Matrix Module
open AbsoluteGrothendieck.SenOperatorOnFunctions (ac TotalDegreeBelow)
open AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem wp_int {I : Type} [Fintype I] [DecidableEq I] (Θ : I → I → ℂ_[p])
    (h : ∀ (μ : ℂ_[p]) (l : I → ℂ_[p]), l ≠ 0 → l ᵥ* Matrix.of Θ = μ • l → ∃ k : ℤ, μ = k) :
    HasIntegralWeights p Θ (finrank ℂ_[p] (I → ℂ_[p])) := by
  rw [HasIntegralWeights, eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (TT p Θ), iSup_le_iff]
  intro μ x hx
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hx
  by_cases hi : Function.Injective (TT p Θ - μ • (1 : Module.End ℂ_[p] (I → ℂ_[p])))
  · rw [Module.End.pow_apply] at hx
    rw [hi.iterate _ (hx.trans (Function.iterate_fixed (map_zero _) _).symm)]
    exact zero_mem _
  · rw [injective_iff_map_eq_zero] at hi
    push Not at hi
    obtain ⟨z, h1, h2⟩ := hi
    obtain ⟨l, h3, h4⟩ := exists_vecMul_eq_zero_iff.2 (exists_mulVec_eq_zero_iff.1
      (⟨z, h2, by simpa [TT, sub_mulVec, smul_mulVec] using h1⟩ :
        ∃ v ≠ 0, (Matrix.of Θ - μ • (1 : Matrix I I ℂ_[p])) *ᵥ v = 0))
    obtain ⟨k, rfl⟩ := h μ l h3 (by simpa [vecMul_sub, vecMul_smul, sub_eq_zero] using h4)
    refine Submodule.subset_span ⟨k, ?_⟩
    rw [show (k : Module.End ℂ_[p] (I → ℂ_[p])) = (k : ℂ_[p]) • 1 by
      rw [Int.cast_smul_eq_zsmul, zsmul_one]]
    exact hx

theorem freeJetWeightsIntegral_holds : FreeJetWeightsIntegral p := by
  intro B c hc M t n ζ k m π H A Θ J hM
  obtain ⟨hπ, hH, hG, -, hA, he, hΘ, -⟩ := hM
  refine ⟨_, wp_int p Θ fun μ l hl hμ => ?_⟩
  obtain ⟨T, hT⟩ := SenOperatorOnFunctions.SenOperatorExistence.ext_main p c.hyp.1.1 c.F (ac p c.ρ)
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds p B c
  have ho := wp_C_op M n
  obtain ⟨-, -, -, -, -, -, -, -, polarization_condition, hsub⟩ := FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds p _ _ _ hC _ ho.1 ho.2.1
  obtain ⟨S, hS⟩ := hsub (TotalDegreeBelow (k + 1))
  have hm : ∀ f, f ∈ S ↔ f ∈ FirstOrderJetsCompleteCurves.CuspQuotientBidegreeFunctionals p c.ρ (wp_C M n) (TotalDegreeBelow (k + 1)) := fun f => by rw [← hS]; rfl
  obtain ⟨hF, S1, hS1, hS1e⟩ := FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim p _ _ _ hC T hT _ ho.1 ho.2.1 (k + 1 + 1)
  have : FiniteDimensional ℂ_[p] S := Submodule.finiteDimensional_of_le (S₂ := S1) fun f hf => by
    rw [← SetLike.mem_coe, hS1e]; exact polarization_condition _ ((hm f).1 hf)
  obtain ⟨R, w, L, -, h1, -⟩ := FirstOrderJetsCompleteCurves.U.directionalLeibnizRule_holds p _ _ _ hC T hT _ ho.1 ho.2.1 (k + 1)
  have hTS : ∀ f ∈ S, T f - μ • f ∈ S := fun f hf =>
    S.sub_mem ((hm _).2 (h1 _ le_rfl f ((hm f).1 hf)).1) (S.smul_mem _ hf)
  obtain ⟨K, hK, hKs⟩ := exists_open_subgroup_stabilizing hC M.opn
  let Z : Submodule ℂ_[p] (c.F → ℂ_[p]) := S ⊓ LinearMap.ker (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : M.V → c.F))
  have hf := (hm _).2 (jetFunctional_mem_bidegreeFunctionals M π hπ l)
  obtain ⟨g, g1, g2, g3⟩ := wp_lift (T - μ • 1) S Z inf_le_left (fun z hz => ⟨hTS z hz.1, funext fun v => by
      have h0 : ∀ y ∈ (M.V : Set c.F), z y = 0 := fun y hy => congrFun hz.2 ⟨y, hy⟩
      show T z v - μ • z v = 0
      rw [derivative_eq_zero_on_stable_set hC.1.1 hT (hF z (polarization_condition _ ((hm z).1 hz.1))).1 hK hKs h0 v v.2, h0 v v.2, smul_zero, sub_zero]⟩) hf
    (fun h => hl (wp_inj M π hπ l fun y hy => congrFun h.2 ⟨y, hy⟩)) ⟨hTS _ hf, funext fun v => by
      show T (wp_f M π l) v - μ • wp_f M π l v = 0
      rw [wp_T M π hT hπ hH hG hA he hΘ l v.2, hμ, map_smul, Pi.smul_apply, sub_self]⟩
  exact wp_eig hc hT ho _ g ((hm g).1 g1) g2 μ (sub_eq_zero.1 g3)
end
end AbsoluteGrothendieck.DepthThreeToAllJets.IntegralWeights
