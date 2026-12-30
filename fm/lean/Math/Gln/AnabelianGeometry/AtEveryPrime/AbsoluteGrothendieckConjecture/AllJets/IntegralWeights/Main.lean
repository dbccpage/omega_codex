import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.IntegralWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.IntegralWeights.IntegralEigenvalues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.IntegralWeights.JetFunctionals

namespace AbsoluteGrothendieck.DepthThreeToAllJets.IntegralWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules Matrix Module
open AbsoluteGrothendieck.SenOperatorOnFunctions (ac TotalDegreeBelow)
open AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem freeJetWeightsIntegral_holds_atEveryPrime : FreeJetWeightsIntegralAtEveryPrime p := by
  intro B c hc M t n ζ k m π H A Θ J hM
  obtain ⟨hπ, hH, hG, -, hA, he, hΘ, -⟩ := hM
  refine ⟨_, wp_int p Θ fun μ l hl hμ => ?_⟩
  obtain ⟨T, hT⟩ := SenOperatorOnFunctions.SenOperatorExistence.ext_main_atEveryPrime p c.hyp.1.1 c.F (ac p c.ρ)
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  have ho := wp_C_op_atEveryPrime M n
  obtain ⟨-, -, -, -, -, -, -, -, polarization_condition, hsub⟩ := FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds_atEveryPrime p _ _ _ hC _ ho.1 ho.2.1
  obtain ⟨S, hS⟩ := hsub (TotalDegreeBelow (k + 1))
  have hm : ∀ f, f ∈ S ↔ f ∈ FirstOrderJetsCompleteCurves.CuspQuotientBidegreeFunctionals p c.ρ (wp_C_atEveryPrime M n) (TotalDegreeBelow (k + 1)) := fun f => by rw [← hS]; rfl
  obtain ⟨hF, S1, hS1, hS1e⟩ := FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim_atEveryPrime p _ _ _ hC T hT _ ho.1 ho.2.1 (k + 1 + 1)
  have : FiniteDimensional ℂ_[p] S := Submodule.finiteDimensional_of_le (S₂ := S1) fun f hf => by
    rw [← SetLike.mem_coe, hS1e]; exact polarization_condition _ ((hm f).1 hf)
  obtain ⟨R, w, L, -, h1, -⟩ := FirstOrderJetsCompleteCurves.U.directionalLeibnizRule_holds_atEveryPrime p _ _ _ hC T hT _ ho.1 ho.2.1 (k + 1)
  have hTS : ∀ f ∈ S, T f - μ • f ∈ S := fun f hf =>
    S.sub_mem ((hm _).2 (h1 _ le_rfl f ((hm f).1 hf)).1) (S.smul_mem _ hf)
  obtain ⟨K, hK, hKs⟩ := exists_open_subgroup_stabilizing_atEveryPrime hC M.opn
  let Z : Submodule ℂ_[p] (c.F → ℂ_[p]) := S ⊓ LinearMap.ker (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : M.V → c.F))
  have hf := (hm _).2 (jetFunctional_mem_bidegreeFunctionals_atEveryPrime M π hπ l)
  obtain ⟨g, g1, g2, g3⟩ := wp_lift (T - μ • 1) S Z inf_le_left (fun z hz => ⟨hTS z hz.1, funext fun v => by
      have h0 : ∀ y ∈ (M.V : Set c.F), z y = 0 := fun y hy => congrFun hz.2 ⟨y, hy⟩
      show T z v - μ • z v = 0
      rw [derivative_eq_zero_on_stable_set_atEveryPrime hC.1.1 hT (hF z (polarization_condition _ ((hm z).1 hz.1))).1 hK hKs h0 v v.2, h0 v v.2, smul_zero, sub_zero]⟩) hf
    (fun h => hl (wp_inj_atEveryPrime M π hπ l fun y hy => congrFun h.2 ⟨y, hy⟩)) ⟨hTS _ hf, funext fun v => by
      show T (wp_f_atEveryPrime M π l) v - μ • wp_f_atEveryPrime M π l v = 0
      rw [wp_T_atEveryPrime M π hT hπ hH hG hA he hΘ l v.2, hμ, map_smul, Pi.smul_apply, sub_self]⟩
  exact wp_eig_atEveryPrime hc hT ho _ g ((hm g).1 g1) g2 μ (sub_eq_zero.1 g3)

end

end AbsoluteGrothendieck.DepthThreeToAllJets.IntegralWeights
