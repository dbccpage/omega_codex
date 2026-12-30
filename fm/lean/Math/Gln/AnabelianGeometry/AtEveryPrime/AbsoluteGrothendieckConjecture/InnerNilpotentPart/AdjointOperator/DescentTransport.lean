import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AdjointOperator.DescentTransport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements

namespace AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ad_move_atEveryPrime {B B1 : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} {c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B} {c1 : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B1}
    {T : Module.End ℂ_[p] (c.F → ℂ_[p])} {T1 : Module.End ℂ_[p] (c1.F → ℂ_[p])} {V : Subgroup c.F}
    {r : V → (⊤ : Subgroup c1.F) → Prop} (hV : V.Normal) (hM : ClosedQuotientCorrespondenceAtEveryPrime c T V c1 T1 r) (hB : Bas p c.ρ T V)
    (hB1 : Bas p c1.ρ T1 ⊤) {l1 : (⊤ : Subgroup c1.F) →₀ ℂ_[p]} (hl : IsInnerNilpotentPart p c1.ρ T1 ⊤ l1) :
    ∃ l, IsInnerNilpotentPart p c.ρ T V l := by
  choose s hs using hM.rgt
  refine ⟨l1.mapDomain s, fun κ hκ => ?_, fun f hf hk v => ?_⟩
  · have hκ' : κ ∈ WeightHomSpan p c.ρ V 1 := Submodule.subset_span hκ
    obtain ⟨κ1, h1, e⟩ := hM.hom κ ((hB.sub 1).2 _ hκ')
    rw [finsuppEval_mapDomain, show (fun y => κ (s y)) = κ1 from funext fun y => e _ _ (hs y)]
    exact finsuppEval_eq_zero_of_mem_weightHomSpan_one hl.1 ((hM.wt 1 κ κ1 ((hB.sub 1).2 _ hκ') h1 e).mp hκ')
  · have st : ∀ f ∈ quotientPolynomialFunctions p V 3, ∀ f1 ∈ quotientPolynomialFunctions p (⊤ : Subgroup c1.F) 3, (∀ v y, r v y → f v = f1 y) → ∀ v y, r v y →
        (T - adjointDualOperator p ((l1.mapDomain s).mapDomain Subtype.val)) f v = (T1 - adjointDualOperator p (l1.mapDomain Subtype.val)) f1 y := by
      intro f hf f1 hf1 e v y hr
      simp only [LinearMap.sub_apply, Pi.sub_apply]
      rw [hM.nat 3 f hf.1 f1 hf1.1 e v y hr, ad_map, ad_map, finsuppEval_mapDomain]
      congr 2
      funext u
      exact congrArg₂ (· - ·) (e _ _ (hM.mul _ _ _ _ (hs u) hr)) (e _ _ (hM.mul _ _ _ _ hr (hs u)))
    obtain ⟨f1, p1, k1, e⟩ := hM.pol 3 f hf hk
    obtain ⟨y, hy⟩ := hM.lft v
    have a0 : f ∈ quotientPolynomialFunctions p V 3 := ⟨hf, hk⟩
    have b0 : f1 ∈ quotientPolynomialFunctions p (⊤ : Subgroup c1.F) 3 := ⟨p1, k1⟩
    have a1 := ad_D hV hB ((l1.mapDomain s).mapDomain Subtype.val) a0
    have b1 := ad_D inferInstance hB1 (l1.mapDomain Subtype.val) b0
    have a2 := ad_D hV hB ((l1.mapDomain s).mapDomain Subtype.val) a1
    have b2 := ad_D inferInstance hB1 (l1.mapDomain Subtype.val) b1
    have e1 := st _ a0 _ b0 e
    have e2 := st _ a1 _ b1 e1
    have e3 := st _ a2 _ b2 e2
    have z := hl.2 f1 p1 k1 y
    rw [fallingFactorialOperator_three_apply] at z ⊢
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at z ⊢
    rw [e1 v y hy, e2 v y hy, e3 v y hy]
    exact z

theorem ad_top_atEveryPrime {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) : IsOpenNormalOverCuspsAtEveryPrime c ⊤ := ⟨inferInstance, isOpen_univ, le_top⟩

theorem depthThreeInnerOfUniform_of_steps_atEveryPrime (hBAS : BasicProperties₂AtEveryPrime p) (hsurfaceSubgroups : OpenSubgroupSurfaceQuotientAtEveryPrime p) (hLEV : LevelPropertiesAtEveryPrime p) (hautStabilisers : TransportStatementAtEveryPrime p) (hweightOneOrth : OrthogonalWeightOneEigenvectorsAtEveryPrime p)
    (hALG : AlgebraicStepAtEveryPrime p) : DepthThreeInnerOfUniformAtEveryPrime p := by
  intro B c T hU hT
  have ex : ∀ V : Subgroup c.F, ∃ l : V →₀ ℂ_[p], IsOpenNormalOverCuspsAtEveryPrime c V → IsInnerNilpotentPart p c.ρ T V l := by
    intro V
    by_cases hV : IsOpenNormalOverCuspsAtEveryPrime c V
    swap
    · exact ⟨0, fun h => absurd h hV⟩
    obtain ⟨V', hV', hle, hd⟩ := (hLEV B c).2 V hV 4
    obtain ⟨B1, c1, T1, r, hM, hU1⟩ := hautStabilisers B c T hT V' hV'
    have hg := hM.idx
    obtain ⟨l1, hl1⟩ := hALG B1 c1 T1 hM.sen hM.one (by omega)
      (hweightOneOrth B1 c1 T1 hM.sen hM.one (hU1 hU) (by omega))
    obtain ⟨l, hl⟩ := ad_move_atEveryPrime hV'.1 hM (hBAS B c T hT V' hV') (hBAS B1 c1 T1 hM.sen ⊤ (ad_top_atEveryPrime c1)) hl1
    exact ⟨_, fun _ => ad_down hle hV.1 hV'.1 hV'.2.1 hV.2.2 (hBAS B c T hT V hV) hl⟩
  choose l hl using ex
  have un : ∀ V : Subgroup c.F, IsOpenNormalOverCuspsAtEveryPrime c V → ∀ l' : V →₀ ℂ_[p], IsInnerNilpotentPart p c.ρ T V l' → ∀ φ ∈ HomsKillingCusps p V,
      pv p l' φ = pv p (l V) φ := by
    intro V hV l' hl' φ hφ
    obtain ⟨g, α, β, hS, hg⟩ := (hsurfaceSubgroups B c).1 V hV
    have : V.index ≠ 0 := by
      have := Subgroup.quotient_finite_of_isOpen V hV.2.1
      exact Subgroup.index_ne_zero_of_finite
    exact ad_uniq hV.1 (hBAS B c T hT V hV) hS (by omega) (hl V hV) hl' hφ
  refine ⟨l, fun V h1 h2 h3 => ⟨hl V ⟨h1, h2, h3⟩, un V ⟨h1, h2, h3⟩⟩, fun V V' h h1 h2 h3 h4 φ hφ => ?_⟩
  have hV : IsOpenNormalOverCuspsAtEveryPrime c V := ⟨h1, Subgroup.isOpen_mono h h3, h4.trans h⟩
  rw [← un V hV _ (ad_down h h1 h2 h3 hV.2.2 (hBAS B c T hT V hV) (hl V' ⟨h2, h3, h4⟩)) φ hφ, finsuppEval_mapDomain]

end

end AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
