import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.TowersAgreeOnCurve
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.SameClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.ZeroExistenceChainRule

namespace AbsoluteGrothendieck.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_derivation_ne_zero_of_nonconstant₂_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    ∃ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 ∧ ∀ u ∈ T.M V, (∀ c, u ≠ algebraMap (Qb p) T.KK c) → Dx u ≠ 0 := by
  have := (h.h.gal X A T.toPre0AtEveryPrime V hV).1
  obtain ⟨Dx, h1, h2⟩ := (h.h.om X A T V hV).2
  refine ⟨Dx, h1, fun u hu hc h0 => ?_⟩
  have h3 : ResiduesAndForms.C.Res.dx (Qb p) (T.M V) ⟨u, hu⟩ = 0 := Subtype.ext ((h2 ⟨u, hu⟩).symm.trans h0)
  obtain ⟨c, h4⟩ := FunctionFieldAdelesRiemannRoch.exists_const_of_dx_eq_zero h3
  exact hc c (congrArg Subtype.val h4)

theorem form_div_derivation_eq_two_towers_atEveryPrime (h : InAtEveryPrime p) (M : ModAtEveryPrime X) (hf : M.IsFull) {n : ℕ} (G : GaussField₂ p n) (T T' : PreAtEveryPrime A)
    (io : T.KK →+* G.CC) (io' : T'.KK →+* G.CC) (q q' : G.De → X.F) (hP : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q)
    (hP' : IsPtAtEveryPrime T'.toPre0AtEveryPrime M.V G io' q') (hE : G.hy (fun δ => M.ab (q δ)) = G.hy (fun δ => M.ab (q' δ)))
    (h2 : TwoAtEveryPrime T.toPre0AtEveryPrime M.V) :
    ∃ (u : T.KK) (u' : T'.KK) (Dx : Derivation (Qb p) T.KK T.KK) (Dx' : Derivation (Qb p) T'.KK T'.KK),
      u ∈ T.M M.V ∧ u' ∈ T'.M M.V ∧ (∀ c, u ≠ algebraMap (Qb p) T.KK c) ∧ io u = io' u' ∧ Dx T.x = 1 ∧
      Dx' T'.x = 1 ∧ Dx u ≠ 0 ∧ Dx' u' ≠ 0 ∧ ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ WeightOneHomomorphismsAtEveryPrime A M.V →
        T.IsFormOfHomomorphism M.V w g → T'.IsFormOfHomomorphism M.V w g' → io (g / Dx u) = io' (g' / Dx' u') := by
  have hV := M.ex.1
  obtain ⟨α, β, hα, hαβ⟩ := exists_factors_of_same_class_atEveryPrime h.h h.span h.finL M hf G T T' io io' q q' hP hP' hE
  obtain ⟨g1, ⟨w1, hw1, ho1⟩, g2, ⟨w2, hw2, ho2⟩, hli⟩ := h2
  obtain ⟨g1', ho1'⟩ := exists_characterDifferential_atEveryPrime h.h.gal h.h.om T' hV hw1
  obtain ⟨g2', ho2'⟩ := exists_characterDifferential_atEveryPrime h.h.gal h.h.om T' hV hw2
  have hg2 : g2 ≠ 0 := by simpa using hli.ne_zero 1
  have e1 := hαβ w1 g1 g1' hw1 ho1 ho1'
  have e2 := hαβ w2 g2 g2' hw2 ho2 ho2'
  have hn : io g2 * α ≠ 0 := mul_ne_zero ((map_ne_zero io).mpr hg2) hα
  have hβ : β ≠ 0 := fun h0 => hn (by rw [e2, h0, mul_zero])
  have hg2' : io' g2' ≠ 0 := fun h0 => hn (by rw [e2, h0, zero_mul])
  have hc : ∀ c, g1 / g2 ≠ algebraMap (Qb p) T.KK c := fun c h0 => by
    rw [div_eq_iff hg2] at h0
    have := LinearIndependent.pair_iff.mp hli 1 (-c) (by
      rw [h0, one_smul, neg_smul, Algebra.smul_def]
      ring)
    exact one_ne_zero this.1
  have hu : io (g1 / g2) = io' (g1' / g2') := by
    rw [map_div₀, map_div₀, div_eq_div_iff ((map_ne_zero io).mpr hg2) hg2']
    apply mul_right_cancel₀ hα
    apply mul_right_cancel₀ hβ
    linear_combination (io' g2' * β) * e1 - (io' g1' * β) * e2
  have hc' : ∀ c, g1' / g2' ≠ algebraMap (Qb p) T'.KK c := fun c h0 =>
    hc c (io.injective (by rw [hu, h0, hP.1, hP'.1]))
  have hm : ∀ T : PreAtEveryPrime A, ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A M.V, ∀ g, T.IsFormOfHomomorphism M.V w g → g ∈ T.M M.V := fun T w hw g hg =>
    characterDifferential_mem_atEveryPrime h.h.gal h.h.om T hV hw hg
  have hu1 : g1 / g2 ∈ T.M M.V := div_mem (hm T _ hw1 _ ho1) (hm T _ hw2 _ ho2)
  have hu2 : g1' / g2' ∈ T'.M M.V := div_mem (hm T' _ hw1 _ ho1') (hm T' _ hw2 _ ho2')
  obtain ⟨Dx, hx, hD⟩ := exists_derivation_ne_zero_of_nonconstant₂_atEveryPrime h T hV
  obtain ⟨Dx', hx', hD'⟩ := exists_derivation_ne_zero_of_nonconstant₂_atEveryPrime h T' hV
  refine ⟨_, _, Dx, Dx', hu1, hu2, hc, hu, hx, hx', hD _ hu1 hc, hD' _ hu2 hc', fun w g g' hw hg hg' => ?_⟩
  obtain ⟨L, x0, F, hL, D, hxL, hxL', hDL, ⟨k, hk⟩, hch⟩ := chain_rule_two_towers₂_atEveryPrime h T.toPre0AtEveryPrime T'.toPre0AtEveryPrime G hP hP' Dx hx Dx' hx' hu
  have e3 := pullback_mul_derivation_eq_of_same_class_atEveryPrime h.h h.span M hf G T T' io io' q q' hP hP' hE L x0 F hL D hxL hxL' hDL hw hg hg' k
  have e4 := hch k
  have hI : io (Dx (g1 / g2)) ≠ 0 := (map_ne_zero io).mpr (hD _ hu1 hc)
  rw [map_div₀ io g, map_div₀ io' g', div_eq_div_iff hI ((map_ne_zero io').mpr (hD' _ hu2 hc'))]
  apply mul_right_cancel₀ hk
  linear_combination (io' (Dx' (g1' / g2'))) * e3 - io' g' * e4

end

end AbsoluteGrothendieck.W82.Eg
