import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.TowersAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.CuspClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.ZeroNotConstant

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_derivation_ne_zero_of_nonconstant₃_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    ∃ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 ∧ ∀ u ∈ T.M V, (∀ c, u ≠ algebraMap (Qb p) T.KK c) → Dx u ≠ 0 := by
  have := (h.h.gal X A T.toPre0AtEveryPrime V hV).1
  obtain ⟨Dx, h1, h2⟩ := (h.h.om X A T V hV).2
  refine ⟨Dx, h1, fun u hu hc h0 => ?_⟩
  have h3 : ResiduesAndForms.C.Res.dx (Qb p) (T.M V) ⟨u, hu⟩ = 0 := Subtype.ext ((h2 ⟨u, hu⟩).symm.trans h0)
  obtain ⟨c, h4⟩ := FunctionFieldAdelesRiemannRoch.exists_const_of_dx_eq_zero h3
  exact hc c (congrArg Subtype.val h4)

theorem form_div_derivation_eq_at_common_point_atEveryPrime (h : InAtEveryPrime p) (M : ModAtEveryPrime X) (hf : M.IsFull) {n : ℕ} (G : GaussField₂ p n) (T T' : PreAtEveryPrime A)
    (io : T.KK →+* G.CC) (io' : T'.KK →+* G.CC) (q q' : G.De → X.F) (hP : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q)
    (hP' : IsPtAtEveryPrime T'.toPre0AtEveryPrime M.V G io' q') (hE : G.hy (fun δ => M.ab (q δ)) = G.hy (fun δ => M.ab (q' δ)))
    (h2 : TwoAtEveryPrime T.toPre0AtEveryPrime M.V) :
    ∃ (u : T.KK) (u' : T'.KK) (Dx : Derivation (Qb p) T.KK T.KK) (Dx' : Derivation (Qb p) T'.KK T'.KK),
      u ∈ T.M M.V ∧ u' ∈ T'.M M.V ∧ (∀ c, u ≠ algebraMap (Qb p) T.KK c) ∧ io u = io' u' ∧ Dx T.x = 1 ∧
      Dx' T'.x = 1 ∧ Dx u ≠ 0 ∧ Dx' u' ≠ 0 ∧ ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ WeightOneHoms₄AtEveryPrime A M.V →
        T.IsDifferentialFormOf₂ M.V w g → T'.IsDifferentialFormOf₂ M.V w g' → io (g / Dx u) = io' (g' / Dx' u') := by
  have hV := M.ex.1
  obtain ⟨α, β, hα, hαβ⟩ := exists_common_factors_of_same_class_atEveryPrime h.h h.span h.finL M hf G T T' io io' q q' hP hP' hE
  obtain ⟨g1, ⟨w1, hw1, ho1⟩, g2, ⟨w2, hw2, ho2⟩, hli⟩ := h2
  obtain ⟨g1', ho1'⟩ := exists_Om_atEveryPrime h.h.gal h.h.om T' hV hw1
  obtain ⟨g2', ho2'⟩ := exists_Om_atEveryPrime h.h.gal h.h.om T' hV hw2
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
  have hm : ∀ T : PreAtEveryPrime A, ∀ w ∈ WeightOneHoms₄AtEveryPrime A M.V, ∀ g, T.IsDifferentialFormOf₂ M.V w g → g ∈ T.M M.V := fun T w hw g hg =>
    mem_M_of_Om₂_atEveryPrime h.h.gal h.h.om T hV hw hg
  have hu1 : g1 / g2 ∈ T.M M.V := div_mem (hm T _ hw1 _ ho1) (hm T _ hw2 _ ho2)
  have hu2 : g1' / g2' ∈ T'.M M.V := div_mem (hm T' _ hw1 _ ho1') (hm T' _ hw2 _ ho2')
  obtain ⟨Dx, hx, hD⟩ := exists_derivation_ne_zero_of_nonconstant₃_atEveryPrime h T hV
  obtain ⟨Dx', hx', hD'⟩ := exists_derivation_ne_zero_of_nonconstant₃_atEveryPrime h T' hV
  refine ⟨_, _, Dx, Dx', hu1, hu2, hc, hu, hx, hx', hD _ hu1 hc, hD' _ hu2 hc', fun w g g' hw hg hg' => ?_⟩
  obtain ⟨L, x0, F, hL, D, hxL, hxL', hDL, ⟨k, hk⟩, hch⟩ := chain_rule_at_points_of_two_towers_atEveryPrime h T.toPre0AtEveryPrime T'.toPre0AtEveryPrime G hP hP' Dx hx Dx' hx' hu
  have e3 := pullback_mul_deriv_eq_of_same_class_atEveryPrime h.h h.span M hf G T T' io io' q q' hP hP' hE L x0 F hL D hxL hxL' hDL hw hg hg' k
  have e4 := hch k
  have hI : io (Dx (g1 / g2)) ≠ 0 := (map_ne_zero io).mpr (hD _ hu1 hc)
  rw [map_div₀ io g, map_div₀ io' g', div_eq_div_iff hI ((map_ne_zero io').mpr (hD' _ hu2 hc'))]
  apply mul_right_cancel₀ hk
  linear_combination (io' (Dx' (g1' / g2'))) * e3 - io' g' * e4

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Eg

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ultrafilterTowerDatumConstant_of_in₃_atEveryPrime (h : InAtEveryPrime p) : UltrafilterTowerDatumConstantAtEveryPrime p := by
  classical
  intro X A M T 𝒰 Q hf hev
  have hV := M.ex.1
  obtain ⟨z, hz⟩ := ((h.h.ex.2.2.2 X).2.2 M).2.2.1 A hf
  obtain ⟨XX, hXX⟩ := (h.h.cl X M z).2.2.2.1
  have h1 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ x ∈ (XX : Set z.G.CC), Q N ∧ TwoAtEveryPrime (T N).toPre0AtEveryPrime M.V ∧
      ∃ (io : (T N).KK →+* z.G.CC) (q : z.G.De → X.F), IsPtAtEveryPrime (T N).toPre0AtEveryPrime M.V z.G io q ∧
        z.eta x = - z.G.hy fun δ => M.ab (q δ) := hev.mono fun N ⟨a1, a2⟩ => by
    obtain ⟨x, io, q, b1, b2, b3⟩ := exists_class_isPt_eta_eq_neg₂_atEveryPrime h (T N) z hf hz a2
    obtain ⟨x0, c1, c2⟩ := hXX.2.2 x b1
    exact ⟨x0, c1, a1, a2, io, q, b2, (((h.h.cl X M z).2.2.2.2.2.2.1 x0).2.2.2.1 x c2).2.symm.trans b3⟩
  obtain ⟨x0, -, h2⟩ := (Ultrafilter.eventually_exists_mem_iff XX.finite_toSet).mp h1
  obtain ⟨N0, hQ0, -, io0, q0, hP0, he0⟩ := h2.exists
  refine ⟨N0, hQ0, h2.mono fun N ⟨_, h3, io1, q1, hP1, he1⟩ n G τ q' hτ => ?_⟩
  obtain ⟨u, u', Dx, Dx', hu, hu', hc, heu, hx, hx', hD, hD', hs⟩ := form_div_derivation_eq_at_common_point_atEveryPrime h M hf z.G (T N) (T N0) io1 io0 q1 q0
    hP1 hP0 (neg_injective (he1.symm.trans he0)) h3
  obtain ⟨io, q, hP, htr⟩ := exists_isPt_along_common_subfield₃_atEveryPrime h (T N).toPre0AtEveryPrime (T N0).toPre0AtEveryPrime hV z.G G io1 io0 hP1.1 hP0.1 hu hu' hc heu hτ
  refine ⟨io, q, hP, fun c hw k => ?_⟩
  obtain ⟨g, hg⟩ := exists_Om_atEveryPrime h.h.gal h.h.om (T N) hV hw
  obtain ⟨g0, hg0⟩ := exists_Om_atEveryPrime h.h.gal h.h.om (T N0) hV hw
  obtain ⟨L, x1, F, hL, D, hxL, hxL', hDL, -, hch⟩ := chain_rule_at_points_of_two_towers_atEveryPrime h (T N).toPre0AtEveryPrime (T N0).toPre0AtEveryPrime G hτ hP Dx hx Dx' hx'
    (htr _ _ heu).symm
  have e1 := Ff.frm_hy_mul_theta_eq_form_mul_derivation_atEveryPrime h (T N) hw hg G hτ hL hDL hxL k
  have e2 := Ff.frm_hy_mul_theta_eq_form_mul_derivation_atEveryPrime h (T N0) hw hg0 G hP hL hDL hxL' k
  have e3 := htr _ _ (hs _ g g0 hw hg hg0)
  rw [map_div₀ τ g, map_div₀ io g0, div_eq_div_iff ((map_ne_zero io).mpr hD') ((map_ne_zero τ).mpr hD)] at e3
  apply mul_right_cancel₀ (Ff.gaussField_theta_ne_zero G k)
  rw [e1, e2]
  apply mul_right_cancel₀ ((map_ne_zero τ).mpr hD)
  linear_combination D k (io (T N0).x) * e3 - τ g * hch k

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Eg

end
