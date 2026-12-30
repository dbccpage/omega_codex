import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.UltrafilterDatum
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.TowerAlgebraicElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.TowersAgreeOnCurve
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.DerivationLeibnizRule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement

namespace AbsoluteGrothendieck.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ultrafilterTowerDatumConstant_of_in₂_atEveryPrime (h : InAtEveryPrime p) : UltrafilterTowerDatumConstantAtEveryPrime p := by
  classical
  intro X A M T 𝒰 Q hf hev
  have hV := M.ex.1
  obtain ⟨z, hz⟩ := ((h.h.ex.2.2.2 X).2.2 M).2.2.1 A hf
  obtain ⟨XX, hXX⟩ := (h.h.cl X M z).2.2.2.1
  have h1 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ x ∈ (XX : Set z.G.CC), Q N ∧ TwoAtEveryPrime (T N).toPre0AtEveryPrime M.V ∧
      ∃ (io : (T N).KK →+* z.G.CC) (q : z.G.De → X.F), IsPtAtEveryPrime (T N).toPre0AtEveryPrime M.V z.G io q ∧
        z.eta x = - z.G.hy fun δ => M.ab (q δ) := hev.mono fun N ⟨a1, a2⟩ => by
    obtain ⟨x, io, q, b1, b2, b3⟩ := exists_class_isPt_eta_eq_neg_hy_atEveryPrime h (T N) z hf hz a2
    obtain ⟨x0, c1, c2⟩ := hXX.2.2 x b1
    exact ⟨x0, c1, a1, a2, io, q, b2, (((h.h.cl X M z).2.2.2.2.2.2.1 x0).2.2.2.1 x c2).2.symm.trans b3⟩
  obtain ⟨x0, -, h2⟩ := (Ultrafilter.eventually_exists_mem_iff XX.finite_toSet).mp h1
  obtain ⟨N0, hQ0, -, io0, q0, hP0, he0⟩ := h2.exists
  refine ⟨N0, hQ0, h2.mono fun N ⟨_, h3, io1, q1, hP1, he1⟩ n G τ q' hτ => ?_⟩
  obtain ⟨u, u', Dx, Dx', hu, hu', hc, heu, hx, hx', hD, hD', hs⟩ := form_div_derivation_eq_two_towers_atEveryPrime h M hf z.G (T N) (T N0) io1 io0 q1 q0
    hP1 hP0 (neg_injective (he1.symm.trans he0)) h3
  obtain ⟨io, q, hP, htr⟩ := exists_isPt_along_common_subfield₂_atEveryPrime h (T N).toPre0AtEveryPrime (T N0).toPre0AtEveryPrime hV z.G G io1 io0 hP1.1 hP0.1 hu hu' hc heu hτ
  refine ⟨io, q, hP, fun c hw k => ?_⟩
  obtain ⟨g, hg⟩ := exists_characterDifferential_atEveryPrime h.h.gal h.h.om (T N) hV hw
  obtain ⟨g0, hg0⟩ := exists_characterDifferential_atEveryPrime h.h.gal h.h.om (T N0) hV hw
  obtain ⟨L, x1, F, hL, D, hxL, hxL', hDL, -, hch⟩ := chain_rule_two_towers₂_atEveryPrime h (T N).toPre0AtEveryPrime (T N0).toPre0AtEveryPrime G hτ hP Dx hx Dx' hx'
    (htr _ _ heu).symm
  have e1 := Ff.form_mul_theta_eq_mul_logDerivation_atEveryPrime h (T N) hw hg G hτ hL hDL hxL k
  have e2 := Ff.form_mul_theta_eq_mul_logDerivation_atEveryPrime h (T N0) hw hg0 G hP hL hDL hxL' k
  have e3 := htr _ _ (hs _ g g0 hw hg hg0)
  rw [map_div₀ τ g, map_div₀ io g0, div_eq_div_iff ((map_ne_zero io).mpr hD') ((map_ne_zero τ).mpr hD)] at e3
  apply mul_right_cancel₀ (Ff.gaussField_theta_ne_zero G k)
  rw [e1, e2]
  apply mul_right_cancel₀ ((map_ne_zero τ).mpr hD)
  linear_combination D k (io (T N0).x) * e3 - τ g * hch k

end

end AbsoluteGrothendieck.W82.Eg
