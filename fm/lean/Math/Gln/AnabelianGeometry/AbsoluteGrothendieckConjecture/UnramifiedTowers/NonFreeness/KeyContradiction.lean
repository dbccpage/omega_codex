import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointFromStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.LimitHomomorphism

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_ne_zero_of_ratiosGenerateField {X : Ctx p} {A : Arith X} (T : CrossedProductTowers.Pre0 A) {S : Set T.KK} (h : RatiosGenerateField T S) : ∃ g ∈ S, g ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 := h T.x ((T.M ⊤).algebraMap_mem RatFunc.X)
  have h2 : IntermediateField.adjoin (Qb p) {z : T.KK | ∃ g ∈ S, ∃ g' ∈ S, z = g / g'} ≤ ⊥ :=
    IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨g, hg, g', -, rfl⟩
      rw [hc g hg, zero_div]
      exact zero_mem (⊥ : IntermediateField (Qb p) T.KK))
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (h2 h1)
  rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK] at hc
  have h3 := congrArg RatFunc.intDegree ((algebraMap (RatFunc (Qb p)) T.KK).injective hc)
  rw [RatFunc.intDegree_X, RatFunc.algebraMap_eq_C, RatFunc.intDegree_C] at h3
  exact zero_ne_one h3

theorem nonFreeness_contradiction_of_steps (hMo : Mono_Cut p) (hLv : Lvl_Cut p) (hLa : Lat_Cut p) (hZ : Zer_Cut p) (hO : One_Cut p)
    (hV : Van_Cut p) : Core_Cut p := by
  intro X A T Q _ _ _ _ _ _ f V hn hE hL hf hP hSt hx hVo hk hB hFr
  have h := W82.towerBranchPoint_hypotheses p
  obtain ⟨H, hHo, hkH, hS⟩ := hLv X A T Q f V hE hVo hk hB
  obtain ⟨M, z, g, rfl, hKl, hz, hg, hsp⟩ := hLa X A T Q f H hf hP hHo hkH hSt (exists_ne_zero_of_ratiosGenerateField _ hS.1)
  have hS' := hMo X A T.toPre0 M.V _ _ hE hsp hS
  obtain ⟨hg0, io, h1, h2⟩ := hZ X A T M z g hz hg hS'.1
  obtain ⟨B, U1, -, hB'⟩ := h.gens X A T.toPre0 M.V ∅ hHo (by simp)
  obtain ⟨U2, hU2, -⟩ := (h.h.cl X M z).2.2.2.2.2.2.2.1
  have hUo : IsOpen ((U1 ⊓ U2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hB'.1.inter hU2.1
  obtain ⟨x, q, -, a1, a2, a3, a4, -⟩ := W82.pointClassEigensectionValues_holds_of_hypotheses p h X A T M z g B _ io hz hg hg0
    (gens_of_le_of_isOpen _ hB' hUo inf_le_left) (grp_of_le_of_isOpen z hU2 hUo inf_le_right) h1 h2
  have := (h.h.gal X A T.toPre0 M.V hHo).1
  obtain ⟨Dx, hDx, -⟩ := (h.h.om X A T M.V hHo).2
  obtain ⟨b1, b2⟩ := (((W82.pointFormValueAtZero_holds_of_hypotheses p h X A T M).2 z g io q hz hg a2).2 h2 hg0).2 Dx hDx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hg0
  have hne : W82.Ept z q j j ≠ 0 := by
    rw [b2]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ((map_ne_zero io).mpr hj) ((map_ne_zero io).mpr hj))) b1
  have hm := hO X A T M z g hn hE hL hz hg hS' x a1 ⟨j, j, fun h0 => hne (by
    simp only [Pt.E, a3, GaussField₂.frm, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h0
    exact h0)⟩
  obtain ⟨w, hw, hw'⟩ := a4 j
  apply hne
  unfold W82.Ept GaussField₂.frm
  refine Finset.sum_eq_zero fun i _ => ?_
  have h3 := hV X A M z Q f hf hP hSt hKl hx (hFr M.V hHo hkH) x hm w hw i
  simp only [← hw' i]
  exact mul_eq_zero_of_right _ h3

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
