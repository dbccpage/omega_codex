import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.DistinctClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.OrbitPointsEqual

namespace AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem distinct_classes_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) : Dis_Cut_atEveryPrime p := by
  intro X A T M M' k z g B U io io' x x' q q' _ hF _ hBig hFix hW hD hZ _ hx hx' hE
  have hw := h.w
  have hle : M'.V ≤ M.V := fun v hv => ((hW v).1 hv).1
  have hMo : IsOpen (M.V : Set X.F) := M.ex.1
  have hM'o : IsOpen (M'.V : Set X.F) := M'.ex.1
  have hhy : z.G.hy (fun δ => M'.ab (q δ)) = z.G.hy (fun δ => M'.ab (q' δ)) := by
    have h1 := hx'.2.2.1
    rw [eta_eq_of_eqv_atEveryPrime hw z hE, hx.2.2.1] at h1
    exact neg_inj.mp h1
  have hag := embeddings_agree_of_form_eq_atEveryPrime hw (algebraicFormsSpan_holds₉_atEveryPrime p hw) (finiteSetInFiniteExtension_holds_atEveryPrime p hw) T hD.1 z.G hx.2.1 hx'.2.1 hhy
  have hBig' : BigAtEveryPrime T.toPre0AtEveryPrime M'.V := fun a ha => curveFunctionField_le_of_le_atEveryPrime hw.gal hw.om T hMo hM'o hle (hBig a ha)
  obtain ⟨m, hmF, hm⟩ := exists_mem_fix_of_agree_on_ratios_atEveryPrime hw T M'.V io io' hBig' fun a ha => (hag a ha).symm
  have hmV : m ∈ M.V := hFix fun a ha => hmF a (curveFunctionField_le_of_le_atEveryPrime hw.gal hw.om T hMo hM'o hle ha)
  have hmW := mem_subgroup_of_eqv_in_orbit_atEveryPrime hw T hF hW z hD hZ hx hx' hE hmV hm
  intro a ha
  rw [hm a, ha m ⟨mem_D_of_full₂_atEveryPrime T hF m, hmW⟩]

end

end AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
