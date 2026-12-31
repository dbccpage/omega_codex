import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem hyperellipticOrbitLemma_of (fr : TowerFrameLemma) (sp : S.ConstantFormsAreLeadingTerms) (xa : F.LeadingTermsFormGroup₂) (fl : HyperellipticLayerLemma) (mb : TwoTowerLeadingTermExists) (br : TwoTowerConnectingLemma) : HyperellipticOrbitLemma := by
  rintro p hp Y T v D x auxiliaryFullCondition na vc xL dx N md oy ⟨nu, xN, W, s, sN, pt, lr, un, we, n, y, c, hy, o⟩ S hS
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have g2 := Y.sf.1
  have r : ∀ {G : Type} [Group G] (a b : Fin Y.g → G) (c : Fin 0 → G), CuspidalExtension.rel a b c = rel a b := fun _ _ _ => by simp [CuspidalExtension.rel, rel]
  let R : CuspidalExtension.ProPSurfaceGroup p Y.g 0 Y.Q := ⟨Y.a, Y.b, Fin.elim0, Y.pro, (r _ _ _).trans Y.sf.2.1, fun G _ _ h a b c e => by simpa [funext_iff] using Y.sf.2.2 G h a b ((r _ _ _).symm.trans e)⟩
  let Z : A.P.Su p := { Q := Y.Q, g := Y.g, nn := fun O => max 2 (O.index * (2 * Y.g - 2)), odd := Y.odd, pro := Y.pro, sf := ⟨fun _ => le_max_left _ _, (CuspidalExtension.unitriangular_CU_holds p _ _ _ R (by omega)).1,
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).toFinset, by rw [Set.Finite.coe_toFinset]; exact R.dense⟩ }
  have nn : ∀ O : OpenSubgroup Y.Q, Z.nn O.toSubgroup = O.toSubgroup.index * (2 * Y.g - 2) := fun O => max_eq_right ((show 2 ≤ 2 * Y.g - 2 by omega).trans (Nat.le_mul_of_pos_left _ ((Y.pro O).elim fun _ e => e ▸ pow_pos hp.out.pos _)))
  obtain ⟨iv, -, ex⟩ := fr p Y T v D x auxiliaryFullCondition na vc xL dx oy
  obtain ⟨t, rt, kt, tS⟩ := ex S hS
  obtain ⟨ζ, z⟩ := SenTheoryCharts.exists_compatible_primitiveRoots_prime_pow p
  obtain ⟨x0, x1⟩ := xa p Y T v D ζ t x na vc z rt iv (Set.ext_iff.1 kt) oy.1.1 dx
  obtain ⟨-, O, e, tO, -, l⟩ := Finset.sum_induction (s := .univ) _ (· ∈ LeadSet T v D ζ t) (fun a b i j => by simpa using (x1 a i).2 _ ((x1 0 x0).2 b j)) x0 fun i _ => sp p Y T v D x auxiliaryFullCondition na vc xL dx oy ζ t z rt kt _ _ (hy i).2 (hy i).1
  have f := fl p Z T Y.a Y.b Y.sf auxiliaryFullCondition
  obtain ⟨s', sm⟩ := ((CurveTowers.T.K.lu_holds₂ p Z T v D ζ ⊤ x na vc z oy.1.1).2.2.1 (O ⊓ S) le_top).1
  obtain ⟨H, h, m⟩ := mb p Z T v D x f na vc xL dx ζ Y.a Y.b t z Y.sf auxiliaryFullCondition oy.1 oy.2 rt kt N W s (O ⊓ S) _ _ (sum_mem fun i _ => IntermediateField.smul_mem _
    (CurveTowers.T.K.m2_dp D (y i) hp.out.ne_zero ▸ div_mem (oy.1.1.2.2.2.2 _ (hy i).1).1 (hy i).1)) md nu xN sN pt lr un we o (le_inf tO tS) (CurveTowers.W.lead_comp_inclusion₂ (Y := Z) na vc z inf_le_left sm l)
  obtain ⟨U, u, b⟩ := br p Z T N md f g2 nn H m
  refine ⟨U, u.trans (h.trans inf_le_right), ?_⟩
  unfold M.CharacterHasAllTails
  rwa [← nn]
end ProPGrothendieck.CurveTowers.V
