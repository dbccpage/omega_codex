import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.UnramifiedQuotientTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.RepresentationLift

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem twoClosedFieldsFirstProperty_holds : twoClosedFieldsFirstProperty := by
  intro p _ k _ _ _ k' _ _ _ G _ _ _ _ _ _ ι T U J N ⟨κ⟩ h
  constructor
  · rintro ⟨Q, _, _, _, _, _, _, g, a, b, q, W, i, hS, hF, qc, qs, qk, ie, ir⟩
    obtain ⟨W', i', h1, h2, h3⟩ := exists_tower_above_constantExtension h q W i ie ir
    exact ⟨Q, _, _, _, inferInstance, inferInstance, inferInstance, g, a, b, q, W', i', hS, h1 g hF, qc, qs, qk, h2, h3⟩
  rintro ⟨Q, _, _, _, _, _, _, g, a, b, q, W, i, hS, hF, qc, qs, qk, ie, ir⟩
  have hU := Ful_of_quotient qc qs ie ir hF
  have hT : T.IsFreeOnPlacesWithGenus g := ((glu_holds₂ k k' G ι T T U U J J h h).2.2.2.2 g).2 hU
  have hG : ProP p G := proP_of_surjective_from_openSubgroup hS.2.1 (V := ⊤) isOpen_univ (q.comp (Subgroup.subtype ⊤)) (qc.comp continuous_subtype_val)
    fun y => (qs y).elim fun x hx => ⟨⟨x, trivial⟩, hx⟩
  obtain ⟨R⟩ := rep_ex T
  obtain ⟨rfl, hk⟩ := ((rep_of p k G T).2 R hG).2 g hT
  have : CharZero R.M := charZero_of_injective_algebraMap (algebraMap k R.M).injective
  obtain ⟨-, ⟨E, _, _, _, _, _, _, π, hπ⟩, hP⟩ := CurveSurfaceGroup.curveGroupExists_holds p k R.M (AlgebraicClosure R.M) ∅
  replace hP := (hP E π hπ).1
  obtain ⟨α, β, x, hx⟩ := pk p k R.M _ E π ∅ ⟨κ.comp ι⟩ hπ
  have hk' : ∀ γ, π γ = 1 → R.π γ = 1 := fun γ hγ =>
    hk γ fun N a b c d => (hπ.2.2 γ).1 hγ N a b c fun V O δ hV h => d V O hV h.1 δ h.2
  obtain ⟨r, rc, hr⟩ := CurveSurfaceGroup.as_lift π R.π hπ.1 hπ.2.1 R.cont hk'
  have rs : Function.Surjective r := fun y => (R.surj y).elim fun γ e => ⟨π γ, (hr γ).trans e⟩
  obtain ⟨T0, e, hF0, e1, e2⟩ := exists_full_tower_of_unramified_quotient (k := k) π hπ.1 hπ.2.1 fun V O δ h =>
    (hπ.2.2 δ).2 fun N _ _ _ hN => hN V O δ (Finset.notMem_empty V) h
  let f : T.KK →ₐ[k] AlgebraicClosure R.M := { R.ι with
    commutes' := fun c => by
      show R.ι _ = _
      rw [← R.j.commutes, R.ovr]; rfl }
  have hm : ∀ z, f z ∈ e.fieldRange := fun z => (e1 _).2 fun s hs => (R.img _).1 ⟨z, rfl⟩ s (hk' s hs)
  let j : T.KK →ₐ[k] T0.KK := (AlgEquiv.ofInjectiveField e).symm.toAlgHom.comp (f.codRestrict e.fieldRange.toSubalgebra hm)
  have hj : ∀ z, e (j z) = R.ι z := fun z => congrArg Subtype.val ((AlgEquiv.ofInjectiveField e).apply_symm_apply ⟨_, hm z⟩)
  have je : ∀ v z, j (T.af (r v) z) = T0.af v (j z) := fun v z => by
    obtain ⟨γ, rfl⟩ := hπ.2.1 v
    apply e.injective
    show e _ = e _
    rw [hj, e2, hj, hr, R.eqv]
  have jr : ∀ y, y ∈ Set.range j ↔ ∀ v ∈ r.ker, T0.af v y = y := fun y => ⟨by
    rintro ⟨z, rfl⟩ v hv
    rw [← je, show r v = 1 from hv, map_one]; rfl, fun hy => by
    obtain ⟨z, hz⟩ := (R.img (e y)).2 fun γ hγ => by rw [← e2, hy (π γ) ((hr γ).trans hγ)]
    exact ⟨z, e.injective ((hj z).trans hz)⟩⟩
  refine ⟨E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, _, _, _, r, T0, j, ⟨hS.1, hP, ClosedSurfaceTowers.Cv.surfSys_of_pre hx hS.2.2.1⟩, hF0, rc, rs,
    fun v hv => ?_, je, jr⟩
  obtain ⟨U0, j', h1, h2, h3⟩ := exists_tower_above_constantExtension h r T0 j je jr
  obtain ⟨R'⟩ := rep_ex U
  have : CharZero R'.M := charZero_of_injective_algebraMap (algebraMap k' R'.M).injective
  obtain ⟨π1, c1, s1, q1, k1⟩ := exists_representation_lift qs ie ir hF hS.2.1 R'
  obtain ⟨π2, c2, s2, q2, k2⟩ := exists_representation_lift rs h2 h3 (h1 _ hF0) hP R'
  have k3 := (genus_eq_iff_ker_le_unramifiedKernel ⟨κ⟩ ⟨R'.iR, R'.iD, R'.iS, rep_gen R' hU.1⟩ (ClosedSurfaceTowers.Cv.pre_of_surfSys hS.2.2) π1 c1 s1 k1).1 rfl
  obtain ⟨φ, φc, hφ⟩ := CurveSurfaceGroup.as_lift π1 π2 c1 s1 c2 fun γ hγ => k2 γ (k3 γ hγ)
  obtain ⟨γ, rfl⟩ := s2 v
  have eq : r.comp φ = q := MonoidHom.ext fun y => by
    obtain ⟨δ, rfl⟩ := s1 y
    rw [MonoidHom.comp_apply, hφ, q1, q2]
  have := qk (x := π1 γ) ((q1 γ).trans ((q2 γ).symm.trans hv))
  rw [← eq, ← Subgroup.comap_comap] at this
  rw [← hφ]
  exact secondDerived_comap_le φ φc _ this
end ProPGrothendieck.MetabelianQuotients
