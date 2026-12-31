import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.LocalCurveStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms
open Filter ProP.Count ProP.Count.Members ProP.Motives

variable {p : ℕ} [Fact p.Prime] [Forms.Rigidity.RiemannExistence]

theorem curveOfLocalCurve_of_localBigMonodromy (count : ∀ ι : ℂ ≃+* ℂ_[p], LocalMapsAreGlobal ι) (facts : TateFacts)
    (curve : CurveMembersAreParts p) (parts : WeilMembersAreParts p) (reduction : Reduction.PartsHaveGoodReduction)
    (density : Density.LocalBigMonodromy) : CurveOfLocalCurve p := by
  intro g K _ _ X θ Y hX hY
  obtain ⟨ι⟩ := Seeds.Place.nonempty_ringEquiv (q := p)
  obtain ⟨Ψ, hΨ⟩ := hX.surface.exists_induces θ
  refine Descent.isCurve_of_agree hX.genus hX.surface Y hΨ ?_
  filter_upwards [Density.eventually_isDeep Y hX.genus hX.surface] with V ⟨g', deep⟩
  have := Descent.Levels.compactSpace_openSubgroup V.toOpenSubgroup
  have six := deep.six_le
  let Z := Y.restrict V.toOpenSubgroup
  have big := density p g' _ Z hX.odd deep
  obtain ⟨τ, ⟨inertial, unlinked⟩, fixes⟩ := (frequently_map.1 <| big.not_linked.and_eventually <|
    Z.constants.eventually_all.2 fun c _ => eventually_localGalois_apply c).exists
  obtain ⟨e, agree⟩ := parts_agree (r := 2 * g' - 2) (count ι) facts reduction hX.odd (by omega) inertial fixes
  filter_upwards [eventually_isOpen_ker, deep.surface.eventually_ne_one (by omega), big.irreducible, big.full,
    (Set.finite_Ioc 0 e).eventually_all.2 fun i hi => unlinked i hi.1] with t ht ne irreducible full unlinked
  have rank := deep.surface.finrank_member ht ne
  have eq := (hY.restrict V.isOpen).eventually_memberAction_eq
    ((hΨ.restrict V.isOpen).mono localGalois_le_globalGalois) ht
  obtain ⟨B, prym⟩ := curve g' _ Z t (embedding ι) deep.surface (by omega) ht ne (by omega)
  obtain ⟨A⟩ := parts g K X θ Ψ V t (embedding ι) hX hΨ ht (by omega)
    ((irreducible.congr eq).mono localGalois_le_globalGalois)
  have near : TendsToOne (globalGalois _) Z.aut :=
    ⟨.of_forall Z.continuous_aut, fun N => Z.eventually_inv_mul_aut_mem N.toOpenSubgroup⟩
  exact (near.agreeProjectively_iff (hΨ.restrict V.isOpen).tendsToOne ht).2 <| agree _ _ _ B A rank prym eq
    irreducible (irreducible.congr eq) fun b => ⟨full _ b, fun i hi => unlinked i hi _ b⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms
