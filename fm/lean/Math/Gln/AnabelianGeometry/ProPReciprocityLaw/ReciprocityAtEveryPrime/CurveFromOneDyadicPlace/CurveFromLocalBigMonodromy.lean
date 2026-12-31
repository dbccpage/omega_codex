import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.WeilLayerStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.TwistedHomologyOfLevels

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic

open Filter ProP.Count ProP.Count.Members ProP.Motives

theorem curveOfLocalCurve_of_localBigMonodromy [Forms.Rigidity.RiemannExistence] {ι : ℂ ≃+* ℂ_[2]}
    (count : Two.Count.LocalMapsAreGlobalAtTwo ι) (curve : CurveMembersAreParts 2) (parts : WeilMembersAreParts 2)
    (density : Two.Count.LevelsHaveBigMonodromy) : CurveOfLocalCurve 2 := by
  intro g K _ _ X θ Y hX hY
  obtain ⟨Ψ, hΨ⟩ := hX.surface.exists_induces θ
  refine Descent.isCurve_of_agree hX.genus hX.surface Y hΨ ?_
  filter_upwards [Density.eventually_isDeep Y hX.genus hX.surface, density g _ Y hX.genus hX.surface]
    with V ⟨g', deep⟩ big
  have := Descent.Levels.compactSpace_openSubgroup V.toOpenSubgroup
  have six := deep.six_le
  let Z := Y.restrict V.toOpenSubgroup
  have fixed (S : Finset (PadicAlgCl 2)) := S.eventually_all.2 fun c _ => eventually_localGalois_apply c
  obtain ⟨τ, ⟨inertial, unlinked⟩, fixes, roots⟩ := (frequently_map.1 <| big.not_linked.and_eventually <|
    (fixed Z.constants).and (fixed (Polynomial.nthRootsFinset 32 1))).exists
  obtain ⟨e, agree⟩ := Two.Count.parts_agree_two (r := 2 * g' - 2) count (by omega) inertial fixes
    fun ζ h => roots ζ ((Polynomial.mem_nthRootsFinset (by norm_num) 1).2 h)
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

end MainClauses.AnabelianReciprocity.ProP.Dyadic
