import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Parts
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Levels

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count.Members
open Filter Motives

theorem curveMembersAgree_of {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} (odd : p ≠ 2)
    (count : LocalMapsAreGlobal ι) (facts : TateFacts) (curve : CurveMembersAreParts p)
    (global : GlobalMembersAreParts p) (reduction : Reduction.PartsHaveGoodReduction) :
    CurveMembersAgree p := by
  intro g P _ _ _ _ _ _ K _ _ X m θ Y Ψ hg hP geometric hY hΨ big
  obtain ⟨τ, ⟨inertial, unlinked⟩, fixes⟩ := (frequently_map.1 <| big.not_linked.and_eventually <|
    Y.constants.eventually_all.2 fun c _ => eventually_localGalois_apply c).exists
  obtain ⟨e, agree⟩ := parts_agree (r := 2 * g - 2) count facts reduction odd (by omega) inertial fixes
  filter_upwards [eventually_isOpen_ker, hP.eventually_ne_one (by omega), big.irreducible, big.full,
    (Set.finite_Ioc 0 e).eventually_all.2 fun i hi => unlinked i hi.1]
    with t ht ne irreducible full unlinked
  have rank := hP.finrank_member ht ne
  have eq := hY.eventually_memberAction_eq (hΨ.mono localGalois_le_globalGalois) ht
  obtain ⟨B, prym⟩ := curve g P Y t (embedding ι) hP hg ht ne (by omega)
  obtain ⟨A⟩ := global g P K X m θ Ψ t (embedding ι) hP geometric hΨ ht (by omega)
    ((irreducible.congr eq).mono localGalois_le_globalGalois)
  have near : TendsToOne (globalGalois _) Y.aut :=
    ⟨.of_forall Y.continuous_aut, fun N => Y.eventually_inv_mul_aut_mem N.toOpenSubgroup⟩
  exact (near.agreeProjectively_iff hΨ.tendsToOne ht).2 <| agree _ _ _ B A rank prym eq
    irreducible (irreducible.congr eq) fun b => ⟨full _ b, fun i hi => unlinked i hi _ b⟩

end MainClauses.AnabelianReciprocity.ProP.Count.Members
