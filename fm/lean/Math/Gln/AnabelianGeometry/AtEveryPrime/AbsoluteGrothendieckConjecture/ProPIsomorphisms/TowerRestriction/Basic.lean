import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerRestriction.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.ActionOnRoots
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.OneCuspStatement

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.TowerRestriction₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X Y : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {B : ArithAtEveryPrime Y} {ι : Y.F →* X.F}

def semidirectRestrictionHomAtEveryPrime (hS : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) : ArithSemidirectProduct₂AtEveryPrime B →* ArithSemidirectProduct₂AtEveryPrime A :=
  SemidirectProduct.map ι (Subgroup.inclusion hS.2.2.2.2.1) fun τ => MonoidHom.ext fun v => hS.2.2.2.2.2.1 τ _ v rfl

theorem semidirectRestrictionHom_injective_atEveryPrime (hS : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) : Function.Injective (semidirectRestrictionHomAtEveryPrime hS) := fun _ _ h =>
  SemidirectProduct.ext (hS.2.1 (congrArg SemidirectProduct.left h))
    (Subgroup.inclusion_injective hS.2.2.2.2.1 (congrArg (SemidirectProduct.right : ArithSemidirectProduct₂AtEveryPrime A → A.G1) h :))

def restrictionHomToGroupAtEveryPrime (hS : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) : (⊤ : Subgroup (ArithSemidirectProduct₂AtEveryPrime B)) →* T.E :=
  ((semidirectRestrictionHomAtEveryPrime hS).comp (⊤ : Subgroup (ArithSemidirectProduct₂AtEveryPrime B)).subtype).codRestrict T.E fun _ => hE ▸ Subgroup.mem_top _

theorem restrictionHomToGroup_right_eq_one_atEveryPrime (hS : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (e : (⊤ : Subgroup (ArithSemidirectProduct₂AtEveryPrime B)))
    (h : (e : ArithSemidirectProduct₂AtEveryPrime B).right = 1) : (restrictionHomToGroupAtEveryPrime hS T hE e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 := by
  show Subgroup.inclusion hS.2.2.2.2.1 (e : ArithSemidirectProduct₂AtEveryPrime B).right = 1
  rw [h, map_one]

theorem act_restrictionHomToGroup_inl_atEveryPrime (hS : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (v : Y.F) (z : T.KK) :
    T.act (restrictionHomToGroupAtEveryPrime hS T hE ⟨SemidirectProduct.inl v, Subgroup.mem_top _⟩) z = T.a (ι v) z := by
  rw [action_eq_lineAction_atEveryPrime T hE]
  have h : semidirectRestrictionHomAtEveryPrime hS (SemidirectProduct.inl v) = SemidirectProduct.inl (ι v) := SemidirectProduct.map_inl _ _ _ v
  exact congrArg (fun e : T.E => T.act e z) (Subtype.ext h)

theorem exists_finset_span_fixed_restriction_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hS : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) : ∃ S : Finset T.KK, ∀ z : T.KK,
    (∀ e : (⊤ : Subgroup (ArithSemidirectProduct₂AtEveryPrime B)), (e : ArithSemidirectProduct₂AtEveryPrime B).right = 1 → T.act (restrictionHomToGroupAtEveryPrime hS T hE e) z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (S : Set T.KK) := by
  have := (hG X A T ι.range hS.2.2.1).1
  obtain ⟨S, hSp⟩ := (Module.Finite.iff_fg (N := (T.M ι.range).toSubalgebra.toSubmodule)).1 this
  refine ⟨S, fun z hz => ?_⟩
  rw [hSp]
  rintro _ ⟨-, v, rfl⟩
  rw [← act_restrictionHomToGroup_inl_atEveryPrime hS T hE]
  exact hz _ rfl

abbrev restrictedTowerAtEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hS : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) : Pre0AtEveryPrime B where
  KK := T.KK
  E := ⊤
  act := T.act.comp (restrictionHomToGroupAtEveryPrime hS T hE)
  faith := T.faith.comp fun _ _ h => Subtype.ext (semidirectRestrictionHom_injective_atEveryPrime hS (congrArg Subtype.val h))
  semi := fun e s => T.semi (restrictionHomToGroupAtEveryPrime hS T hE e) s
  cont := fun z => by
    obtain ⟨N, U, h1, h2, h3⟩ := T.cont z
    exact ⟨N.comap ι, U, h1.preimage hS.1, h2, fun e k1 k2 => h3 (restrictionHomToGroupAtEveryPrime hS T hE e) k1 k2⟩
  img := fun N _ => ⟨B.G1, B.G1_open, fun σ hσ =>
    ⟨⟨SemidirectProduct.inr ⟨σ, hσ⟩, Subgroup.mem_top _⟩, N.one_mem, rfl⟩⟩
  D_closed := isClosed_univ
  fixX := fun e h r => T.fixX (restrictionHomToGroupAtEveryPrime hS T hE e) (restrictionHomToGroup_right_eq_one_atEveryPrime hS T hE e h) r
  fin := exists_finset_span_fixed_restriction_atEveryPrime hG hS T hE

theorem restrictedTower_action_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hS : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (v : Y.F) (z : T.KK) :
    (restrictedTowerAtEveryPrime hG hS T hE).a v z = T.a (ι v) z := by
  rw [← act_restrictionHomToGroup_inl_atEveryPrime hS T hE, action_eq_lineAction_atEveryPrime (restrictedTowerAtEveryPrime hG hS T hE) rfl]
  rfl

theorem restrictedTower_moves_iff_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hS : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (v : Y.F)
    (O O1 : Place (Qb p) T.KK) : (restrictedTowerAtEveryPrime hG hS T hE).MapsPlaceTo₃ v O O1 ↔ T.MapsPlaceTo₃ (ι v) O O1 := by
  simp only [Pre0AtEveryPrime.MapsPlaceTo₃, restrictedTower_action_atEveryPrime, mem_geometricSubgroup_of_eq_top_atEveryPrime T hE, mem_geometricSubgroup_of_eq_top_atEveryPrime (restrictedTowerAtEveryPrime hG hS T hE) rfl, true_and]

theorem mem_forms_restrictedTower_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hS : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (V : Subgroup X.F) {g : T.KK}
    (hg : g ∈ T.Frm V) : g ∈ (restrictedTowerAtEveryPrime hG hS T hE).Frm (V.comap ι) := by
  obtain ⟨w, ⟨w1, w2, U, w3, w4⟩, n, c, P, p1, p2, p3⟩ := hg
  refine ⟨fun v => w (ι v), ⟨w1.comp hS.1.continuousOn fun _ h => h, fun v hv u hu => ?_, U, w3, fun u hu v hv => ?_⟩,
    n, c, fun v => P (ι v), fun i => ⟨(p1 i).1.comp hS.1.continuousOn fun _ h => h, fun v hv u hu => ?_⟩,
    fun v hv => p2 _ hv, fun m G io q L x0 F hL D k1 k2 k3 k4 k5 => ?_⟩
  · show w (ι (v * u)) = _
    rw [map_mul]
    exact w2 _ hv _ hu
  · have e := hS.2.2.2.2.2.1 u (Subgroup.inclusion hS.2.2.2.2.1 u) v rfl
    have := w4 (Subgroup.inclusion hS.2.2.2.2.1 u) hu _ hv
    rw [← e] at this
    exact this
  · show P (ι (v * u)) i = _
    rw [map_mul]
    exact (p1 i).2 _ hv _ hu
  · obtain ⟨S, s1, s2⟩ := k5
    exact p3 m G io (fun σ => ι (q σ)) L x0 F hL D k1 k2 k3 k4 ⟨S, s1, fun σ hσ =>
      ⟨⟨mem_geometricSubgroup_of_eq_top_atEveryPrime T hE _, (s2 σ hσ).1.2⟩, fun z => by rw [(s2 σ hσ).2, restrictedTower_action_atEveryPrime]⟩⟩

theorem restrictedTower_tower_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hS : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (hT : T.Tower) :
    (restrictedTowerAtEveryPrime hG hS T hE).Tower := fun z => by
  obtain ⟨V, hV, hz⟩ := hT z
  refine ⟨V.comap ι, hV.preimage hS.1, IntermediateField.adjoin.mono _ _ _ ?_ hz⟩
  rintro _ ⟨g, hg, g1, hg1, rfl⟩
  exact ⟨g, mem_forms_restrictedTower_atEveryPrime hG hS T hE V hg, g1, mem_forms_restrictedTower_atEveryPrime hG hS T hE V hg1, rfl⟩

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.TowerRestriction₂
