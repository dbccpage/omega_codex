import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormStabilizer.TowerAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitPlace

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem mem_geometricGroup_of_eq_top_atEveryPrime (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (d : X.F) : d ∈ T.D := by
  show SemidirectProduct.inl d ∈ T.E
  rw [hE]; exact Subgroup.mem_top _

def towerAlgEquivAtEveryPrime (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (d : X.F) : T.KK ≃ₐ[Qb p] T.KK :=
  { T.act ⟨SemidirectProduct.inl d, mem_geometricGroup_of_eq_top_atEveryPrime T hE d⟩ with
    commutes' := fun s => act_algebraMap_of_right_eq_one₂_atEveryPrime T ⟨SemidirectProduct.inl d, mem_geometricGroup_of_eq_top_atEveryPrime T hE d⟩ rfl s }

theorem towerAlgEquiv_a_atEveryPrime (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (d : X.F) (z : T.KK) : towerAlgEquivAtEveryPrime T hE d z = T.a d z :=
  (geometricAction_eq_act_inl_atEveryPrime T (mem_geometricGroup_of_eq_top_atEveryPrime T hE d) z).symm

theorem towerAct_coordinate_atEveryPrime (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (d : X.F) : T.a d T.x = T.x := by
  rw [geometricAction_eq_act_inl_atEveryPrime T (mem_geometricGroup_of_eq_top_atEveryPrime T hE d)]
  exact T.fixX _ rfl _

theorem tower_action_mul_atEveryPrime (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (d d' : X.F) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  rw [geometricAction_eq_act_inl_atEveryPrime T (mem_geometricGroup_of_eq_top_atEveryPrime T hE _), geometricAction_eq_act_inl_atEveryPrime T (mem_geometricGroup_of_eq_top_atEveryPrime T hE d), geometricAction_eq_act_inl_atEveryPrime T (mem_geometricGroup_of_eq_top_atEveryPrime T hE d')]
  have : (⟨SemidirectProduct.inl (d * d'), mem_geometricGroup_of_eq_top_atEveryPrime T hE _⟩ : T.E) =
      ⟨SemidirectProduct.inl d, mem_geometricGroup_of_eq_top_atEveryPrime T hE d⟩ * ⟨SemidirectProduct.inl d', mem_geometricGroup_of_eq_top_atEveryPrime T hE d'⟩ :=
    Subtype.ext (map_mul SemidirectProduct.inl d d')
  rw [this, map_mul]; rfl

theorem towerAct_one_atEveryPrime (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (z : T.KK) : T.a 1 z = z := by
  rw [geometricAction_eq_act_inl_atEveryPrime T (mem_geometricGroup_of_eq_top_atEveryPrime T hE _)]
  have : (⟨SemidirectProduct.inl (1 : X.F), mem_geometricGroup_of_eq_top_atEveryPrime T hE _⟩ : T.E) = 1 :=
    Subtype.ext (map_one SemidirectProduct.inl)
  rw [this, map_one]; rfl

def towerFixingSubgroupAtEveryPrime (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) (S : Set T.KK) : Subgroup X.F where
  carrier := {h | ∀ g ∈ S, T.a h g = g}
  one_mem' := fun a _ => towerAct_one_atEveryPrime T hE a
  mul_mem' := fun {m m'} hm hm' a ha => by rw [tower_action_mul_atEveryPrime T hE, hm' a ha, hm a ha]
  inv_mem' := fun {m} hm a ha => by
    have h1 := tower_action_mul_atEveryPrime T hE m⁻¹ m a
    rw [inv_mul_cancel, towerAct_one_atEveryPrime T hE, hm a ha] at h1
    exact h1.symm

theorem ratiosGenerateField_of_subset_span_atEveryPrime (T : Pre0AtEveryPrime A) {S S' : Set T.KK} (h : S ⊆ Submodule.span (Qb p) S') (hB : RatiosGenerateFieldAtEveryPrime T S) : RatiosGenerateFieldAtEveryPrime T S' :=
  fun a ha => adjoin_ratios_le_of_subset_span h (hB a ha)

theorem tower_forms_monotone_atEveryPrime (p : ℕ) [Fact p.Prime] : Mono_Cut_atEveryPrime p := by
  intro X A T V S S' hE hS ⟨hB, hF⟩
  refine ⟨ratiosGenerateField_of_subset_span_atEveryPrime T hS hB, fun h hh => hF h fun g hg => ?_⟩
  have key : ∀ u ∈ Submodule.span (Qb p) S', towerAlgEquivAtEveryPrime T hE h u = u := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => rw [towerAlgEquiv_a_atEveryPrime, hh u hu]
    | zero => exact map_zero _
    | add u v _ _ h1 h2 => rw [map_add, h1, h2]
    | smul c u _ h1 => rw [map_smul, h1]
  rw [← towerAlgEquiv_a_atEveryPrime T hE, key g (hS hg)]

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
