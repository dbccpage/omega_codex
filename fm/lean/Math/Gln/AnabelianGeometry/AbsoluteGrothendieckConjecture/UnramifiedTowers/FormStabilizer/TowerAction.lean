import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.RatioStabiliserSubgroup

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem mem_geometricGroup_of_eq_top (T : Pre0 A) (hE : T.E = ⊤) (d : X.F) : d ∈ T.D := by
  show SemidirectProduct.inl d ∈ T.E
  rw [hE]; exact Subgroup.mem_top _

def towerAlgEquiv (T : Pre0 A) (hE : T.E = ⊤) (d : X.F) : T.KK ≃ₐ[Qb p] T.KK :=
  { T.act ⟨SemidirectProduct.inl d, mem_geometricGroup_of_eq_top T hE d⟩ with
    commutes' := fun s => act_algebraMap_of_right_eq_one₂ T ⟨SemidirectProduct.inl d, mem_geometricGroup_of_eq_top T hE d⟩ rfl s }

theorem towerAlgEquiv_a (T : Pre0 A) (hE : T.E = ⊤) (d : X.F) (z : T.KK) : towerAlgEquiv T hE d z = T.a d z :=
  (geometricAction_eq_act_inl T (mem_geometricGroup_of_eq_top T hE d) z).symm

theorem towerAct_coordinate (T : Pre0 A) (hE : T.E = ⊤) (d : X.F) : T.a d T.x = T.x := by
  rw [geometricAction_eq_act_inl T (mem_geometricGroup_of_eq_top T hE d)]
  exact T.fixX _ rfl _

theorem tower_action_mul (T : Pre0 A) (hE : T.E = ⊤) (d d' : X.F) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  rw [geometricAction_eq_act_inl T (mem_geometricGroup_of_eq_top T hE _), geometricAction_eq_act_inl T (mem_geometricGroup_of_eq_top T hE d), geometricAction_eq_act_inl T (mem_geometricGroup_of_eq_top T hE d')]
  have : (⟨SemidirectProduct.inl (d * d'), mem_geometricGroup_of_eq_top T hE _⟩ : T.E) =
      ⟨SemidirectProduct.inl d, mem_geometricGroup_of_eq_top T hE d⟩ * ⟨SemidirectProduct.inl d', mem_geometricGroup_of_eq_top T hE d'⟩ :=
    Subtype.ext (map_mul SemidirectProduct.inl d d')
  rw [this, map_mul]; rfl

theorem towerAct_one (T : Pre0 A) (hE : T.E = ⊤) (z : T.KK) : T.a 1 z = z := by
  rw [geometricAction_eq_act_inl T (mem_geometricGroup_of_eq_top T hE _)]
  have : (⟨SemidirectProduct.inl (1 : X.F), mem_geometricGroup_of_eq_top T hE _⟩ : T.E) = 1 :=
    Subtype.ext (map_one SemidirectProduct.inl)
  rw [this, map_one]; rfl

def towerFixingSubgroup (T : Pre0 A) (hE : T.E = ⊤) (S : Set T.KK) : Subgroup X.F where
  carrier := {h | ∀ g ∈ S, T.a h g = g}
  one_mem' := fun a _ => towerAct_one T hE a
  mul_mem' := fun {m m'} hm hm' a ha => by rw [tower_action_mul T hE, hm' a ha, hm a ha]
  inv_mem' := fun {m} hm a ha => by
    have h1 := tower_action_mul T hE m⁻¹ m a
    rw [inv_mul_cancel, towerAct_one T hE, hm a ha] at h1
    exact h1.symm

theorem adjoin_ratios_le_of_subset_span {k K : Type} [Field k] [Field K] [Algebra k K] {S S' : Set K}
    (h : S ⊆ Submodule.span k S') :
    IntermediateField.adjoin k {z : K | ∃ g ∈ S, ∃ g' ∈ S, z = g / g'} ≤
      IntermediateField.adjoin k {z : K | ∃ g ∈ S', ∃ g' ∈ S', z = g / g'} := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro z ⟨g, hg, g', hg', rfl⟩
  set L := IntermediateField.adjoin k {z : K | ∃ g ∈ S', ∃ g' ∈ S', z = g / g'} with hL
  by_cases h0 : ∃ s ∈ S', s ≠ 0
  · obtain ⟨s, hs, hs0⟩ := h0
    have key : ∀ u ∈ Submodule.span k S', u / s ∈ L := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => exact IntermediateField.subset_adjoin _ _ ⟨u, hu, s, hs, rfl⟩
      | zero => rw [zero_div]; exact L.zero_mem
      | add u v _ _ h1 h2 => rw [add_div]; exact L.add_mem h1 h2
      | smul c u _ h1 => rw [smul_div_assoc]; exact L.smul_mem h1
    have := L.div_mem (key g (h hg)) (key g' (h hg'))
    rwa [div_div_div_cancel_right₀ hs0] at this
  · push Not at h0
    have : g = 0 := by
      have h1 := h hg
      rw [Submodule.span_eq_bot.mpr h0] at h1
      exact h1
    rw [this, zero_div]
    exact L.zero_mem

theorem ratiosGenerateField_of_subset_span (T : Pre0 A) {S S' : Set T.KK} (h : S ⊆ Submodule.span (Qb p) S') (hB : RatiosGenerateField T S) : RatiosGenerateField T S' :=
  fun a ha => adjoin_ratios_le_of_subset_span h (hB a ha)

theorem tower_forms_monotone (p : ℕ) [Fact p.Prime] : Mono_Cut p := by
  intro X A T V S S' hE hS ⟨hB, hF⟩
  refine ⟨ratiosGenerateField_of_subset_span T hS hB, fun h hh => hF h fun g hg => ?_⟩
  have key : ∀ u ∈ Submodule.span (Qb p) S', towerAlgEquiv T hE h u = u := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => rw [towerAlgEquiv_a, hh u hu]
    | zero => exact map_zero _
    | add u v _ _ h1 h2 => rw [map_add, h1, h2]
    | smul c u _ h1 => rw [map_smul, h1]
  rw [← towerAlgEquiv_a T hE, key g (hS hg)]

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
