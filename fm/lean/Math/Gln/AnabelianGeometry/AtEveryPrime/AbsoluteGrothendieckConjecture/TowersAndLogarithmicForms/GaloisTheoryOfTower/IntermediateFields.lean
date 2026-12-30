import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.IntermediateFields
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaloisGroup

namespace AbsoluteGrothendieck.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

def fixedIntermediateField₆AtEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) : IntermediateField (T.M V) T.KK :=
  Subfield.toIntermediateField (T.M V').toSubfield fun x => mem_fixedField_of_le₃_atEveryPrime T h x.2

theorem towerGaloisHom_mem_fixingSubgroup_iff_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV' : IsOpen (V' : Set X.F)) (d : ↥(T.D ⊓ V)) :
    towerGaloisHomAtEveryPrime T V d ∈ (fixedIntermediateField₆AtEveryPrime T h).fixingSubgroup ↔ (d : X.F) ∈ V' := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hf
    let γ : T.KK ≃ₐ[T.M V'] T.KK := AlgEquiv.ofRingEquiv (f := infSubgroupRingAction₂AtEveryPrime T V d) (fun x => by
      show infSubgroupRingAction₂AtEveryPrime T V d (x : T.KK) = x
      rw [infSubgroupRingAction_apply₂_atEveryPrime, ← towerGaloisHom_apply_atEveryPrime]; exact hf _ x.2)
    obtain ⟨d'', ⟨hd'', hγ⟩, -⟩ := existsUnique_algEquiv_eq_towerAction₂_atEveryPrime T V' hV' γ
    have e : (d : X.F) = d'' := towerAction_faithful₂_atEveryPrime T d.2.1 hd''.1 fun z => by
      rw [← hγ z]; exact (infSubgroupRingAction_apply₂_atEveryPrime T V d z).symm
    rw [e]; exact hd''.2
  · intro hd x hx
    rw [towerGaloisHom_apply_atEveryPrime]
    exact hx _ ⟨d.2.1, hd⟩

theorem fixingSubgroup_fixedIntermediateField_eq_map₂_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) :
    (fixedIntermediateField₆AtEveryPrime T h).fixingSubgroup = ((T.D ⊓ V').subgroupOf (T.D ⊓ V)).map (towerGaloisHomAtEveryPrime T V) := by
  ext σ
  obtain ⟨d, rfl⟩ := towerGaloisHom_surjective_atEveryPrime T V hV σ
  rw [towerGaloisHom_mem_fixingSubgroup_iff_atEveryPrime T h hV', Subgroup.mem_map]
  constructor
  · intro hd
    exact ⟨d, Subgroup.mem_subgroupOf.mpr ⟨d.2.1, hd⟩, rfl⟩
  · rintro ⟨d', hd', e⟩
    rw [← towerGaloisHom_injective_atEveryPrime T V e]
    exact (Subgroup.mem_subgroupOf.mp hd').2

theorem finrank_fixedIntermediateField_eq_relIndex₃_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) :
    Module.finrank (T.M V) (fixedIntermediateField₆AtEveryPrime T h) = (T.D ⊓ V').relIndex (T.D ⊓ V) := by
  have : IsGalois (T.M V) T.KK := isGalois_fixedField_tower_atEveryPrime T V
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedIntermediateField_eq_map₂_atEveryPrime T h hV hV',
    Subgroup.index_map_of_bijective ⟨towerGaloisHom_injective_atEveryPrime T V, towerGaloisHom_surjective_atEveryPrime T V hV⟩]
  rfl

theorem relIndex_inf_ne_zero_of_isOpen₃_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV' : IsOpen (V' : Set X.F)) :
    (T.D ⊓ V').relIndex (T.D ⊓ V) ≠ 0 := by
  have : Finite (X.F ⧸ V') := V'.quotient_finite_of_isOpen hV'
  have : V'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have e : (T.D ⊓ V').subgroupOf (T.D ⊓ V) = V'.subgroupOf (T.D ⊓ V) := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    exact ⟨fun h => h.2, fun h' => ⟨x.2.1, h'⟩⟩
  rw [Subgroup.relIndex, e]
  exact Subgroup.FiniteIndex.index_ne_zero

def fixedIntermediateFieldEquivAtEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) : fixedIntermediateField₆AtEveryPrime T h ≃ₗ[RatFunc (Qb p)] T.M V' where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end

end AbsoluteGrothendieck.CrossedProductTowers.GA
