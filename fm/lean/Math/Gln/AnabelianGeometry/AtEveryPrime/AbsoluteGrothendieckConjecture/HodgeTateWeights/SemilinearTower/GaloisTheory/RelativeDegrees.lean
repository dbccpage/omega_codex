import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.RelativeDegrees
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.TowerGaloisGroup

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

def relativeFixedField₂AtEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) : IntermediateField (T.M V) T.KK :=
  Subfield.toIntermediateField (T.M V').toSubfield fun x => tower_fixed_field_antitone_atEveryPrime T h x.2

theorem toTowerGaloisGroup_mem_fixingSubgroup_iff_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV' : IsOpen (V' : Set X.F)) (d : ↥(T.D ⊓ V)) :
    toTowerGaloisGroupAtEveryPrime T V d ∈ (relativeFixedField₂AtEveryPrime T h).fixingSubgroup ↔ (d : X.F) ∈ V' := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hf
    let γ : T.KK ≃ₐ[T.M V'] T.KK := AlgEquiv.ofRingEquiv (f := infSubgroupTowerActionAtEveryPrime T V d) (fun x => by
      show infSubgroupTowerActionAtEveryPrime T V d (x : T.KK) = x
      rw [infSubgroupTowerAction_apply_atEveryPrime, ← toTowerGaloisGroup_apply_atEveryPrime]; exact hf _ x.2)
    obtain ⟨d'', ⟨hd'', hγ⟩, -⟩ := existsUnique_mem_inf_eq_towerAlgEquiv_atEveryPrime T V' hV' γ
    have e : (d : X.F) = d'' := galoisTowerAction_faithful_atEveryPrime T d.2.1 hd''.1 fun z => by
      rw [← hγ z]; exact (infSubgroupTowerAction_apply_atEveryPrime T V d z).symm
    rw [e]; exact hd''.2
  · intro hd x hx
    rw [toTowerGaloisGroup_apply_atEveryPrime]
    exact hx _ ⟨d.2.1, hd⟩

theorem fixingSubgroup_relativeFixedField₂_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) :
    (relativeFixedField₂AtEveryPrime T h).fixingSubgroup = ((T.D ⊓ V').subgroupOf (T.D ⊓ V)).map (toTowerGaloisGroupAtEveryPrime T V) := by
  ext σ
  obtain ⟨d, rfl⟩ := toTowerGaloisGroup_surjective_atEveryPrime T V hV σ
  rw [toTowerGaloisGroup_mem_fixingSubgroup_iff_atEveryPrime T h hV', Subgroup.mem_map]
  constructor
  · intro hd
    exact ⟨d, Subgroup.mem_subgroupOf.mpr ⟨d.2.1, hd⟩, rfl⟩
  · rintro ⟨d', hd', e⟩
    rw [← toTowerGaloisGroup_injective_atEveryPrime T V e]
    exact (Subgroup.mem_subgroupOf.mp hd').2

theorem finrank_relativeFixedField₂_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) :
    Module.finrank (T.M V) (relativeFixedField₂AtEveryPrime T h) = (T.D ⊓ V').relIndex (T.D ⊓ V) := by
  have : IsGalois (T.M V) T.KK := isGalois_tower_over_fixedField₃_atEveryPrime T V
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_relativeFixedField₂_atEveryPrime T h hV hV',
    Subgroup.index_map_of_bijective ⟨toTowerGaloisGroup_injective_atEveryPrime T V, toTowerGaloisGroup_surjective_atEveryPrime T V hV⟩]
  rfl

theorem relIndex_inf_ne_zero_of_isOpen₄_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV' : IsOpen (V' : Set X.F)) :
    (T.D ⊓ V').relIndex (T.D ⊓ V) ≠ 0 := by
  have : Finite (X.F ⧸ V') := V'.quotient_finite_of_isOpen hV'
  have : V'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have e : (T.D ⊓ V').subgroupOf (T.D ⊓ V) = V'.subgroupOf (T.D ⊓ V) := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    exact ⟨fun h => h.2, fun h' => ⟨x.2.1, h'⟩⟩
  rw [Subgroup.relIndex, e]
  exact Subgroup.FiniteIndex.index_ne_zero

def relativeFixedFieldEquiv₂AtEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) : relativeFixedField₂AtEveryPrime T h ≃ₗ[RatFunc (Qb p)] T.M V' where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
