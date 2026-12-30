import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.TowerGaloisGroup

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A)

def relativeFixedField₂ {V V' : Subgroup X.F} (h : V' ≤ V) : IntermediateField (T.M V) T.KK :=
  Subfield.toIntermediateField (T.M V').toSubfield fun x => tower_fixed_field_antitone T h x.2

theorem mem_relativeFixedField_iff {V V' : Subgroup X.F} (h : V' ≤ V) (z : T.KK) : z ∈ relativeFixedField₂ T h ↔ z ∈ T.M V' := Iff.rfl

theorem toTowerGaloisGroup_mem_fixingSubgroup_iff {V V' : Subgroup X.F} (h : V' ≤ V) (hV' : IsOpen (V' : Set X.F)) (d : ↥(T.D ⊓ V)) :
    toTowerGaloisGroup T V d ∈ (relativeFixedField₂ T h).fixingSubgroup ↔ (d : X.F) ∈ V' := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hf
    let γ : T.KK ≃ₐ[T.M V'] T.KK := AlgEquiv.ofRingEquiv (f := infSubgroupTowerAction T V d) (fun x => by
      show infSubgroupTowerAction T V d (x : T.KK) = x
      rw [infSubgroupTowerAction_apply, ← toTowerGaloisGroup_apply]; exact hf _ x.2)
    obtain ⟨d'', ⟨hd'', hγ⟩, -⟩ := existsUnique_mem_inf_eq_towerAlgEquiv T V' hV' γ
    have e : (d : X.F) = d'' := galoisTowerAction_faithful T d.2.1 hd''.1 fun z => by
      rw [← hγ z]; exact (infSubgroupTowerAction_apply T V d z).symm
    rw [e]; exact hd''.2
  · intro hd x hx
    rw [toTowerGaloisGroup_apply]
    exact hx _ ⟨d.2.1, hd⟩

theorem fixingSubgroup_relativeFixedField₂ {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) :
    (relativeFixedField₂ T h).fixingSubgroup = ((T.D ⊓ V').subgroupOf (T.D ⊓ V)).map (toTowerGaloisGroup T V) := by
  ext σ
  obtain ⟨d, rfl⟩ := toTowerGaloisGroup_surjective T V hV σ
  rw [toTowerGaloisGroup_mem_fixingSubgroup_iff T h hV', Subgroup.mem_map]
  constructor
  · intro hd
    exact ⟨d, Subgroup.mem_subgroupOf.mpr ⟨d.2.1, hd⟩, rfl⟩
  · rintro ⟨d', hd', e⟩
    rw [← toTowerGaloisGroup_injective T V e]
    exact (Subgroup.mem_subgroupOf.mp hd').2

theorem finrank_relativeFixedField₂ {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) :
    Module.finrank (T.M V) (relativeFixedField₂ T h) = (T.D ⊓ V').relIndex (T.D ⊓ V) := by
  have : IsGalois (T.M V) T.KK := isGalois_tower_over_fixedField₃ T V
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_relativeFixedField₂ T h hV hV',
    Subgroup.index_map_of_bijective ⟨toTowerGaloisGroup_injective T V, toTowerGaloisGroup_surjective T V hV⟩]
  rfl

theorem relIndex_inf_ne_zero_of_isOpen₄ {V V' : Subgroup X.F} (h : V' ≤ V) (hV' : IsOpen (V' : Set X.F)) :
    (T.D ⊓ V').relIndex (T.D ⊓ V) ≠ 0 := by
  have : Finite (X.F ⧸ V') := V'.quotient_finite_of_isOpen hV'
  have : V'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have e : (T.D ⊓ V').subgroupOf (T.D ⊓ V) = V'.subgroupOf (T.D ⊓ V) := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    exact ⟨fun h => h.2, fun h' => ⟨x.2.1, h'⟩⟩
  rw [Subgroup.relIndex, e]
  exact Subgroup.FiniteIndex.index_ne_zero

def relativeFixedFieldEquiv₂ {V V' : Subgroup X.F} (h : V' ≤ V) : relativeFixedField₂ T h ≃ₗ[RatFunc (Qb p)] T.M V' where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
