import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.RatioStabiliserSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormKillingGenerator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem mem_D_of_full₂_atEveryPrime (T : PreAtEveryPrime A) (hF : T.Full) (d : X.F) : d ∈ T.D := by
  show SemidirectProduct.inl d ∈ T.E
  rw [hF.1]; exact Subgroup.mem_top _

theorem action_mul_of_full_atEveryPrime (T : PreAtEveryPrime A) (hF : T.Full) (d d' : X.F) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  rw [geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime (mem_D_of_full₂_atEveryPrime T hF _), geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime (mem_D_of_full₂_atEveryPrime T hF d), geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime (mem_D_of_full₂_atEveryPrime T hF d')]
  have : (⟨SemidirectProduct.inl (d * d'), mem_D_of_full₂_atEveryPrime T hF _⟩ : T.E) =
      ⟨SemidirectProduct.inl d, mem_D_of_full₂_atEveryPrime T hF d⟩ * ⟨SemidirectProduct.inl d', mem_D_of_full₂_atEveryPrime T hF d'⟩ :=
    Subtype.ext (map_mul SemidirectProduct.inl d d')
  rw [this, map_mul]; rfl

theorem action_one_of_full_atEveryPrime (T : PreAtEveryPrime A) (hF : T.Full) (z : T.KK) : T.a 1 z = z := by
  rw [geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime (mem_D_of_full₂_atEveryPrime T hF _)]
  have : (⟨SemidirectProduct.inl (1 : X.F), mem_D_of_full₂_atEveryPrime T hF _⟩ : T.E) = 1 :=
    Subtype.ext (map_one SemidirectProduct.inl)
  rw [this, map_one]; rfl

def fxNAtEveryPrime (T : PreAtEveryPrime A) (hF : T.Full) (V : Subgroup X.F) : Subgroup X.F where
  carrier := FixAtEveryPrime T.toPre0AtEveryPrime V
  one_mem' := fun a _ => action_one_of_full_atEveryPrime T hF a
  mul_mem' := fun {m m'} hm hm' a ha => by rw [action_mul_of_full_atEveryPrime T hF, hm' a ha, hm a ha]
  inv_mem' := fun {m} hm a ha => by
    have h1 := action_mul_of_full_atEveryPrime T hF m⁻¹ m a
    rw [inv_mul_cancel, action_one_of_full_atEveryPrime T hF, hm a ha] at h1
    exact h1.symm

theorem mem_fixedField_of_mem_curve_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (z : T.KK)
    (hz : z ∈ T.CoverFunctionField V) : z ∈ T.M V := by
  have hle : T.CoverFunctionField V ≤ (T.M V).restrictScalars (Qb p) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact (IntermediateField.mem_restrictScalars _).mpr
      ((T.M V).div_mem (characterDifferential_mem_atEveryPrime h.gal h.om T hV hw hg) (characterDifferential_mem_atEveryPrime h.gal h.om T hV hw' hg'))
  exact (IntermediateField.mem_restrictScalars _).mp (hle hz)

theorem subset_ratio_stabilizer_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) (hF : T.Full) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    (V : Set X.F) ⊆ FixAtEveryPrime T.toPre0AtEveryPrime V := fun v hv a ha =>
  mem_fixedField_of_mem_curve_atEveryPrime h T hV a ha v ⟨mem_D_of_full₂_atEveryPrime T hF v, hv⟩

theorem top_open_atEveryPrime : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := by
  rw [Subgroup.coe_top]; exact isOpen_univ

theorem exists_apply_eq_of_agree_on_base_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) {Ω : Type} [Field Ω] (io io' : T.KK →+* Ω)
    (hag : ∀ a ∈ T.M ⊤, io' a = io a) (z : T.KK) : ∃ z', io z' = io' z := by
  have hG := h.gal X A T.toPre0AtEveryPrime ⊤ top_open_atEveryPrime
  haveI := hG.2.1
  have hN : Normal (T.M ⊤) T.KK := inferInstance
  have hi : IsIntegral (T.M ⊤) z := hN.isIntegral z
  have hs := hN.splits z
  have h0 : (minpoly (T.M ⊤) z).map (algebraMap (T.M ⊤) T.KK) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hi)
  have hmap : ((minpoly (T.M ⊤) z).map (algebraMap (T.M ⊤) T.KK)).map io =
      ((minpoly (T.M ⊤) z).map (algebraMap (T.M ⊤) T.KK)).map io' := by
    rw [Polynomial.map_map, Polynomial.map_map,
      show io.comp (algebraMap (T.M ⊤) T.KK) = io'.comp (algebraMap (T.M ⊤) T.KK) from
        RingHom.ext fun a => (hag a a.2).symm]
  have hroot : (((minpoly (T.M ⊤) z).map (algebraMap (T.M ⊤) T.KK)).map io).IsRoot (io' z) := by
    rw [hmap, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom,
      Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
  obtain ⟨z', hz'⟩ := hs.mem_range_of_isRoot h0 hroot
  exact ⟨z', hz'⟩

theorem galois_exists_action_of_agree_on_base_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) {Ω : Type} [Field Ω] (io io' : T.KK →+* Ω)
    (hag : ∀ a ∈ T.M ⊤, io' a = io a) : ∃ m : X.F, ∀ a, io' a = io (T.a m a) := by
  choose σ hσ using exists_apply_eq_of_agree_on_base_atEveryPrime h T io io' hag
  have hinj := io.injective
  let φ : T.KK →ₐ[T.M ⊤] T.KK :=
    { toFun := σ
      map_one' := hinj (by rw [hσ, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hσ, map_mul, map_mul, hσ, hσ])
      map_zero' := hinj (by rw [hσ, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hσ, map_add, map_add, hσ, hσ])
      commutes' := fun r => hinj (by rw [hσ]; exact hag _ r.2) }
  have hG := h.gal X A T.toPre0AtEveryPrime ⊤ top_open_atEveryPrime
  haveI := hG.2.1
  have hb := AlgHom.normal_bijective _ _ _ φ
  obtain ⟨d, ⟨_, hd⟩, -⟩ := hG.2.2.1 (AlgEquiv.ofBijective φ hb)
  exact ⟨d, fun a => by rw [← hσ a, ← hd a]; rfl⟩

theorem exists_mem_fix_of_agree_on_ratios_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) (V : Subgroup X.F) {Ω : Type} [Field Ω] (io io' : T.KK →+* Ω)
    (hB : BigAtEveryPrime T.toPre0AtEveryPrime V) (hag : ∀ a ∈ T.CoverFunctionField V, io' a = io a) :
    ∃ m ∈ FixAtEveryPrime T.toPre0AtEveryPrime V, ∀ a, io' a = io (T.a m a) := by
  obtain ⟨m, hm⟩ := galois_exists_action_of_agree_on_base_atEveryPrime h T io io' fun a ha => hag a (hB a ha)
  exact ⟨m, fun a ha => io.injective (by rw [← hm a, hag a ha]), hm⟩

end

end AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
