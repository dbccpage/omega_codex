import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Places
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.FunctionFields

namespace AbsoluteGrothendieck.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

instance ga_tower_atEveryPrime : IsScalarTower (Qb p) (T.M V) T.KK :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem comap_fixedField_ne_top₂_atEveryPrime (O : Place (Qb p) T.KK) : O.1.comap (algebraMap (T.M V) T.KK) ≠ ⊤ := by
  intro htop
  apply O.2.2
  rw [eq_top_iff]
  intro z _
  have hall : ∀ c : T.M V, algebraMap (T.M V) T.KK c ∈ O.1 := fun c => by
    have : c ∈ O.1.comap (algebraMap (T.M V) T.KK) := by rw [htop]; exact ValuationSubring.mem_top _
    exact this
  obtain ⟨P, hPm, hPz⟩ := (normal_fixedField_tower_atEveryPrime T V).isIntegral z
  have hl : P.map (algebraMap (T.M V) T.KK) ∈ lifts (O.1.subtype) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, hall _⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic hl (hPm.map _)
  have hint : IsIntegral O.1 z := by
    refine ⟨Q, hQm, ?_⟩
    rw [eval₂_eq_eval_map]
    have e : Q.map (algebraMap O.1 T.KK) = P.map (algebraMap (T.M V) T.KK) := hQ
    rw [e, ← eval₂_eq_eval_map]
    exact hPz
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

def fixedFieldPlaceAtEveryPrime (O : Place (Qb p) T.KK) : Place (Qb p) (T.M V) :=
  ⟨O.1.comap (algebraMap (T.M V) T.KK), fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact O.2.1 c,
    comap_fixedField_ne_top₂_atEveryPrime T V O⟩

theorem fixedFieldPlace_val_atEveryPrime (O : Place (Qb p) T.KK) : (fixedFieldPlaceAtEveryPrime T V O).1 = O.1.comap (algebraMap (T.M V) T.KK) := rfl

theorem par_of_isUnif_fixedFieldPlace_atEveryPrime (O : Place (Qb p) T.KK) {t : T.M V} (ht : IsUnif (fixedFieldPlaceAtEveryPrime T V O) t) : T.Par V O (t : T.KK) := by
  obtain ⟨h0, h1, h2⟩ := ht
  refine ⟨t.2, fun h => h0 (Subtype.ext h), (comap_valuation_lt_one_iff₆ _ O.1 t).mp h1, fun z hz hzv => ?_⟩
  have h3 := h2 ⟨z, hz⟩ ((comap_valuation_lt_one_iff₆ (algebraMap (T.M V) T.KK) O.1 ⟨z, hz⟩).mpr hzv)
  exact (comap_valuation_le_iff₅ (algebraMap (T.M V) T.KK) O.1 h0).mp h3

theorem exists_isUnif_fixedFieldPlace_and_par_atEveryPrime (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) :
    ∃ t : T.M V, IsUnif (fixedFieldPlaceAtEveryPrime T V O) t ∧ T.Par V O (t : T.KK) := by
  have := finiteDimensional_ratFunc_fixedField₃_atEveryPrime T hV
  obtain ⟨t, ht⟩ := exists_isUnif_thm (fixedFieldPlaceAtEveryPrime T V O)
  exact ⟨t, ht, par_of_isUnif_fixedFieldPlace_atEveryPrime T V O ht⟩

theorem valuation_eq_of_par_atEveryPrime {O : Place (Qb p) T.KK} {t t' : T.KK} (ht : T.Par V O t) (ht' : T.Par V O t') :
    O.1.valuation t = O.1.valuation t' :=
  le_antisymm (ht'.2.2.2 t ht.1 ht.2.2.1) (ht.2.2.2 t' ht'.1 ht'.2.2.1)

theorem places_agree_on_fixedField_iff_exists_mv_atEveryPrime (hV : IsOpen (V : Set X.F)) (O O' : Place (Qb p) T.KK) :
    (∀ z ∈ T.M V, z ∈ O.1 ↔ z ∈ O'.1) ↔ ∃ d ∈ V, T.MapsPlaceTo₃ d O O' := by
  constructor
  · intro h
    have : IsGalois (T.M V) T.KK := isGalois_fixedField_tower_atEveryPrime T V
    obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := T.M V) O.1 O'.1 fun x => h x x.2
    obtain ⟨d, rfl⟩ := towerGaloisHom_surjective_atEveryPrime T V hV δ
    refine ⟨d, d.2.2, d.2.1, fun z => ?_⟩
    rw [hδ z, towerGaloisHom_apply_atEveryPrime]
  · rintro ⟨d, hdV, hd, hm⟩ z hz
    rw [hm z, hz d ⟨hd, hdV⟩]

end

end AbsoluteGrothendieck.CrossedProductTowers.GA
