import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.ProPGaloisGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (V : Subgroup X.F)

instance ga_tower : IsScalarTower (Qb p) (T.M V) T.KK :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem comap_valuation_le_iff₆ {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) {a t : K}
    (ht : t ≠ 0) : (O.comap f).valuation a ≤ (O.comap f).valuation t ↔ O.valuation (f a) ≤ O.valuation (f t) := by
  have hft : f t ≠ 0 := (map_ne_zero_iff f f.injective).2 ht
  have h1 : (O.comap f).valuation a ≤ (O.comap f).valuation t ↔ a / t ∈ O.comap f := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).2 ht))]
  have h2 : O.valuation (f a) ≤ O.valuation (f t) ↔ f a / f t ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).2 hft))]
  rw [h1, h2, ValuationSubring.mem_comap, map_div₀]

theorem comap_place_fixedField_ne_top (O : Place (Qb p) T.KK) : O.1.comap (algebraMap (T.M V) T.KK) ≠ ⊤ := by
  intro htop
  apply O.2.2
  rw [eq_top_iff]
  intro z _
  have hall : ∀ c : T.M V, algebraMap (T.M V) T.KK c ∈ O.1 := fun c => by
    have : c ∈ O.1.comap (algebraMap (T.M V) T.KK) := by rw [htop]; exact ValuationSubring.mem_top _
    exact this
  obtain ⟨P, hPm, hPz⟩ := (normal_tower_over_fixedField₃ T V).isIntegral z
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

def placeUnderFixedField₂ (O : Place (Qb p) T.KK) : Place (Qb p) (T.M V) :=
  ⟨O.1.comap (algebraMap (T.M V) T.KK), fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact O.2.1 c,
    comap_place_fixedField_ne_top T V O⟩

theorem placeUnderFixedField_val (O : Place (Qb p) T.KK) : (placeUnderFixedField₂ T V O).1 = O.1.comap (algebraMap (T.M V) T.KK) := rfl

theorem parameter_of_isUnif_placeUnderFixedField (O : Place (Qb p) T.KK) {t : T.M V} (ht : IsUnif (placeUnderFixedField₂ T V O) t) : T.Par V O (t : T.KK) := by
  obtain ⟨h0, h1, h2⟩ := ht
  refine ⟨t.2, fun h => h0 (Subtype.ext h), (comap_valuation_lt_one_iff₆ _ O.1 t).mp h1, fun z hz hzv => ?_⟩
  have h3 := h2 ⟨z, hz⟩ ((comap_valuation_lt_one_iff₆ (algebraMap (T.M V) T.KK) O.1 ⟨z, hz⟩).mpr hzv)
  exact (comap_valuation_le_iff₆ (algebraMap (T.M V) T.KK) O.1 h0).mp h3

theorem exists_isUnif_and_parameter₂ (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) :
    ∃ t : T.M V, IsUnif (placeUnderFixedField₂ T V O) t ∧ T.Par V O (t : T.KK) := by
  have := finiteDimensional_fixedField_of_isOpen₆ T hV
  obtain ⟨t, ht⟩ := exists_isUnif_thm (placeUnderFixedField₂ T V O)
  exact ⟨t, ht, parameter_of_isUnif_placeUnderFixedField T V O ht⟩

theorem valuation_eq_of_parameter₃ {O : Place (Qb p) T.KK} {t t' : T.KK} (ht : T.Par V O t) (ht' : T.Par V O t') :
    O.1.valuation t = O.1.valuation t' :=
  le_antisymm (ht'.2.2.2 t ht.1 ht.2.2.1) (ht.2.2.2 t' ht'.1 ht'.2.2.1)

theorem places_same_trace_iff_conjugate (hV : IsOpen (V : Set X.F)) (O O' : Place (Qb p) T.KK) :
    (∀ z ∈ T.M V, z ∈ O.1 ↔ z ∈ O'.1) ↔ ∃ d ∈ V, T.MapsPlaceTo₄ d O O' := by
  constructor
  · intro h
    have : IsGalois (T.M V) T.KK := isGalois_tower_over_fixedField₃ T V
    obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := T.M V) O.1 O'.1 fun x => h x x.2
    obtain ⟨d, rfl⟩ := toTowerGaloisGroup_surjective T V hV δ
    refine ⟨d, d.2.2, d.2.1, fun z => ?_⟩
    rw [hδ z, toTowerGaloisGroup_apply]
  · rintro ⟨d, hdV, hd, hm⟩ z hz
    rw [hm z, hz d ⟨hd, hdV⟩]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
