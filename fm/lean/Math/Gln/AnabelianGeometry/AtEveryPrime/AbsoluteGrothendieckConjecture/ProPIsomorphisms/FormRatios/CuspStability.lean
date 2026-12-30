import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.FormRatios.CuspStability
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.FormsWithCuspValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Statement

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.FormRatios
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8 AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem mem_geometric_group_of_full_atEveryPrime (T : PreAtEveryPrime A) (hF : IsFullTowerAtEveryPrime T.toPre0AtEveryPrime) (d : X.F) : d ∈ T.D := by
  show SemidirectProduct.inl d ∈ T.E
  rw [hF.1]; exact Subgroup.mem_top _

theorem exists_moves_cusp_place_atEveryPrime (T : PreAtEveryPrime A) (hF : IsFullTowerAtEveryPrime T.toPre0AtEveryPrime) {O0 : Place (Qb p) T.KK} {c : Fin X.n} {t : X.F}
    (hO0 : ∀ d, T.MapsPlaceTo₃ d O0 O0 ↔ d ∈ Cyc (t * X.x c * t⁻¹)) (m : X.F) :
    ∃ O1 : Place (Qb p) T.KK, T.MapsPlaceTo₃ m O0 O1 ∧ ∀ d, T.MapsPlaceTo₃ d O1 O1 ↔ d ∈ Cyc ((m * t) * X.x c * (m * t)⁻¹) := by
  obtain ⟨O1, hO1⟩ := exists_movesPlace_to_atEveryPrime T.toPre0AtEveryPrime (mem_geometric_group_of_full_atEveryPrime T hF m⁻¹) O0
  have hm : T.MapsPlaceTo₃ m O0 O1 := by simpa using movesPlace_inv₂_atEveryPrime T.toPre0AtEveryPrime hO1
  refine ⟨O1, hm, fun d => ?_⟩
  have hconj : ∀ u : X.F, u ∈ Cyc ((m * t) * X.x c * (m * t)⁻¹) ↔ m⁻¹ * u * m ∈ Cyc (t * X.x c * t⁻¹) := by
    intro u
    rw [AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc t]
    constructor <;> intro hu <;> convert hu using 1 <;> group
  rw [hconj]
  constructor
  · intro hd
    have h1 := movesPlace_mul₂_atEveryPrime T.toPre0AtEveryPrime (movesPlace_mul₂_atEveryPrime T.toPre0AtEveryPrime hm hd) hO1
    rw [← hO0]; convert h1 using 1; group
  · intro hd
    have h1 := movesPlace_mul₂_atEveryPrime T.toPre0AtEveryPrime (movesPlace_mul₂_atEveryPrime T.toPre0AtEveryPrime hO1 ((hO0 _).2 hd)) hm
    convert h1 using 1; group

theorem exists_eq_mul_mem_cyc_of_fixes_ratios_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) (hF : IsFullTowerAtEveryPrime T.toPre0AtEveryPrime) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (h3 : W83.T3AtEveryPrime X V) {m : X.F} (hm : m ∈ W83.FixAtEveryPrime T.toPre0AtEveryPrime V) (c : Fin X.n) (t : X.F) :
    ∃ v ∈ V, ∃ i ∈ Cyc (t * X.x c * t⁻¹), m = v * i := by
  obtain ⟨N, ci, ti, y, hD, hcy, hr⟩ := exists_cusp_data_of_isOpen_atEveryPrime (A := A) h hV
  have hN := t3_card_atEveryPrime X V h3 N ci ti hD
  obtain ⟨i0, ⟨hc0, v0, hv0, s0, hs0, ht0⟩, -⟩ := hD c t
  obtain ⟨i1, ⟨hc1, v1, hv1, s1, hs1, ht1⟩, -⟩ := hD c (m * t)
  by_cases h01 : i0 = i1
  · subst h01
    refine ⟨v1 * v0⁻¹, V.mul_mem hv1 (V.inv_mem hv0), t * (s0⁻¹ * s1) * t⁻¹, ?_, ?_⟩
    · rw [AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc]
      have e : t⁻¹ * (t * (s0⁻¹ * s1) * t⁻¹) * t = s0⁻¹ * s1 := by group
      rw [e]; exact (Cyc _).mul_mem ((Cyc _).inv_mem hs0) hs1
    · have hti : ti i0 = v0⁻¹ * t * s0⁻¹ := by rw [ht0]; group
      calc m = m * t * t⁻¹ := by group
        _ = v1 * ti i0 * s1 * t⁻¹ := by rw [ht1]
        _ = v1 * v0⁻¹ * (t * (s0⁻¹ * s1) * t⁻¹) := by rw [hti]; group
  · exfalso
    obtain ⟨i2, h20, h21⟩ := exists_fin_ne_and_ne hN i0 i1
    obtain ⟨w, hw, hwv⟩ := hr (fxR i0 i2) (sum_cusp_values_eq i0 i2)
    obtain ⟨w', hw', hwv'⟩ := hr (fxR i1 i2) (sum_cusp_values_eq i1 i2)
    obtain ⟨g, hg⟩ := exists_characterDifferential_atEveryPrime h.gal h.om T hV hw
    obtain ⟨g', hg'⟩ := exists_characterDifferential_atEveryPrime h.gal h.om T hV hw'
    obtain ⟨O0, hO0, -⟩ := hF.2.1 c t
    obtain ⟨O1, hmv, hO1⟩ := exists_moves_cusp_place_atEveryPrime T hF hO0 m
    have hG := (h.gal X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1
    obtain ⟨ν0, hν0, -⟩ := (hG O0).2
    obtain ⟨ν1, hν1, -⟩ := (hG O1).2
    have hy0 := hcy i0
    rw [hc0] at hy0
    have hy1 := hcy i1
    rw [hc1] at hy1
    have k0 := fun u (hu : u ∈ WeightOneHomomorphismsAtEveryPrime A V) => generator_eq_zero_iff_of_cyc_eq_atEveryPrime T hV hO0 hν0 hv0 hs0 ht0 hy0 hu
    have k1 := fun u (hu : u ∈ WeightOneHomomorphismsAtEveryPrime A V) => generator_eq_zero_iff_of_cyc_eq_atEveryPrime T hV hO1 hν1 hv1 hs1 ht1 hy1 hu
    have a0 : w ν0 ≠ 0 := fun h0 => zc_one_ne_zero (by
      have := (k0 w hw).1 h0; rwa [hwv, ratioStabiliser_residueValue _ _ _ (Ne.symm h20), if_pos rfl] at this)
    have a1 : w' ν0 = 0 := by
      rw [k0 w' hw', hwv', ratioStabiliser_residueValue _ _ _ (Ne.symm h20), if_neg h01, map_zero]
    have b0 : w ν1 = 0 := by
      rw [k1 w hw, hwv, ratioStabiliser_residueValue _ _ _ (Ne.symm h21), if_neg (Ne.symm h01), map_zero]
    have b1 : w' ν1 ≠ 0 := fun h0 => zc_one_ne_zero (by
      have := (k1 w' hw').1 h0; rwa [hwv', ratioStabiliser_residueValue _ _ _ (Ne.symm h21), if_pos rfl] at this)
    obtain ⟨hg0, l0⟩ := valuation_div_lt_one_of_generator_eq_zero_atEveryPrime h T hV hν0 hw hw' hg hg' a0 a1
    obtain ⟨hg0', l1⟩ := valuation_div_lt_one_of_generator_eq_zero_atEveryPrime h T hV hν1 hw' hw hg' hg b1 b0
    have hq : g' / g ∈ T.CoverFunctionField V := IntermediateField.subset_adjoin _ _ ⟨g', ⟨w', hw', hg'⟩, g, ⟨w, hw, hg⟩, rfl⟩
    have hin0 : g' / g ∈ O0.1 := (O0.1.valuation_le_one_iff _).mp l0.le
    have hin1 : g' / g ∈ O1.1 := by
      have := (hmv.2 (g' / g)).1 hin0
      rwa [hm _ hq] at this
    have le1 := (O1.1.valuation_le_one_iff _).mpr hin1
    have e1 : g' / g * (g / g') = 1 := by field_simp
    have := congrArg O1.1.valuation e1
    rw [map_one, map_mul] at this
    have hlt : O1.1.valuation (g' / g) * O1.1.valuation (g / g') < 1 :=
      lt_of_le_of_lt (mul_le_mul_left le1 _) (by rw [one_mul]; exact l1)
    rw [this] at hlt
    exact lt_irrefl _ hlt

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.FormRatios
