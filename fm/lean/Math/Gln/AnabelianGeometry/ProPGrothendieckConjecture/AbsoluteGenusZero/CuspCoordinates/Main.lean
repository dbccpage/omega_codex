import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspCoordinates.Valuation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.InvariantRoot

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.SurfaceActionLimitTower IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F}
  {C : Set (ValuationSubring M)} {h : Ge M →* P} {O : Subgroup P} {y : F} {u : Subgroup P → Cusp₂ S → k} {w : Subgroup P → F} {a b c d : Cusp₂ S} {V W : ValuationSubring F}
theorem crossRatio_eq_div_mul_div (a b c d : k) : xr a b c d = (c - b) / (c - a) * ((d - a) / (d - b)) := by rw [xr, div_mul_div_comm, mul_comm (c - b), mul_comm (c - a)]
theorem normalisedCoordinate_eq_const_mul_div : wn u w O a b c = algebraMap k F ((u O c - u O b) / (u O c - u O a)) * ((w O - algebraMap k F (u O a)) / (w O - algebraMap k F (u O b))) := by
  rw [wn, crossRatio_eq_div_mul_div, map_div₀, map_sub, map_sub]
variable (H : IsLayerCoordinate h O (w O) (u O)) (s : ∀ a b, u O a = u O b ↔ SameCuspClass O a b)
include s
theorem coordinate_ratio_ne_zero_of_tp (t : ThreeDistinctCuspClasses O a b c) : (u O c - u O b) / (u O c - u O a) ≠ 0 := div_ne_zero (sub_ne_zero.2 (mt (s _ _).1 t.2.2)) (sub_ne_zero.2 (mt (s _ _).1 t.2.1))
include H
theorem vl_normalisedCoordinate_cr (t : ¬ SameCuspClass O d b) (v : IsPlaceTrivialOnConstants k V) (e : InertiaImage h V = Set.range d.1) : MarkedLine.HasValueAtPlace₄ V (wn u w O a b c) (cr u O a b c d) := by
  have o := sub_ne_zero.2 (mt (s _ _).1 t)
  rw [normalisedCoordinate_eq_const_mul_div, cr, crossRatio_eq_div_mul_div]
  exact (MarkedLine.hasValueAtPlace_algebraMap_const _).mul v (.div v ((div_mul_cancel₀ _ o).symm ▸ MarkedLine.HasValueAtPlace₄.sub (H.2.2 V d v e) (MarkedLine.hasValueAtPlace_algebraMap_const _)) (MarkedLine.HasValueAtPlace₄.sub (H.2.2 V d v e) (MarkedLine.hasValueAtPlace_algebraMap_const _)) o)
theorem valuation_lt_one_at_zero (t : ¬ SameCuspClass O a b) (v : IsPlaceTrivialOnConstants k V) (e : InertiaImage h V = Set.range a.1) : V.valuation (wn u w O a b c) < 1 := by simpa [MarkedLine.HasValueAtPlace₄, cr, xr] using vl_normalisedCoordinate_cr (a := a) (c := c) H s t v e
theorem valuation_inv_lt_one_at_pole (t : ¬ SameCuspClass O a b) (v : IsPlaceTrivialOnConstants k V) (e : InertiaImage h V = Set.range b.1) : V.valuation (wn u w O a b c)⁻¹ < 1 := by
  rw [wn, xr, inv_div]; exact valuation_lt_one_at_zero H s (mt .symm t) v e
theorem value_eq_one_at_third_point (t : ThreeDistinctCuspClasses O a b c) (v : IsPlaceTrivialOnConstants k V) (e : InertiaImage h V = Set.range c.1) : MarkedLine.HasValueAtPlace₄ V (wn u w O a b c) (1 : k) := by
  have := vl_normalisedCoordinate_cr (a := a) (c := c) H s t.2.2 v e
  rwa [cr, crossRatio_eq_div_mul_div, ← inv_div (u O c - u O b), mul_inv_cancel₀ (coordinate_ratio_ne_zero_of_tp s t)] at this
theorem gn_normalisedCoordinate (cv : Cv M C) (t : ThreeDistinctCuspClasses O a b c) : GeneratesLevelField h O (wn u w O a b c) := by
  rw [normalisedCoordinate_eq_const_mul_div]; exact (H.gn.of_eq (mobius_adjoin_sub_div_sub_eq_adjoin (transcendental_of_le_adjoin_simple cv H.1) (mt (s _ _).1 t.1))).of_eq (adjoin_simple_algebraMap_mul _ (coordinate_ratio_ne_zero_of_tp s t))
theorem exists_eq_const_mul_normalisedCoordinate [IsAlgClosed k] [CharZero k] [IsAlgClosed F] (mb : RationalGeneratorsMoebiusRelated) (cv : Cv M C) (t : ThreeDistinctCuspClasses O a b c) (g : GeneratesLevelField h O y) {U} (i : IsPlaceTrivialOnConstants k V) (j : IsPlaceTrivialOnConstants k W) (q : IsPlaceTrivialOnConstants k U) (e : InertiaImage h V = Set.range a.1)
    (f : InertiaImage h W = Set.range b.1) (o : InertiaImage h U = Set.range c.1) (l : V.valuation y < 1) (m : W.valuation y⁻¹ < 1) : ∃ x : k, y = algebraMap k F x * wn u w O a b c ∧ MarkedLine.HasValueAtPlace₄ U y x := by
  have g' := gn_normalisedCoordinate H s cv t
  obtain ⟨x, -, rfl⟩ := exists_eq_const_mul_of_same_zero_pole mb (transcendental_of_le_adjoin_simple cv g'.1) (g'.eq cv g) i j (valuation_lt_one_at_zero H s t.1 i e) l (valuation_inv_lt_one_at_pole H s t.1 j f) m
  exact ⟨x, rfl, by simpa using (MarkedLine.hasValueAtPlace_algebraMap_const x).mul q (value_eq_one_at_third_point H s t q o)⟩
end
theorem cuspCoordinates_of_layersGenusZero (ly : LayersGenusZero) (mb : RationalGeneratorsMoebiusRelated) : ATb := by
  intro p _ n P _ _ _ S F _ _ _ M C h p2 mc ζ u w z H
  have cv := mc.1
  replace ly := ly p n P S
  choose V v f using exists_place_inertiaImage_eq_range mc
  have R : ∀ O a b c i, IsLayer₂ S O → ThreeDistinctCuspClasses O a b c → wn u w (sb O a b i) a b c ^ p ^ i = wn u w O a b c := fun O a b c i l t => by
    obtain ⟨c₁, s₁, k₁⟩ := H O l
    obtain ⟨c₂, s₂, -⟩ := H _ (l.step i t.1)
    obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (wn u w O a b c) (NeZero.pos (p ^ i))
    obtain ⟨x, rfl, o⟩ := exists_eq_const_mul_normalisedCoordinate c₂ s₂ mb cv (t.mono (coveringSubgroup_le i)) (root_generates_next_layer cv (ly O l).2.1 (z i) c₁.gn k₁ t.1 (mt (s₁ _ _).1 t.1) (coordinate_ratio_ne_zero_of_tp s₁ t) (e.trans normalisedCoordinate_eq_const_mul_div)) (v a) (v b) (v c) (f a) (f b) (f c)
      (lt_of_pow_lt_pow_left' (p ^ i) (by rw [← map_pow, e, one_pow]; exact valuation_lt_one_at_zero c₁ s₁ t.1 (v a) (f a)))
      (lt_of_pow_lt_pow_left' (p ^ i) (by rw [← map_pow, inv_pow, e, one_pow]; exact valuation_inv_lt_one_at_pole c₁ s₁ t.1 (v b) (f b)))
    have := (e ▸ MarkedLine.hasValueAtPlace_pow (v c) o (p ^ i)).uniq (v c) (value_eq_one_at_third_point c₁ s₁ t (v c) (f c))
    rw [← e, mul_pow, ← map_pow, this, map_one, one_mul]
  refine ⟨⟨z, fun O a b l => (H O l).2.1 a b, fun O a b c d i l t t' => ?_, fun O a b c d i l t t' y m => ?_, fun κ q e O a b c d l t t' => ?_⟩, fun O l => ⟨(H O l).1, (H O l).2.2, fun a b c i => R O a b c i l⟩⟩
  · obtain ⟨c₂, s₂, -⟩ := H _ (l.step i t.1)
    exact (MarkedLine.hasValueAtPlace_pow (v d) (vl_normalisedCoordinate_cr c₂ s₂ (t'.mono (coveringSubgroup_le i)).2.2 (v d) (f d)) _).uniq (v d) (R O a b c i l t ▸ vl_normalisedCoordinate_cr (H O l).1 (H O l).2.1 t'.2.2 (v d) (f d))
  · obtain ⟨c₂, s₂, -⟩ := H _ (l.step i t.1)
    obtain ⟨s, rfl⟩ := mc.2.2.1 y
    obtain ⟨U, x, o⟩ := exists_place_apply_mem_iff (v d) s
    refine (vl_normalisedCoordinate_cr c₂ s₂ ((t'.cl ⟨_, m, rfl⟩).mono (coveringSubgroup_le i)).2.2 x (iv_eq_range_smul s o (f d))).uniq x ?_
    rw [← (H O l).2.2.sc t.1 ((R O a b c i l t).trans normalisedCoordinate_eq_const_mul_div) s m, Algebra.smul_def]
    exact (MarkedLine.hasValueAtPlace_algebraMap_const _).mul x ((valuation_map_sub_const_lt_one_iff s o _ _).2 (vl_normalisedCoordinate_cr c₂ s₂ (t'.mono (coveringSubgroup_le i)).2.2 (v d) (f d)))
  obtain ⟨s, rfl⟩ := mc.2.2.1 q
  obtain ⟨l', A⟩ := (ly O l).2.2.2 κ
  obtain ⟨c₁, s₁, -⟩ := H O l
  obtain ⟨c₂, s₂, -⟩ := H _ l'
  choose U x o using fun a => exists_place_apply_mem_iff (v a) s
  have j : ∀ a, InertiaImage h (U a) = Set.range (κ.1.2.2 a).1 := fun a => e ▸ iv_eq_range_smul s (o a) (f a)
  have g := gn_normalisedCoordinate c₁ s₁ cv t
  have g' : GeneratesLevelField h (CuspidalAut.mp κ O) (s.1 (wn u w O a b c)) := ⟨fun y m => by
    have := (mem_map (f := (s.1.restrictScalars (PadicAlgCl p)).toAlgHom) _).2 ⟨y, g.1 m, s.1.commutes ⟨y, m⟩⟩
    rwa [adjoin_map, Set.image_singleton] at this, fun r => by
      rw [CuspidalAut.mp, e, Subgroup.mem_map_equiv, ← AlgEquiv.symm_apply_eq]
      simpa using g.2 (s⁻¹ * r * s)⟩
  obtain ⟨y, e', o'⟩ := exists_eq_const_mul_normalisedCoordinate c₂ s₂ mb cv ⟨mt (A _ _).1.1 t.1, mt (A _ _).1.1 t.2.1, mt (A _ _).1.1 t.2.2⟩ g' (x a) (x b) (x c) (j a) (j b) (j c)
    ((valuation_apply_lt_one_iff s (o a) _).2 (valuation_lt_one_at_zero c₁ s₁ t.1 (v a) (f a))) (map_inv₀ s.1 _ ▸ (valuation_apply_lt_one_iff s (o b) _).2 (valuation_inv_lt_one_at_pole c₁ s₁ t.1 (v b) (f b)))
  rw [o'.uniq (x c) ((valuation_map_sub_const_lt_one_iff s (o c) _ _).2 (value_eq_one_at_third_point c₁ s₁ t (v c) (f c))), map_one, one_mul] at e'
  exact (vl_normalisedCoordinate_cr c₂ s₂ (mt (A _ _).1.1 t'.2.2) (x d) (j d)).uniq (x d) (e' ▸ (valuation_map_sub_const_lt_one_iff s (o d) _ _).2 (vl_normalisedCoordinate_cr c₁ s₁ t'.2.2 (v d) (f d)))
theorem at_of (ly : LayersGenusZero) (mb : RationalGeneratorsMoebiusRelated) (g0 : G0) (a1 : A1) (a2 : A2) : LayerCoordinateSystemExists := at_join (cuspCoordinateValuation_of ly mb g0 a1 a2) (cuspCoordinates_of_layersGenusZero ly mb)
end ProPGrothendieck.AbsoluteGenusZero
