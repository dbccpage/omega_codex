import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.ResidueAtPlace
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreFunctionField
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
open PadicSections.B

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem coordsIn_some_iff {a : K} {S : Set L} {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) :
    HasCoordsIn₂ S (Point.some x y h : PtL a L) ↔ x ∈ S ∧ y ∈ S := by
  constructor
  · intro hr; exact hr x y ⟨h, rfl⟩
  · rintro ⟨hx, hy⟩ x1 y1 ⟨h1, e⟩
    obtain ⟨rfl, rfl⟩ := (Point.some.injEq _ _ _ _ _ _).mp e
    exact ⟨hx, hy⟩

theorem coordsIn_zero {a : K} {S : Set L} : HasCoordsIn₂ S (0 : PtL a L) := by
  rintro x y ⟨h, e⟩; exact absurd e.symm (Point.some_ne_zero h)

theorem coordsIn_neg {a : K} (S : IntermediateField K L) (P : PtL a L) (hP : HasCoordsIn₂ (S : Set L) P) : HasCoordsIn₂ (S : Set L) (-P) := by
  by_cases h0 : P = 0
  · subst h0; rw [neg_zero]; exact coordsIn_zero
  obtain ⟨x, y, h, rfl⟩ := PadicSections.G.LegendreReduction.ex_some P h0
  rw [Point.neg_some, coordsIn_some_iff]
  obtain ⟨hx, hy⟩ := (coordsIn_some_iff h).mp hP
  rw [PadicSections.G.LegendreNegation.negY_eq]
  exact ⟨hx, neg_mem hy⟩

theorem coordsIn_add {a : K} (S : IntermediateField K L) (P1 P2 : PtL a L) (h1 : HasCoordsIn₂ (S : Set L) P1)
    (h2 : HasCoordsIn₂ (S : Set L) P2) : HasCoordsIn₂ (S : Set L) (P1 + P2) := by
  by_cases e1 : P1 = 0
  · subst e1; rwa [zero_add]
  by_cases e2 : P2 = 0
  · subst e2; rwa [add_zero]
  obtain ⟨x1, y1, g1, rfl⟩ := PadicSections.G.LegendreReduction.ex_some P1 e1
  obtain ⟨x2, y2, g2, rfl⟩ := PadicSections.G.LegendreReduction.ex_some P2 e2
  obtain ⟨hx1, hy1⟩ := (coordsIn_some_iff g1).mp h1
  obtain ⟨hx2, hy2⟩ := (coordsIn_some_iff g2).mp h2
  by_cases hv : x1 = x2 ∧ y1 = (LegendreAffineCurve (algebraMap K L a)).negY x2 y2
  · rw [Point.add_of_Y_eq hv.1 hv.2]; exact coordsIn_zero
  rw [Point.add_some hv, coordsIn_some_iff]
  have hA : algebraMap K L a ∈ S := S.algebraMap_mem a
  have hl : (LegendreAffineCurve (algebraMap K L a)).slope x1 x2 y1 y2 ∈ S := by
    unfold WeierstrassCurve.Affine.slope
    split_ifs
    · exact zero_mem _
    · rw [PadicSections.G.LegendreNegation.negY_eq]
      simp only [LegendreAffineCurve]
      have h3 : (3 : L) ∈ S := by have := S.algebraMap_mem 3; rwa [map_ofNat] at this
      have h2 : (2 : L) ∈ S := by have := S.algebraMap_mem 2; rwa [map_ofNat] at this
      exact div_mem (sub_mem (add_mem (add_mem (mul_mem h3 (pow_mem hx1 2))
        (mul_mem (mul_mem h2 (neg_mem (add_mem (one_mem _) hA))) hx1)) hA) (mul_mem (zero_mem _) hy1))
        (sub_mem hy1 (neg_mem hy1))
    · exact div_mem (sub_mem hy1 hy2) (sub_mem hx1 hx2)
  have hX : (LegendreAffineCurve (algebraMap K L a)).addX x1 x2 ((LegendreAffineCurve (algebraMap K L a)).slope x1 x2 y1 y2) ∈ S := by
    simp only [WeierstrassCurve.Affine.addX, LegendreAffineCurve]
    exact sub_mem (sub_mem (sub_mem (add_mem (pow_mem hl 2) (mul_mem (zero_mem _) hl))
      (neg_mem (add_mem (one_mem _) hA))) hx1) hx2
  refine ⟨hX, ?_⟩
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, PadicSections.G.LegendreNegation.negY_eq]
  exact neg_mem (add_mem (mul_mem hl (sub_mem hX hx1)) hy1)

theorem co_uniq {a : K} {u : PtL a L} {x y x1 y1 : L} (h : HasAffineCoordinates₂ u x y) (h1 : HasAffineCoordinates₂ u x1 y1) : x = x1 ∧ y = y1 := by
  obtain ⟨g, e⟩ := h
  obtain ⟨g1, e1⟩ := h1
  rw [e] at e1
  exact (Point.some.injEq _ _ _ _ _ _).mp e1

theorem alg_y (hF : IsFunField K L) {a c : K} {y : L} (q : y ^ 2 = algebraMap K L c * (algebraMap K L c - 1) * (algebraMap K L c - algebraMap K L a)) :
    ∃ d, algebraMap K L d = y := by
  refine hF.2.2 y ⟨X ^ 2 - C (c * (c - 1) * (c - a)), X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
  rw [map_sub, map_pow, aeval_X, aeval_C, q]; simp only [map_mul, map_sub, map_one]; ring

theorem transcendental_coord_of_generic {a : K} {u : PtL a L} (hG : PadicSections.G.LocalCurveModels.H.IsGenericLegendrePoint a u) {x y : L} (hc : HasAffineCoordinates₂ u x y) : Transcendental K x := by
  obtain ⟨hF, x1, y1, hc1, hadj⟩ := hG
  obtain ⟨rfl, rfl⟩ := co_uniq hc hc1
  intro halg
  obtain ⟨c, rfl⟩ := hF.2.2 _ halg
  obtain ⟨g, _⟩ := hc
  obtain ⟨d, rfl⟩ := alg_y hF ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp g).1
  obtain ⟨z, hz, -⟩ := hF.2.1
  apply hz
  have hle : IntermediateField.adjoin K {algebraMap K L c, algebraMap K L d} ≤ ⊥ := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    rcases hw with rfl | hw
    · exact IntermediateField.algebraMap_mem _ _
    · rw [Set.mem_singleton_iff.mp hw]; exact IntermediateField.algebraMap_mem _ _
  have hzb : z ∈ (⊥ : IntermediateField K L) := hle (by rw [hadj]; trivial)
  obtain ⟨e, rfl⟩ := IntermediateField.mem_bot.mp hzb
  exact isAlgebraic_algebraMap e

theorem Nc_of_Gn {a : K} (ha : IsLegendreParameter a) {u : PtL a L} (hG : PadicSections.G.LocalCurveModels.H.IsGenericLegendrePoint a u) : PadicSections.G.LocalCurveModels.IsNonconstantPoint a u := by
  rintro ⟨P, hP⟩
  obtain ⟨x, y, hc, -⟩ := hG.2
  by_cases h0 : P = 0
  · subst h0
    unfold PadicSections.G.LocalCurveModels.ct at hP
    rw [PadicSections.G.LegendreSpecialization.im_of_zero] at hP
    obtain ⟨g, e⟩ := hc
    exact Point.some_ne_zero g (e.symm.trans hP.symm)
  obtain ⟨c, d, h, rfl⟩ := PadicSections.G.LegendreReduction.ex_some P h0
  obtain ⟨h', e⟩ := exists_ct_some (L := L) ha h
  have hc2 : HasAffineCoordinates₂ u (algebraMap K L c) (algebraMap K L d) := ⟨h', by rw [← hP, e]⟩
  obtain ⟨rfl, -⟩ := co_uniq hc hc2
  exact transcendental_coord_of_generic hG hc (isAlgebraic_algebraMap c)

theorem generic_sub_const_and_ne_zero {a : K} (ha : IsLegendreParameter a) {u : PtL a L} (hG : PadicSections.G.LocalCurveModels.H.IsGenericLegendrePoint a u) (P : Pt a) :
    PadicSections.G.LocalCurveModels.H.IsGenericLegendrePoint a (u - PadicSections.G.LocalCurveModels.ct a P) ∧ u - PadicSections.G.LocalCurveModels.ct a P ≠ 0 := by
  have hne : u - PadicSections.G.LocalCurveModels.ct a P ≠ 0 := by
    intro h; exact Nc_of_Gn ha hG ⟨P, (sub_eq_zero.mp h).symm⟩
  refine ⟨⟨hG.1, ?_⟩, hne⟩
  obtain ⟨x', y', h', e'⟩ := PadicSections.G.LegendreReduction.ex_some _ hne
  refine ⟨x', y', ⟨h', e'⟩, ?_⟩
  obtain ⟨x, y, hc, hadj⟩ := hG.2
  set S := IntermediateField.adjoin K {x', y'}
  have r1 : HasCoordsIn₂ (S : Set L) (u - PadicSections.G.LocalCurveModels.ct a P) := by
    rw [e', coordsIn_some_iff]
    exact ⟨IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _),
      IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)⟩
  have r2 : HasCoordsIn₂ (S : Set L) (PadicSections.G.LocalCurveModels.ct a P) := by
    by_cases h0 : P = 0
    · subst h0; unfold PadicSections.G.LocalCurveModels.ct; rw [PadicSections.G.LegendreSpecialization.im_of_zero]; exact coordsIn_zero
    obtain ⟨c, d, h, rfl⟩ := PadicSections.G.LegendreReduction.ex_some P h0
    obtain ⟨h2, e2⟩ := exists_ct_some (L := L) ha h
    rw [e2, coordsIn_some_iff]
    exact ⟨S.algebraMap_mem c, S.algebraMap_mem d⟩
  have r3 := coordsIn_add S _ _ r1 r2
  rw [sub_add_cancel] at r3
  obtain ⟨hx, hy⟩ := r3 x y hc
  apply eq_top_iff.mpr
  rw [← hadj, IntermediateField.adjoin_le_iff]
  intro w hw
  rcases hw with rfl | hw
  · exact hx
  · rw [Set.mem_singleton_iff.mp hw]; exact hy

end PadicSections.G.LegendreFunctionField
