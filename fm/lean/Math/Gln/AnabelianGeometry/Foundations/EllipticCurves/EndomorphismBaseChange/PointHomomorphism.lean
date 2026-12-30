import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.Main
noncomputable section
open Classical
namespace PadicSections.G.LtL_T1_A
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A PadicSections.G.LtL_T0_A
open PadicSections.G.ArtinSchreierPicard (Val)
open WeierstrassCurve.Affine

section B
variable {F1 F2 : Type} [Field F1] [Field F2] (φ : F1 →+* F2) {b1 : F1} {b2 : F2}

theorem legendreCurve_map₂ (hb : φ b1 = b2) : (LegendreAffineCurve b1).map φ = LegendreAffineCurve b2 := by
  subst hb
  simp only [LegendreAffineCurve, WeierstrassCurve.map, map_zero, map_neg, map_add, map_one]

theorem legendre_nonsingular_map (hb : φ b1 = b2) {x y : F1} (h : (LegendreAffineCurve b1).Nonsingular x y) : (LegendreAffineCurve b2).Nonsingular (φ x) (φ y) := by
  subst hb
  rw [LegendreNegation.legendre_nonsingular_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have := congrArg φ h1
    simpa [map_mul, map_sub, map_pow] using this
  · rcases h2 with h2 | h2
    · left; intro c; apply h2
      apply φ.injective
      simpa [map_mul, map_sub, map_add, map_pow, map_ofNat] using c
    · right; intro c; apply h2
      apply φ.injective
      simpa using c

theorem legendre_nonsingular_of_map (hb : φ b1 = b2) {x y : F1} (h : (LegendreAffineCurve b2).Nonsingular (φ x) (φ y)) : (LegendreAffineCurve b1).Nonsingular x y := by
  subst hb
  rw [LegendreNegation.legendre_nonsingular_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · apply φ.injective
    simpa [map_mul, map_sub, map_pow] using h1
  · rcases h2 with h2 | h2
    · left; intro c; apply h2
      have := congrArg φ c
      simpa [map_mul, map_sub, map_add, map_pow, map_ofNat] using this
    · right; intro c; apply h2
      have := congrArg φ c
      simpa using this

theorem coords_pointBaseChange (hb : φ b1 = b2) {P : Pt b1} {x y : F1} (hP : HasAffineCoordinates₂ P x y) :
    HasAffineCoordinates₂ (im b2 (fun x x' => φ x = x') P) (φ x) (φ y) := by
  have hns : (LegendreAffineCurve b1).Nonsingular x y := by obtain ⟨h, -⟩ := hP; exact h
  have hex : ∃ P' : Pt b2, ∃ x y x' y', HasAffineCoordinates₂ P x y ∧ φ x = x' ∧ φ y = y' ∧ HasAffineCoordinates₂ P' x' y' :=
    ⟨_, x, y, φ x, φ y, hP, rfl, rfl, ⟨legendre_nonsingular_map φ hb hns, rfl⟩⟩
  simp only [im]
  rw [dif_pos hex]
  obtain ⟨x1, y1, x', y', h0, hx, hy, h1⟩ := hex.choose_spec
  obtain ⟨rfl, rfl⟩ := co_eq hP h0
  subst hx; subst hy; exact h1

theorem pointBaseChange_zero : im b2 (fun x x' => φ x = x') (0 : Pt b1) = 0 := by
  have hn : ¬ ∃ P' : Pt b2, ∃ x y x' y', HasAffineCoordinates₂ (0 : Pt b1) x y ∧ φ x = x' ∧ φ y = y' ∧ HasAffineCoordinates₂ P' x' y' := by
    rintro ⟨_, x, y, _, _, ⟨h, hc⟩, -⟩
    exact Point.some_ne_zero h hc.symm
  simp only [im]
  rw [dif_neg hn]

theorem baseChange_map_add (hb : φ b1 = b2) (P P' : Pt b1) :
    im b2 (fun x x' => φ x = x') (P + P') = im b2 (fun x x' => φ x = x') P + im b2 (fun x x' => φ x = x') P' := by
  rcases co_cases P with h0 | ⟨x1, y1, hc1⟩
  · rw [h0, zero_add, pointBaseChange_zero, zero_add]
  rcases co_cases P' with h0' | ⟨x2, y2, hc2⟩
  · rw [h0', add_zero, pointBaseChange_zero, add_zero]
  obtain ⟨h1, rfl⟩ := hc1
  obtain ⟨h2, rfl⟩ := hc2
  have e1 : im b2 (fun x x' => φ x = x') (Point.some x1 y1 h1) = Point.some (φ x1) (φ y1) (legendre_nonsingular_map φ hb h1) :=
    co_uniq (coords_pointBaseChange φ hb ⟨h1, rfl⟩) ⟨_, rfl⟩
  have e2 : im b2 (fun x x' => φ x = x') (Point.some x2 y2 h2) = Point.some (φ x2) (φ y2) (legendre_nonsingular_map φ hb h2) :=
    co_uniq (coords_pointBaseChange φ hb ⟨h2, rfl⟩) ⟨_, rfl⟩
  rw [e1, e2]
  by_cases hxy : x1 = x2 ∧ y1 = (LegendreAffineCurve b1).negY x2 y2
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, pointBaseChange_zero]
    have hneg : φ y1 = (LegendreAffineCurve b2).negY (φ x2) (φ y2) := by rw [← legendreCurve_map₂ φ hb, map_negY, hxy.2]
    exact (Point.add_of_Y_eq (congrArg φ hxy.1) hneg).symm
  · have hxy' : ¬(φ x1 = φ x2 ∧ φ y1 = (LegendreAffineCurve b2).negY (φ x2) (φ y2)) := by
      rintro ⟨h3, h4⟩; apply hxy
      refine ⟨φ.injective h3, φ.injective ?_⟩
      rw [h4, ← legendreCurve_map₂ φ hb, map_negY]
    rw [Point.add_some hxy, Point.add_some hxy']
    have es : (LegendreAffineCurve b2).slope (φ x1) (φ x2) (φ y1) (φ y2) = φ ((LegendreAffineCurve b1).slope x1 x2 y1 y2) := by
      rw [← legendreCurve_map₂ φ hb, map_slope]
    refine co_uniq (coords_pointBaseChange φ hb ⟨_, rfl⟩) ⟨legendre_nonsingular_map φ hb (nonsingular_add h1 h2 hxy), LegendreNegation.some_eq _ _ ?_ ?_⟩
    · rw [es, ← legendreCurve_map₂ φ hb, map_addX]
    · rw [es, ← legendreCurve_map₂ φ hb, map_addY]

theorem pointBaseChange_neg (hb : φ b1 = b2) (P : Pt b1) :
    im b2 (fun x x' => φ x = x') (-P) = -im b2 (fun x x' => φ x = x') P := by
  rcases co_cases P with h0 | ⟨x1, y1, h1, rfl⟩
  · rw [h0, neg_zero, pointBaseChange_zero, neg_zero]
  have e1 : im b2 (fun x x' => φ x = x') (Point.some x1 y1 h1) = Point.some (φ x1) (φ y1) (legendre_nonsingular_map φ hb h1) :=
    co_uniq (coords_pointBaseChange φ hb ⟨h1, rfl⟩) ⟨_, rfl⟩
  rw [e1, Point.neg_some, Point.neg_some]
  refine co_uniq (coords_pointBaseChange φ hb ⟨(nonsingular_neg ..).mpr h1, rfl⟩)
    ⟨legendre_nonsingular_map φ hb ((nonsingular_neg ..).mpr h1), LegendreNegation.some_eq _ _ rfl ?_⟩
  rw [← legendreCurve_map₂ φ hb, map_negY]

def bcH (hb : φ b1 = b2) : Pt b1 →+ Pt b2 := AddMonoidHom.mk' (im b2 (fun x x' => φ x = x')) (baseChange_map_add φ hb)

theorem pointBaseChangeHom_apply (hb : φ b1 = b2) (P : Pt b1) : bcH φ hb P = im b2 (fun x x' => φ x = x') P := rfl

theorem pointBaseChange_injective₂ (hb : φ b1 = b2) : Function.Injective (im b2 (fun x x' => φ x = x') : Pt b1 → Pt b2) := by
  intro P P' e
  rcases co_cases P with h0 | ⟨x1, y1, hc1⟩ <;> rcases co_cases P' with h0' | ⟨x2, y2, hc2⟩
  · rw [h0, h0']
  · rw [h0, pointBaseChange_zero] at e
    obtain ⟨h, hc⟩ := coords_pointBaseChange φ hb hc2
    exact absurd (e.trans hc).symm (Point.some_ne_zero h)
  · rw [h0', pointBaseChange_zero] at e
    obtain ⟨h, hc⟩ := coords_pointBaseChange φ hb hc1
    exact absurd (e.symm.trans hc).symm (Point.some_ne_zero h)
  · have h3 := coords_pointBaseChange φ hb hc1
    rw [e] at h3
    obtain ⟨ex, ey⟩ := co_eq (coords_pointBaseChange φ hb hc2) h3
    exact co_uniq hc1 (by rw [← φ.injective ex, ← φ.injective ey]; exact hc2)

theorem pointBaseChange_comp₃ {F3 : Type} [Field F3] (ψ : F2 →+* F3) {b3 : F3} (hb : φ b1 = b2) (hb' : ψ b2 = b3) (P : Pt b1) :
    im b3 (fun x x' => ψ x = x') (im b2 (fun x x' => φ x = x') P) = im b3 (fun x x' => (ψ.comp φ) x = x') P := by
  have hb'' : (ψ.comp φ) b1 = b3 := by rw [RingHom.comp_apply, hb, hb']
  rcases co_cases P with h0 | ⟨x1, y1, hc1⟩
  · rw [h0, pointBaseChange_zero, pointBaseChange_zero, pointBaseChange_zero]
  exact co_uniq (coords_pointBaseChange ψ hb' (coords_pointBaseChange φ hb hc1)) (coords_pointBaseChange (ψ.comp φ) hb'' hc1)

end B
end PadicSections.G.LtL_T1_A
