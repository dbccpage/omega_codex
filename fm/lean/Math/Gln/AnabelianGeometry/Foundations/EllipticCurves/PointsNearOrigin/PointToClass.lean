import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.ChordUnit
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.LargeCoordinate
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.ClassDistance
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GenericTranslation.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section G1Ph
variable {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData 0 O} (C : PolarGapLaurentChart D S K)

theorem eq_zero_of_mem_radius_zero (hΓ : D.Γ = {(0, 0)}) {g : C.toCe.Q} (hg : g ∈ C.toCe.G 0) : g = 0 := by
  obtain ⟨w, -, hw, rfl⟩ := (mem_radius_iff_exists_discPoint_class C hΓ le_rfl g).1 hg
  have hw0 : w = 0 := norm_le_zero_iff.1 hw
  have h1 : C.pt 0 w = 1 := by
    have := norm_discPoint_sub_one C w
    rw [hw0, norm_zero] at this
    rw [hw0]; exact sub_eq_zero.1 (norm_eq_zero.1 this)
  rw [h1]; exact coverClass_one C

theorem exists_pointToClass_near_origin (a : O) (hW : IsWeierstrassGapData D a) (hS : IsAlgClosed S) (h2 : ‖(2 : S)‖ = 1) (hla : ‖C.ι a‖ = 1)
    (hla1 : ‖C.ι a - 1‖ = 1) :
    ∃ φ : Pt (C.ι a) → C.toCe.Q,
      (∀ p ∈ NearOriginSubgroup (C.ι a) 1, ∀ δ, 0 ≤ δ → p ∈ NearOriginSubgroup (C.ι a) δ → φ p ∈ C.toCe.G δ) ∧
      (∀ p ∈ NearOriginSubgroup (C.ι a) 1, ∀ p' ∈ NearOriginSubgroup (C.ι a) 1, φ (p + p') = φ p + φ p') ∧
      (∀ (p : Pt (C.ι a)) x y, HasAffineCoordinates₂ p x y → 1 < ‖x‖ → φ p = C.toCe.cl (C.pt 0 (-x / y))) := by
  have : IsUltrametricDist S := C.ul.1
  obtain ⟨hΓ, -, xs, hxs1, hxs2, hxs3, hWk⟩ := hW
  set f : LaurentCoefficientFamily 0 S := fun _ i => C.ι (xs i) with hf
  set g : LaurentCoefficientFamily 0 S := fun _ i => -C.ι (xs (i + 1)) with hg
  have hfb : ∀ j i, ‖f j i‖ ≤ 1 := fun j i => (C.io _).trans (hxs1 i)
  have hgb : ∀ j i, ‖g j i‖ ≤ 1 := fun j i => by simp only [hg, norm_neg]; exact (C.io _).trans (hxs1 _)
  obtain ⟨X, hX⟩ : ∃ X, C.co X = f := (C.rg f).2 ⟨⟨1, hfb⟩, fun j => tendsto_const_nhds.congr'
    (Filter.eventually_atBot.2 ⟨-3, fun i hi => by simp only [hf]; rw [hxs3 i (by omega), map_zero]⟩)⟩
  obtain ⟨Y, hY⟩ : ∃ Y, C.co Y = g := (C.rg g).2 ⟨⟨1, hgb⟩, fun j => tendsto_const_nhds.congr'
    (Filter.eventually_atBot.2 ⟨-4, fun i hi => by simp only [hg]; rw [hxs3 (i + 1) (by omega), map_zero, neg_zero]⟩)⟩
  have hco : ∀ i, C.co X 0 i = C.ι (xs i) ∧ C.co Y 0 i = -C.ι (xs (i + 1)) := fun i => by rw [hX, hY]; exact ⟨rfl, rfl⟩
  obtain ⟨hXA, hYA, hEq⟩ := hWk S K C X Y hco
  have hXn : ‖X‖ ≤ 1 := (C.nr X 1 zero_le_one).2 fun j i => by rw [hX]; exact hfb j i
  have hYn : ‖Y‖ ≤ 1 := (C.nr Y 1 zero_le_one).2 fun j i => by rw [hY]; exact hgb j i
  obtain ⟨φ, hφ1, hφ2⟩ := chord_map_of_two_translations exists_generic_translation 0 O S K D C (C.ι a) X Y (fun _ => 1) 0 hS le_rfl zero_lt_one
    h2 hla hla1 hXA hYA hXn hYn hEq
    (fun j n hn => by
      rw [hX]; simp only [hf]; rw [hxs3 n (by simp at hn; omega), map_zero, norm_zero])
    (fun j n hn => by
      rw [hY]; simp only [hg]; rw [hxs3 (n + 1) (by simp at hn; omega), map_zero, neg_zero, norm_zero])
    (fun j _ => by rw [hX]; simp [hf, hxs2])
  have hadd : ∀ p ∈ NearOriginSubgroup (C.ι a) 1, ∀ p' ∈ NearOriginSubgroup (C.ι a) 1, φ (p + p') = φ p + φ p' := fun p hp p' hp' => by
    have := eq_zero_of_mem_radius_zero C hΓ ((hφ1 p hp).2.2 p' hp')
    rw [sub_sub, sub_eq_zero] at this; exact this
  have hφ0 : φ 0 = 0 := by
    have := hadd 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at this
    exact left_eq_add.1 this
  refine ⟨φ, fun p hp δ hδ hpδ => by
    have := (hφ1 p hp).2.1 δ hδ hpδ; rwa [max_eq_left hδ] at this, hadd, ?_⟩
  intro P x y hP hx
  have hxy2 : ‖y‖ ^ 2 = ‖x‖ ^ 3 := norm_y_sq_eq_norm_x_cube hla hP hx
  have hxy : ‖x‖ < ‖y‖ := by
    by_contra hc'
    have hc := not_lt.1 hc'
    have h1 : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    have h2' : ‖x‖ ^ 2 < ‖x‖ ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
    linarith
  have hPE : P ∈ NearOriginSubgroup (C.ι a) 1 := mem_nearOriginSubgroup_of_one_lt_norm hP hx (by rw [one_mul]; exact hxy.le)
  have hnP : -P ∈ NearOriginSubgroup (C.ι a) 1 := neg_mem hPE
  obtain ⟨p₀, x₀, y₀, h0, hx0, hyn⟩ := exists_point_norm_x_le_one_norm_y_eq_one h2 hla hla1
  obtain ⟨x₁, y₁, h1, hx1, hy1⟩ := smallTranslationBound_holds S (C.ι a) inferInstance h2 hla hla1 p₀ x₀ y₀ h0 hx0 hyn (-P) hnP
  have e0 := legendre_equation_of_coords h0
  have e1 := legendre_equation_of_coords h1
  have hne : x₁ ≠ x₀ := by
    intro he
    have hm : (y₁ - y₀) * (y₁ + y₀) = 0 := by rw [he] at e1; linear_combination e1 - e0
    rcases mul_eq_zero.1 hm with h | h
    · have h1' : HasAffineCoordinates₂ (p₀ + -P) x₀ y₀ := by rw [← he, ← sub_eq_zero.1 h]; exact h1
      have := point_eq_of_coords_eq₂ h1' h0
      exact ne_zero_of_coords hP (by simpa using this)
    · have : y₁ - y₀ = -(2 * y₀) := by linear_combination h
      rw [this, norm_neg, norm_mul, h2, hyn, one_mul] at hy1
      exact lt_irrefl _ hy1
  obtain ⟨w, xq, yq, hw0, hw1, hcl, hq, hxq, hq1, hline⟩ := chordUnit_class_eq_discPoint C (C.ι a) h2 (fun i => C.ι (xs i)) X Y
    (fun i => (C.io _).trans (hxs1 i)) (by simp only [hxs2, map_one]) (fun i hi => by simp only [hxs3 i hi, map_zero])
    hco hEq x₀ y₀ x₁ y₁ hx0 hyn hx1 hy1 hne
  have hx1n : ‖x₁‖ ≤ 1 := by
    rw [show x₁ = x₀ + (x₁ - x₀) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx0 hx1.le)
  have hqc : HasAffineCoordinates₂ (p₀ - (p₀ + -P)) xq yq := coords_sub_of_chord hne (fun h => by rw [h] at hq1; linarith)
    (fun h => by rw [h] at hq1; linarith) e0 e1 hq hline h0 h1
  rw [show p₀ - (p₀ + -P) = P by abel] at hqc
  obtain ⟨ex, ey⟩ := coords_unique₂ hqc hP
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hxy; linarith [norm_nonneg x]
  have hw : w = -x / y := by rw [← ex, ← ey] at *; rw [hxq]; field_simp
  have hch := hφ2 p₀ (p₀ + -P) x₀ y₀ x₁ y₁ h0 h1 hx0 (fun j hj => absurd hj one_ne_zero) hyn hx1 hy1
  have hch0 := eq_zero_of_mem_radius_zero C hΓ hch
  change φ (p₀ + -P - p₀) + C.toCe.cl (ChordUnit C X Y x₀ y₀ x₁ y₁) = 0 at hch0
  rw [hcl, show p₀ + -P - p₀ = -P by abel] at hch0
  have hs := hadd P hPE (-P) hnP
  rw [add_neg_cancel, hφ0] at hs
  rw [← hw]
  have hn : φ (-P) = -C.toCe.cl (C.pt 0 w) := eq_neg_of_add_eq_zero_left hch0
  rw [hn] at hs
  rw [← sub_eq_zero, sub_eq_add_neg]
  exact hs.symm
end G1Ph
end PadicSections.G.LocalCurveModels
