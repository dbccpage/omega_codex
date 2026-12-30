import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.PointToClass
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section G1Ga
variable {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData 0 O} (C : PolarGapLaurentChart D S K)

theorem discPoint_zero_class_eq_zero : C.toCe.cl (C.pt 0 0) = 0 := by
  have h := norm_discPoint_sub_one C 0
  rw [norm_zero] at h
  rw [sub_eq_zero.1 (norm_eq_zero.1 h)]
  exact coverClass_one C

theorem exists_classToPoint_and_nearOrigin_coords (a : O) (hW : IsWeierstrassGapData D a) (hS : IsAlgClosed S) (h2 : ‖(2 : S)‖ = 1) (hla : ‖C.ι a‖ = 1)
    (hla1 : ‖C.ι a - 1‖ = 1) :
    (∃ γ, ReadsClassesAsPointsNearZero C (C.ι a) γ) ∧ ∀ δ, 0 ≤ δ → ∀ R ∈ NearOriginSubgroup (C.ι a) δ, R ≠ 0 →
      ∃ X Y, HasAffineCoordinates₂ R X Y ∧ 1 < ‖X‖ ∧ ‖X‖ ≤ δ * ‖Y‖ := by
  have : IsUltrametricDist S := C.ul.1
  have : CompleteSpace S := C.ul.2.1
  have hΓ : D.Γ = {(0, 0)} := hW.1
  obtain ⟨φ, hG, hadd, hval⟩ := exists_pointToClass_near_origin C a hW hS h2 hla hla1
  have h20 : (2 : S) ≠ 0 := by intro h; rw [h, norm_zero] at h2; exact zero_ne_one h2
  have hl1 : C.ι a ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at hla1; exact zero_ne_one hla1
  have hφ0 : φ 0 = 0 := by
    have := hadd 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at this
    exact left_eq_add.1 this
  have hxy : ∀ (p : Pt (C.ι a)) x y, HasAffineCoordinates₂ p x y → 1 < ‖x‖ → ‖x‖ < ‖y‖ := fun p x y h hx => by
    have e := norm_y_sq_eq_norm_x_cube hla h hx
    by_contra hc'
    have hc := not_lt.1 hc'
    have h1 : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    have h2' : ‖x‖ ^ 2 < ‖x‖ ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
    linarith
  have hwn : ∀ (p : Pt (C.ι a)) x y, HasAffineCoordinates₂ p x y → 1 < ‖x‖ → -x / y ≠ 0 ∧ ‖-x / y‖ < 1 ∧ y ≠ 0 := fun p x y h hx => by
    have h1 := hxy p x y h hx
    have hy0 : y ≠ 0 := fun e => by rw [e, norm_zero] at h1; linarith [norm_nonneg x]
    have hx0 : x ≠ 0 := fun e => by rw [e, norm_zero] at hx; linarith
    refine ⟨div_ne_zero (neg_ne_zero.2 hx0) hy0, ?_, hy0⟩
    rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.2 hy0)]; exact h1
  have hne0 : ∀ w : S, ‖w‖ < 1 → C.toCe.cl (C.pt 0 w) = 0 → w = 0 := fun w hw h => by
    have := (discPoint_class_sub_mem_iff_norm_sub_le C hΓ le_rfl hw (by rw [norm_zero]; exact zero_lt_one)).1
      (by rw [h, discPoint_zero_class_eq_zero, sub_zero]; exact zero_mem _)
    rwa [sub_zero, norm_le_zero_iff] at this
  have hinj : ∀ p ∈ NearOriginSubgroup (C.ι a) 1, ∀ q ∈ NearOriginSubgroup (C.ι a) 1, φ p = φ q → p = q := fun p hp q hq h => by
    have hd : p - q ∈ NearOriginSubgroup (C.ι a) 1 := sub_mem hp hq
    have h0 : φ (p - q) = 0 := by
      have := hadd (p - q) hd q hq
      rw [sub_add_cancel, h] at this
      exact right_eq_add.1 this
    by_contra hne
    obtain ⟨x, y, hc, hx⟩ := one_lt_norm_x_of_mem_nearOriginSubgroup h2 hla hla1 hd (sub_ne_zero.2 hne)
    obtain ⟨hw0, hw1, -⟩ := hwn _ x y hc hx
    rw [hval _ x y hc hx] at h0
    exact hw0 (hne0 _ hw1 h0)
  have hPw : ∀ w : S, w ≠ 0 → ‖w‖ < 1 → ∃ (P : Pt (C.ι a)) (x y : S), HasAffineCoordinates₂ P x y ∧ x = -w * y ∧ 1 < ‖x‖ ∧
      P ∈ NearOriginSubgroup (C.ι a) 1 ∧ φ P = C.toCe.cl (C.pt 0 w) := fun w hw0 hw1 => by
    obtain ⟨P, x, y, hc, hxw, hx⟩ := exists_point_x_eq_neg_mul_y h20 hla hl1 hw0 hw1
    obtain ⟨-, -, hy0⟩ := hwn P x y hc hx
    refine ⟨P, x, y, hc, hxw, hx, mem_nearOriginSubgroup_of_one_lt_norm hc hx (by rw [one_mul]; exact (hxy P x y hc hx).le), ?_⟩
    rw [hval P x y hc hx, show -x / y = w by rw [hxw]; field_simp]
  have hsur : ∀ g ∈ C.toCe.G 1, ∃ p, p ∈ NearOriginSubgroup (C.ι a) 1 ∧ φ p = g := fun g hg => by
    obtain ⟨w, hw1, -, rfl⟩ := (mem_radius_iff_exists_discPoint_class C hΓ zero_le_one g).1 hg
    by_cases hw0 : w = 0
    · exact ⟨0, zero_mem _, by rw [hφ0, hw0, discPoint_zero_class_eq_zero]⟩
    · obtain ⟨P, -, -, -, -, -, hP, hφP⟩ := hPw w hw0 hw1
      exact ⟨P, hP, hφP⟩
  set γ : C.toCe.Q → Pt (C.ι a) := fun g => if h : ∃ p, p ∈ NearOriginSubgroup (C.ι a) 1 ∧ φ p = g then h.choose else 0 with hγdef
  have hγ : ∀ g ∈ C.toCe.G 1, γ g ∈ NearOriginSubgroup (C.ι a) 1 ∧ φ (γ g) = g := fun g hg => by
    have h := hsur g hg
    simp only [hγdef, dif_pos h]
    exact h.choose_spec
  have hγφ : ∀ p ∈ NearOriginSubgroup (C.ι a) 1, γ (φ p) = p := fun p hp => by
    have hg : φ p ∈ C.toCe.G 1 := hG p hp 1 zero_le_one hp
    exact hinj _ (hγ _ hg).1 p hp (hγ _ hg).2
  refine ⟨⟨γ, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g hg g' hg' h
    rw [← (hγ g hg).2, ← (hγ g' hg').2, h]
  · intro g hg g' hg'
    have := hγφ (γ g + γ g') (add_mem (hγ g hg).1 (hγ g' hg').1)
    rw [hadd _ (hγ g hg).1 _ (hγ g' hg').1, (hγ g hg).2, (hγ g' hg').2] at this
    exact this
  · intro δ hδ
    ext p
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨w, hw1, hwδ, rfl⟩ := (mem_radius_iff_exists_discPoint_class C hΓ hδ g).1 hg
      by_cases hw0 : w = 0
      · rw [hw0, discPoint_zero_class_eq_zero, ← hφ0, hγφ 0 (zero_mem _)]; exact zero_mem _
      · obtain ⟨P, x, y, hc, hxw, hx, hP, hφP⟩ := hPw w hw0 hw1
        rw [← hφP, hγφ P hP]
        refine mem_nearOriginSubgroup_of_one_lt_norm hc hx ?_
        rw [hxw, norm_mul, norm_neg]
        exact mul_le_mul_of_nonneg_right hwδ (norm_nonneg _)
    · intro hp
      have hp1 : p ∈ NearOriginSubgroup (C.ι a) 1 := mem_nearOriginSubgroup_one hla hp
      exact ⟨φ p, hG p hp1 δ hδ hp, hγφ p hp1⟩
  · intro z hz0 hz1
    obtain ⟨P, x, y, hc, hxw, -, hP, hφP⟩ := hPw z hz0 hz1
    refine ⟨x, y, ?_, hxw⟩
    rw [← hφP, hγφ P hP]; exact hc
  · intro δ hδ R hR hR0
    have hR1 : R ∈ NearOriginSubgroup (C.ι a) 1 := mem_nearOriginSubgroup_one hla hR
    obtain ⟨X, Y, hc, hX⟩ := one_lt_norm_x_of_mem_nearOriginSubgroup h2 hla hla1 hR1 hR0
    obtain ⟨-, hw1, hy0⟩ := hwn R X Y hc hX
    obtain ⟨w', hw'1, hw'δ, hw'⟩ := (mem_radius_iff_exists_discPoint_class C hΓ hδ (φ R)).1 (hG R hR1 δ hδ hR)
    rw [hval R X Y hc hX] at hw'
    have he := (discPoint_class_sub_mem_iff_norm_sub_le C hΓ le_rfl hw1 hw'1).1 (by rw [hw', sub_self]; exact zero_mem _)
    rw [norm_le_zero_iff, sub_eq_zero] at he
    refine ⟨X, Y, hc, hX, ?_⟩
    rw [← he, norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.2 hy0)] at hw'δ
    exact hw'δ
end G1Ga
end PadicSections.G.LocalCurveModels
