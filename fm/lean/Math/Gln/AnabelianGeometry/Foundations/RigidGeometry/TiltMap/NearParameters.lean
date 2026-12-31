import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.ClassDistance
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
section U0Ga
variable {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData 0 O} (C : PolarGapLaurentChart D S K)
  {a : S} {γ : C.toCe.Q → Pt a}

theorem classToPoint_zero (hGa : ReadsClassesAsPointsNearZero C a γ) : γ 0 = 0 := by
  have := hGa.2.1 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at this
  simpa using this

theorem classToPoint_sub (hGa : ReadsClassesAsPointsNearZero C a γ) {g g' : C.toCe.Q} (hg : g ∈ C.toCe.G 1) (hg' : g' ∈ C.toCe.G 1) :
    γ (g - g') = γ g - γ g' := by
  have := hGa.2.1 _ (sub_mem hg hg') _ hg'
  rw [sub_add_cancel] at this
  rw [this]; abel

theorem filtration_le_filtration_one {δ : ℝ} (hδ : δ ≤ 1) : C.toCe.G δ ≤ C.toCe.G 1 :=
  AddSubgroup.closure_mono (Set.image_mono fun _ hu => ⟨hu.1, hu.2.trans hδ⟩)

theorem classToPoint_mem_nearOriginSubgroup_iff (hGa : ReadsClassesAsPointsNearZero C a γ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) {g : C.toCe.Q} (hg : g ∈ C.toCe.G 1) :
    γ g ∈ NearOriginSubgroup a δ ↔ g ∈ C.toCe.G δ := by
  constructor
  · intro h
    have h' : γ g ∈ γ '' (C.toCe.G δ : Set _) := by rw [hGa.2.2.1 δ hδ0]; exact h
    obtain ⟨g', hg', e⟩ := h'
    rw [← hGa.1 (filtration_le_filtration_one C hδ hg') hg e]; exact hg'
  · intro h
    have h' : γ g ∈ γ '' (C.toCe.G δ : Set _) := ⟨g, h, rfl⟩
    rwa [hGa.2.2.1 δ hδ0] at h'
end U0Ga

section U0Ga2
variable {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData 0 O} (C : PolarGapLaurentChart D S K)
  {a : O} {γ : C.toCe.Q → Pt (C.ι a)}

theorem zeroZero_not_mem_legendre_ball (hG1 : G1) (hW : IsWeierstrassGapData D a) (hS : IsAlgClosed S) (h2 : ‖(2 : S)‖ = 1) (ha : ‖C.ι a‖ = 1)
    (ha1 : ‖C.ι a - 1‖ = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (T : Pt (C.ι a)) (hT : HasAffineCoordinates₂ T 0 0) :
    T ∉ NearOriginSubgroup (C.ι a) δ := by
  have h2ne : (2 : S) ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
  have hlz : C.ι a ≠ 0 := fun h => by rw [h, norm_zero] at ha; exact zero_ne_one ha
  have hlo : C.ι a ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at ha1; exact zero_ne_one ha1
  obtain ⟨-, hD⟩ := hG1 O S K D C a hW hS h2 ha ha1
  intro hTm
  have hnP : (LegendreAffineCurve (C.ι a)).Nonsingular (C.ι a) 0 := legendre_nonsingular_of_equation₂ h2ne hlz hlo (by ring)
  have hnP' : (LegendreAffineCurve (C.ι a)).Nonsingular 1 0 := legendre_nonsingular_of_equation₂ h2ne hlz hlo (by ring)
  have hsub := coords_sub_two_torsion hlo (⟨hnP, rfl⟩ : HasAffineCoordinates₂ (Point.some _ _ hnP) (C.ι a) 0)
    (⟨hnP', rfl⟩ : HasAffineCoordinates₂ (Point.some _ _ hnP') 1 0)
  have hPT := point_eq_of_coords_eq₂ hsub hT
  rw [← hPT] at hTm
  have := ((hD δ hδ _ _ (C.ι a) 0 1 0 ⟨hnP, rfl⟩ ⟨hnP', rfl⟩ ha.le hδ0).1 hTm).1
  rw [ha1] at this
  linarith

theorem tc_gamma_cl_pt₂ (hG1 : G1) (hW : IsWeierstrassGapData D a) (hS : IsAlgClosed S) (h2 : ‖(2 : S)‖ = 1) (ha : ‖C.ι a‖ = 1)
    (ha1 : ‖C.ι a - 1‖ = 1) (hGa : ReadsClassesAsPointsNearZero C (C.ι a) γ) {w : S} (hw : ‖w‖ < 1) :
    tc (γ (C.toCe.cl (C.pt 0 w))) = w := by
  have γ0 : γ 0 = 0 := classToPoint_zero C hGa
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [pt_eq_one_sub_const_mul_monomial C.toLr, map_zero, zero_mul, sub_zero, class_one_eq_zero, γ0]
    unfold tc; rw [dif_neg]
    rintro ⟨q, h, e⟩
    cases e
  · obtain ⟨x, y, hT, hxy⟩ := hGa.2.2.2 w hw0 hw
    have hy : y ≠ 0 := by
      intro hy0
      have hx0 : x = 0 := by rw [hxy, hy0, mul_zero]
      rw [hx0, hy0] at hT
      apply zeroZero_not_mem_legendre_ball C hG1 hW hS h2 ha ha1 (norm_nonneg w) hw _ hT
      have hpt := norm_pt_sub_one_le₂ C.toLr 0 w
      have hclG : C.toCe.cl (C.pt 0 w) ∈ C.toCe.G ‖w‖ :=
        AddSubgroup.subset_closure ⟨_, ⟨lt_of_le_of_lt hpt hw, hpt⟩, rfl⟩
      have hm : γ (C.toCe.cl (C.pt 0 w)) ∈ γ '' (C.toCe.G ‖w‖ : Set _) := ⟨_, hclG, rfl⟩
      rwa [hGa.2.2.1 _ (norm_nonneg _)] at hm
    have hex : ∃ q : S × S, HasAffineCoordinates₂ (γ (C.toCe.cl (C.pt 0 w))) q.1 q.2 := ⟨(x, y), hT⟩
    unfold tc; rw [dif_pos hex]
    obtain ⟨h1, e1⟩ := hex.choose_spec
    obtain ⟨h2', e2⟩ := hT
    have e := e2.symm.trans e1
    simp only [Point.some.injEq] at e
    rw [← e.1, ← e.2, hxy]
    field_simp

theorem eq_class_point_parameter (hG1 : G1) (hW : IsWeierstrassGapData D a) (hS : IsAlgClosed S) (h2 : ‖(2 : S)‖ = 1) (ha : ‖C.ι a‖ = 1)
    (ha1 : ‖C.ι a - 1‖ = 1) (hGa : ReadsClassesAsPointsNearZero C (C.ι a) γ) {g : C.toCe.Q} (hg : g ∈ C.toCe.G 1) :
    ‖tc (γ g)‖ < 1 ∧ g = C.toCe.cl (C.pt 0 (tc (γ g))) := by
  obtain ⟨w, hw, -, rfl⟩ := (mem_radius_iff_exists_discPoint_class C hW.1 zero_le_one g).1 hg
  rw [tc_gamma_cl_pt₂ C hG1 hW hS h2 ha ha1 hGa hw]
  exact ⟨hw, rfl⟩

theorem near_points_iff_near_parameters (hG1 : G1) (hW : IsWeierstrassGapData D a) (hS : IsAlgClosed S) (h2 : ‖(2 : S)‖ = 1) (ha : ‖C.ι a‖ = 1)
    (ha1 : ‖C.ι a - 1‖ = 1) (hGa : ReadsClassesAsPointsNearZero C (C.ι a) γ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) {P P' : Pt (C.ι a)}
    (hP : P ∈ NearOriginSubgroup (C.ι a) 1) (hP' : P' ∈ NearOriginSubgroup (C.ι a) 1) :
    P - P' ∈ NearOriginSubgroup (C.ι a) δ ↔ ‖tc P - tc P'‖ ≤ δ := by
  have hP1 : P ∈ γ '' (C.toCe.G 1 : Set _) := by rw [hGa.2.2.1 1 zero_le_one]; exact hP
  have hP1' : P' ∈ γ '' (C.toCe.G 1 : Set _) := by rw [hGa.2.2.1 1 zero_le_one]; exact hP'
  obtain ⟨g, hg, rfl⟩ := hP1
  obtain ⟨g', hg', rfl⟩ := hP1'
  rw [← classToPoint_sub C hGa hg hg', classToPoint_mem_nearOriginSubgroup_iff C hGa hδ0 hδ (sub_mem hg hg')]
  obtain ⟨hw, e⟩ := eq_class_point_parameter C hG1 hW hS h2 ha ha1 hGa hg
  obtain ⟨hw', e'⟩ := eq_class_point_parameter C hG1 hW hS h2 ha ha1 hGa hg'
  conv_lhs => rw [e, e']
  exact discPoint_class_sub_mem_iff_norm_sub_le C hW.1 hδ0 hw hw'
end U0Ga2
end PadicSections.G.LocalCurveModels
