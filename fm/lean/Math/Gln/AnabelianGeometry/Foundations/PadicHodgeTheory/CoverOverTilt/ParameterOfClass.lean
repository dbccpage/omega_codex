import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Monomial
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
section D
variable {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData 0 O}

theorem coeff_pt_sub_one (C : PolarGapLaurentChart D S K) (w : S) (i : ℤ) :
    C.co (C.pt 0 w - 1) 0 i = if i = -1 then -w else 0 := by
  rw [pt_eq_one_sub_const_mul_monomial C.toLr]
  simp only [sub_sub_cancel_left, map_neg, Pi.neg_apply, coeff_const_mul_single_disc, coeff_discMonomial₂]
  split_ifs <;> simp

theorem projection_pt_sub_one (C : PolarGapLaurentChart D S K) (hΓ : D.Γ = {(0, 0)}) (w : S) : C.h (C.pt 0 w - 1) = C.pt 0 w - 1 := by
  rw [(C.ft _).2.2.2]
  refine ⟨fun j i hi => ?_, fun p hp => ?_⟩
  · rw [fin_zero_add_one_eq_zero₂ j, coeff_pt_sub_one]; simp; omega
  · obtain ⟨j, n⟩ := p
    rw [fin_zero_add_one_eq_zero₂ j] at hp ⊢
    simp only [po, coeff_pt_sub_one]
    rw [if_neg]
    intro h
    apply hp; rw [hΓ, Finset.mem_singleton]
    have : n = 0 := by omega
    rw [this]

theorem norm_pt_sub_pt_le_iff (C : PolarGapLaurentChart D S K) (w w' : S) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖(C.pt 0 w - 1) - (C.pt 0 w' - 1)‖ ≤ ρ ↔ ‖w - w'‖ ≤ ρ := by
  rw [C.nr _ ρ hρ]
  constructor
  · intro h; have := h 0 (-1)
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, coeff_pt_sub_one, coeff_pt_sub_one] at this
    simp only [if_true] at this
    rwa [show -w - -w' = -(w - w') by ring, norm_neg] at this
  · intro h j i
    rw [fin_zero_add_one_eq_zero₂ j, map_sub, Pi.sub_apply, Pi.sub_apply, coeff_pt_sub_one, coeff_pt_sub_one]
    split_ifs
    · rw [neg_sub_neg, ← norm_neg, neg_sub]; exact h
    · simpa using hρ

theorem class_pt_sub_mem_filtration_iff (hN1 : N1) (C : PolarGapLaurentChart D S K) (hΓ : D.Γ = {(0, 0)}) {w w' : S} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    C.toCe.cl (C.pt 0 w) - C.toCe.cl (C.pt 0 w') ∈ C.toCe.G ρ ↔ ‖w - w'‖ ≤ ρ := by
  have hn : ∀ v : S, ‖v‖ < 1 → ‖C.pt 0 v - 1‖ < 1 := fun v hv => by
    have := (norm_pt_sub_pt_le_iff C v 0 (norm_nonneg v)).2 (by simp)
    have e : C.pt 0 (0 : S) - 1 = 0 := by
      rw [pt_eq_one_sub_const_mul_monomial C.toLr]; simp
    rw [e, sub_zero] at this; exact lt_of_le_of_lt this hv
  have h := ((hN1 K C.toCe).2.2 ρ hρ).2 _ _ (projection_pt_sub_one C hΓ w) (projection_pt_sub_one C hΓ w') (hn w hw) (hn w' hw')
  rw [add_sub_cancel, add_sub_cancel] at h
  rw [h, norm_pt_sub_pt_le_iff C w w' hρ]

theorem exists_eq_class_pt_of_mem_filtration_one (hN1 : N1) (C : PolarGapLaurentChart D S K) (hΓ : D.Γ = {(0, 0)}) {g : C.toCe.Q} (hg : g ∈ C.toCe.G 1) :
    ∃ w : S, ‖w‖ < 1 ∧ g = C.toCe.cl (C.pt 0 w) := by
  obtain ⟨z, hz, hz1, -, rfl⟩ := (((hN1 K C.toCe).2.2 1 zero_le_one).1 g).mp hg
  obtain ⟨hpos, polarization_condition⟩ := ((C.ft z).2.2.2).mp hz
  refine ⟨-(C.co z 0 (-1)), ?_, ?_⟩
  · rw [norm_neg]; exact lt_of_le_of_lt (singleDisc_norm_coeff_le C.toLr z 0 (-1)) hz1
  · congr 1
    rw [pt_eq_one_sub_const_mul_monomial C.toLr]
    apply singleDisc_ext C.toLr
    intro i
    simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, singleDisc_coeff_one, coeff_const_mul_single_disc, coeff_discMonomial₂]
    rcases lt_trichotomy i (-1) with h | rfl | h
    · have hm : (((-i - 1).toNat : ℕ) : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      have hp := polarization_condition (0, (-i - 1).toNat) (by
        rw [hΓ, Finset.mem_singleton, Prod.mk.injEq, not_and]
        intro _ h0; rw [h0] at hm; simp at hm; omega)
      simp only [po] at hp
      have hi : (-(((-i - 1).toNat : ℤ) + 1)) = i := by omega
      rw [hi] at hp
      simp [hp, show i ≠ 0 by omega, show i ≠ -1 by omega]
    · simp
    · have := hpos 0 i (by omega)
      simp [this, show i ≠ -1 by omega]

theorem origin_not_mem_Eb_of_lt_one {t : S} (h2 : ‖(2 : S)‖ = 1) (ht1 : ‖t‖ = 1) (ht2 : ‖t - 1‖ = 1)
    (hD : ∀ δ < (1 : ℝ), ∀ (p p' : Pt t) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup t δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (T : Pt t) (hT : HasAffineCoordinates₂ T 0 0) : T ∉ NearOriginSubgroup t δ := by
  have h2ne : (2 : S) ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
  have hlz : t ≠ 0 := fun h => by rw [h, norm_zero] at ht1; exact zero_ne_one ht1
  have hlo : t ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at ht2; exact zero_ne_one ht2
  intro hTm
  have hnP : (LegendreAffineCurve t).Nonsingular t 0 := legendre_nonsingular_of_equation₂ h2ne hlz hlo (by ring)
  have hnP' : (LegendreAffineCurve t).Nonsingular 1 0 := legendre_nonsingular_of_equation₂ h2ne hlz hlo (by ring)
  have hsub := coords_sub_two_torsion hlo (⟨hnP, rfl⟩ : HasAffineCoordinates₂ (Point.some _ _ hnP) t 0)
    (⟨hnP', rfl⟩ : HasAffineCoordinates₂ (Point.some _ _ hnP') 1 0)
  have hPT := point_eq_of_coords_eq₂ hsub hT
  rw [← hPT] at hTm
  have := ((hD δ hδ _ _ t 0 1 0 ⟨hnP, rfl⟩ ⟨hnP', rfl⟩ ht1.le hδ0).1 hTm).1
  rw [ht2] at this
  linarith

theorem local_parameter_class_pt (C : PolarGapLaurentChart D S K) {t : S} (γ : C.toCe.Q → Pt t) (hGa : ReadsClassesAsPointsNearZero C t γ)
    (hno : ∀ δ : ℝ, 0 ≤ δ → δ < 1 → ∀ T : Pt t, HasAffineCoordinates₂ T 0 0 → T ∉ NearOriginSubgroup t δ) {w : S} (hw : ‖w‖ < 1) :
    tc (γ (C.toCe.cl (C.pt 0 w))) = w := by
  have γ0 : γ 0 = 0 := by
    have := hGa.2.1 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at this
    simpa using this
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
      apply hno _ (norm_nonneg w) hw _ hT
      have hpt := norm_pt_sub_one_le₂ C.toLr 0 w
      have hclG : C.toCe.cl (C.pt 0 w) ∈ C.toCe.G ‖w‖ :=
        AddSubgroup.subset_closure ⟨_, ⟨lt_of_le_of_lt hpt hw, hpt⟩, rfl⟩
      have hm : γ (C.toCe.cl (C.pt 0 w)) ∈ γ '' (C.toCe.G ‖w‖ : Set _) := ⟨_, hclG, rfl⟩
      rwa [hGa.2.2.1 _ (norm_nonneg _)] at hm
    have hex : ∃ q : S × S, HasAffineCoordinates₂ (γ (C.toCe.cl (C.pt 0 w))) q.1 q.2 := ⟨(x, y), hT⟩
    unfold tc; rw [dif_pos hex]
    obtain ⟨h1, e1⟩ := hex.choose_spec
    obtain ⟨h2, e2⟩ := hT
    have e := e2.symm.trans e1
    simp only [Point.some.injEq] at e
    rw [← e.1, ← e.2, hxy]
    field_simp

end D
end PadicSections.G.LocalCurveModels
