import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.IdealModule
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

theorem norm_coeff_translate_le_of_lt (hP2 : ProductCoefficientBound) {la : S} {x y : K} {e : Fin (r + 1) → ℕ} {ρ₀ : ℝ}
    (H : ChordMapHypotheses C la x y e ρ₀) {xp yp : S} (hb : IsChordBasePoint C x e xp yp) (s₁ s₃ : S) (hs₁ : ‖s₁‖ ≤ 1) :
    ∀ j i, i < -(3 * e j : ℤ) → ‖C.co (y + C.c s₁ * (x - C.c xp) + C.c s₃) j i‖ ≤ ρ₀ := by
  have : IsUltrametricDist S := C.toLr.ul.1
  obtain ⟨-, h0ρ, -, -, -, -, -, -, -, -, -, -, hty, -⟩ := id H
  obtain ⟨-, dc, dt⟩ := dominant_coeff_sub_const C H hb
  have hx1 : ‖x - C.c xp‖ ≤ 1 := (C.nr _ 1 zero_le_one).2 dc
  have hP := hP2 r S K C.toLr (C.c s₁) (x - C.c xp) (fun _ => 0) (fun j => -(2 * e j : ℤ)) ρ₀ h0ρ
    ((norm_laurent_const_le C.toLr s₁).trans hs₁) hx1 (fun j i hi => by
      show ‖C.co (C.c s₁) j i‖ ≤ ρ₀
      rw [C.cs, if_neg (ne_of_lt hi)]; simpa using h0ρ) dt
  intro j i hi
  have hi0 : i ≠ 0 := by omega
  simp only [map_add, Pi.add_apply, C.cs, if_neg hi0, add_zero]
  exact ultrametric_norm_add_le_of_le₁₁ (hty j i hi) (hP j i (by show i < 0 + -(2 * (e j : ℤ)); omega))

theorem norm_coeff_inv_sub_const_le (hP1 : InverseCoefficientBound) {la : S} {x y : K} {e : Fin (r + 1) → ℕ} {ρ₀ : ℝ}
    (H : ChordMapHypotheses C la x y e ρ₀) {xp yp : S} (hb : IsChordBasePoint C x e xp yp) {v : K} (hv : (x - C.c xp) * v = 1)
    (hvn : ‖v‖ ≤ 1) : ∀ j i, i < (2 * e j : ℤ) → ‖C.co v j i‖ ≤ ρ₀ := by
  obtain ⟨-, h0ρ, -⟩ := id H
  obtain ⟨dl, dc, dt⟩ := dominant_coeff_sub_const C H hb
  have h := hP1 r S K C.toLr (x - C.c xp) v (fun j => -(2 * e j : ℤ)) ρ₀ h0ρ dl dc dt hv hvn
  intro j i hi
  exact h j i (by simp only [neg_neg]; exact hi)

end D

theorem translationInvariance_of_coefficientBounds (hP1 : InverseCoefficientBound) (hP2 : ProductCoefficientBound) : ChordClassTranslationInvariance := by
  intro r O S K _ _ _ D C la x y e ρ₀ H p₀ p₁ t x₀ y₀ x₁ y₁ xt yt a₀ b₀ a₁ b₁ hp0 hp1 ht hq0 hq1 hb0 hbq0 hx01 hy01
    hxq hyq hgt
  have : IsUltrametricDist S := C.toLr.ul.1
  have hK : IsUltrametricDist K := C.toCe.um.1
  obtain ⟨-, h0ρ, h1ρ, -, -, -, hxA, hyA, hx1, hy1, hc, htx, hty, -⟩ := id H
  have hb1 := isChordBasePoint_of_near C hb0 hx01 hy01
  have hbq1 := isChordBasePoint_of_near C hbq0 hxq hyq
  obtain ⟨hbt, hxt0, -⟩ := hgt
  have hxt1 : ‖xt - x₁‖ = 1 := by
    have e1 : xt - x₁ = (xt - x₀) + -(x₁ - x₀) := by ring
    rw [e1, ultrametric_norm_add_eq_of_norm_lt (by rw [norm_neg, hxt0]; exact hx01), hxt0]
  have hne0 : x₀ ≠ xt := by intro h; rw [h, sub_self, norm_zero] at hxt0; exact zero_ne_one hxt0
  have hne1 : x₁ ≠ xt := by intro h; rw [h, sub_self, norm_zero] at hxt1; exact zero_ne_one hxt1
  have c0 := legendre_equation_of_coords hp0
  have c1 := legendre_equation_of_coords hp1
  have cq0 := legendre_equation_of_coords hq0
  have cq1 := legendre_equation_of_coords hq1
  have TR0 := productFractionModule_eq_span C H hp0 ht hq0 hb0 hbt hbq0 hne0
  have TR1 := productFractionModule_eq_span C H hp1 ht hq1 hb1 hbt hbq1 hne1
  obtain ⟨i0, it0, iq0, hi0, hi0n, hit0, hit0n, hiq0, hiq0n, A0a, A0b, A0c⟩ :=
    pointFraction_difference_quotient_identities C H hp0 ht hq0 hb0 hbt hbq0 hne0
  obtain ⟨i1, it1, iq1, hi1, hi1n, hit1, hit1n, hiq1, hiq1n, A1a, A1b, A1c⟩ :=
    pointFraction_difference_quotient_identities C H hp1 ht hq1 hb1 hbt hbq1 hne1
  have SP := span_chordUnit_eq_pointFractionModule C H hb0 c0 c1 hx01 hy01
  have SQ := span_chordUnit_eq_pointFractionModule C H hbq0 cq0 cq1 hxq hyq
  have F1 : ∀ i ∈ PointFractionModule C x y x₁ y₁, ChordUnit C x y x₀ y₀ x₁ y₁ * i ∈ PointFractionModule C x y x₀ y₀ := by
    intro i hi
    obtain ⟨a, b, rfl⟩ := (mem_pointFractionModule_iff C).mp hi
    rw [← SP]
    exact Submodule.mem_span_pair.mpr ⟨a, b, by
      show (a : K) * ChordUnit C x y x₀ y₀ x₁ y₁ + (b : K) * (ChordUnit C x y x₀ y₀ x₁ y₁ * PointFraction C x y x₁ y₁) = ChordUnit C x y x₀ y₀ x₁ y₁ * ((a : K) + (b : K) * PointFraction C x y x₁ y₁); ring⟩
  have F2 : ∀ m ∈ ProductFractionModule C x y x₁ y₁ xt yt, ChordUnit C x y x₀ y₀ x₁ y₁ * m ∈ ProductFractionModule C x y x₀ y₀ xt yt := by
    intro m hm
    obtain ⟨i₁, h₁, i₂, h₂, rfl⟩ := (mem_productFractionModule_iff C).mp hm
    exact (mem_productFractionModule_iff C).mpr ⟨_, F1 _ h₁, _, F1 _ h₂, by ring⟩
  have F3 : ∀ m ∈ PointFractionModule C x y a₁ b₁, ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * m ∈ ProductFractionModule C x y x₁ y₁ xt yt := by
    intro m hm
    obtain ⟨a, b, rfl⟩ := (mem_pointFractionModule_iff C).mp hm
    rw [TR1]
    exact Submodule.mem_span_pair.mpr ⟨a, b, by
      show (a : K) * ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) + (b : K) * (((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * PointFraction C x y a₁ b₁) = ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * ((a : K) + (b : K) * PointFraction C x y a₁ b₁); ring⟩
  have F4 : ∀ n ∈ ProductFractionModule C x y x₀ y₀ xt yt, ∃ m' ∈ PointFractionModule C x y a₁ b₁, n = ((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) * (ChordUnit C x y a₀ b₀ a₁ b₁ * m') := by
    intro n hn
    rw [TR0] at hn
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hn
    change (a : K) * ((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) + (b : K) * (((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) * PointFraction C x y a₀ b₀) = n at hab
    have hI : (a : K) + (b : K) * PointFraction C x y a₀ b₀ ∈ PointFractionModule C x y a₀ b₀ := (mem_pointFractionModule_iff C).mpr ⟨a, b, rfl⟩
    rw [← SQ] at hI
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hI
    change (c : K) * ChordUnit C x y a₀ b₀ a₁ b₁ + (d : K) * (ChordUnit C x y a₀ b₀ a₁ b₁ * PointFraction C x y a₁ b₁) = (a : K) + (b : K) * PointFraction C x y a₀ b₀ at hcd
    exact ⟨(c : K) + (d : K) * PointFraction C x y a₁ b₁, (mem_pointFractionModule_iff C).mpr ⟨c, d, rfl⟩, by
      rw [← hab]; linear_combination (-((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹)) * hcd⟩
  have hg0 : PointFraction C x y x₀ y₀ = (y + C.c y₀) * i0 := by unfold PointFraction; rw [ringInverse_eq_of_mul_eq_one₃ hi0]
  have hg1 : PointFraction C x y x₁ y₁ = (y + C.c y₁) * i1 := by unfold PointFraction; rw [ringInverse_eq_of_mul_eq_one₃ hi1]
  have hgt : PointFraction C x y xt yt = (y + C.c yt) * it0 := by unfold PointFraction; rw [ringInverse_eq_of_mul_eq_one₃ hit0]
  have mlt : ∀ {a b : K}, ‖a‖ ≤ 1 → ‖b‖ < 1 → ‖a * b‖ < 1 := fun {a b} ha hb =>
    lt_of_le_of_lt (norm_mul_le _ _) (by nlinarith [norm_nonneg a, norm_nonneg b])
  have mle : ∀ {a b : K}, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a * b‖ ≤ 1 := fun {a b} ha hb => norm_mul_le_of_le_one_of_le₄ ha hb
  have alt : ∀ {a b : K}, ‖a‖ < 1 → ‖b‖ < 1 → ‖a + b‖ < 1 := fun {a b} ha hb =>
    lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  have cle : ∀ s : S, ‖s‖ ≤ 1 → ‖C.c s‖ ≤ 1 := fun s hs => (norm_laurent_const_le C.toLr s).trans hs
  have clt : ∀ s : S, ‖s‖ < 1 → ‖C.c s‖ < 1 := fun s hs => lt_of_le_of_lt (norm_laurent_const_le C.toLr s) hs
  have hy0 : ‖y₀‖ ≤ 1 := hb0.2.2.le
  have hy1' : ‖y₁‖ ≤ 1 := hb1.2.2.le
  have hyt : ‖yt‖ ≤ 1 := hbt.2.2.le
  have hyc : ∀ s : S, ‖s‖ ≤ 1 → ‖y + C.c s‖ ≤ 1 := fun s hs => ultrametric_norm_add_le_of_le₁₁ hy1 (cle s hs)
  have hxc : ∀ s : S, ‖s‖ ≤ 1 → ‖x - C.c s‖ ≤ 1 := fun s hs => ultrametric_norm_sub_le_of_le₈ hx1 (cle s hs)
  have hΛ0 : ‖(y₀ - yt) / (x₀ - xt)‖ ≤ 1 := by
    rw [norm_div, norm_sub_rev x₀, hxt0, div_one]; exact ultrametric_norm_sub_le_of_le₈ hy0 hyt
  have hΛ1 : ‖(y₁ - yt) / (x₁ - xt)‖ ≤ 1 := by
    rw [norm_div, norm_sub_rev x₁, hxt1, div_one]; exact ultrametric_norm_sub_le_of_le₈ hy1' hyt
  have hml0 : ‖(y + C.c ((y₀ - yt) / (x₀ - xt)) * (x - C.c x₀) + C.c y₀)‖ ≤ 1 := ultrametric_norm_add_le_of_le₁₁ (ultrametric_norm_add_le_of_le₁₁ hy1 (mle (cle _ hΛ0) (hxc _ hb0.1))) (cle _ hy0)
  have hl1 : ‖(y - C.c ((y₁ - yt) / (x₁ - xt)) * (x - C.c x₁) - C.c y₁)‖ ≤ 1 := ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ hy1 (mle (cle _ hΛ1) (hxc _ hb1.1))) (cle _ hy1')
  have hal0n : ‖((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹)‖ ≤ 1 := by rw [A0a]; exact mle (mle hml0 hi0n) hit0n
  have hai0n : ‖(PointFraction C x y a₀ b₀ - C.c ((y₀ - yt) / (x₀ - xt)))‖ ≤ 1 := by
    rw [A0b]
    exact mle (ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ hy1 (mle (cle _ hΛ0) (hxc _ hb0.1))) (cle _ hy0)) hiq0n
  have hai1n : ‖(PointFraction C x y a₁ b₁ - C.c ((y₁ - yt) / (x₁ - xt)))‖ ≤ 1 := by rw [A1b]; exact mle hl1 hiq1n
  have hdi : i0 - i1 = i0 * i1 * (C.c x₀ - C.c x₁) := by linear_combination (-i0) * hi1 + i1 * hi0
  have hdg : ‖PointFraction C x y x₀ y₀ - PointFraction C x y x₁ y₁‖ < 1 := by
    have e1 : PointFraction C x y x₀ y₀ - PointFraction C x y x₁ y₁ = C.c (y₀ - y₁) * i0 + (y + C.c y₁) * (i0 * i1 * C.c (x₀ - x₁)) := by
      rw [hg0, hg1, map_sub, map_sub]; linear_combination (y + C.c y₁) * hdi
    rw [e1]
    refine alt (by rw [mul_comm]; exact mlt hi0n (clt _ (by rw [norm_sub_rev]; exact hy01)))
      (mlt (hyc _ hy1') (mlt (mle hi0n hi1n) (clt _ (by rw [norm_sub_rev]; exact hx01))))
  have hdk : ‖C.c (xt - x₀)⁻¹ - C.c (xt - x₁)⁻¹‖ < 1 := by
    rw [← map_sub]
    refine clt _ ?_
    have ha : xt - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne0)
    have hb : xt - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
    rw [inv_sub_inv ha hb, norm_div, norm_mul, hxt0, hxt1, mul_one, div_one]
    have e1 : xt - x₁ - (xt - x₀) = -(x₁ - x₀) := by ring
    rw [e1, norm_neg]; exact hx01
  have hk1 : ‖C.c (xt - x₁)⁻¹‖ ≤ 1 := cle _ (by rw [norm_inv, hxt1, inv_one])
  have hgtn : ‖PointFraction C x y xt yt - PointFraction C x y x₀ y₀‖ ≤ 1 := by
    rw [hgt, hg0]; exact ultrametric_norm_sub_le_of_le₈ (mle (hyc _ hyt) hit0n) (mle (hyc _ hy0) hi0n)
  have hd01 : ‖((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) - ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹)‖ < 1 := by
    have e1 : ((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) - ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) = (PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * (C.c (xt - x₀)⁻¹ - C.c (xt - x₁)⁻¹) -
        (PointFraction C x y x₀ y₀ - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹ := by ring
    rw [e1, sub_eq_add_neg]
    exact alt (mlt hgtn hdk) (by rw [norm_neg, mul_comm]; exact mlt hk1 hdg)
  have Up : ‖ChordUnit C x y x₀ y₀ x₁ y₁ - 1‖ < 1 := lt_of_le_of_lt (norm_chordUnit_sub_one_le C H hb0 hx01 hy01).2 (norm_chordUnit_sub_one_le C H hb0 hx01 hy01).1
  have Uq : ‖ChordUnit C x y a₀ b₀ a₁ b₁ - 1‖ < 1 := lt_of_le_of_lt (norm_chordUnit_sub_one_le C H hbq0 hxq hyq).2 (norm_chordUnit_sub_one_le C H hbq0 hxq hyq).1
  obtain ⟨wq, hwq, hwqn⟩ := exists_inv_norm_le_one_of_near_one C.toCe Uq
  have Uw := norm_inv_sub_one_lt_one₂ Uq hwq hwqn
  have hvI : ∀ m ∈ PointFractionModule C x y a₁ b₁, ChordUnit C x y x₀ y₀ x₁ y₁ * wq * ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * (PointFraction C x y a₀ b₀ - C.c ((y₀ - yt) / (x₀ - xt))) * m ∈ PointFractionModule C x y a₁ b₁ := by
    intro m hm
    obtain ⟨m', hm', he⟩ := F4 _ (F2 _ (F3 m hm))
    have e1 : ChordUnit C x y x₀ y₀ x₁ y₁ * wq * ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * (PointFraction C x y a₀ b₀ - C.c ((y₀ - yt) / (x₀ - xt))) * m = m' := by
      linear_combination (wq * (PointFraction C x y a₀ b₀ - C.c ((y₀ - yt) / (x₀ - xt)))) * he + (m' * ChordUnit C x y a₀ b₀ a₁ b₁ * wq) * A0c + m' * hwq
    rw [e1]; exact hm'
  have h1I : (1 : K) ∈ PointFractionModule C x y a₁ b₁ := Submodule.subset_span (Set.mem_insert _ _)
  have hgI : PointFraction C x y a₁ b₁ ∈ PointFractionModule C x y a₁ b₁ := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hvA : ChordUnit C x y x₀ y₀ x₁ y₁ * wq * ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * (PointFraction C x y a₀ b₀ - C.c ((y₀ - yt) / (x₀ - xt))) ∈ C.A :=
    mem_subring_of_mem_pointFractionModule C H hbq1 cq1 (by simpa using hvI 1 h1I) (hvI _ hgI)
  have hvU : ‖ChordUnit C x y x₀ y₀ x₁ y₁ * wq * ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * (PointFraction C x y a₀ b₀ - C.c ((y₀ - yt) / (x₀ - xt))) - 1‖ < 1 := by
    have e1 : ChordUnit C x y x₀ y₀ x₁ y₁ * wq * ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * (PointFraction C x y a₀ b₀ - C.c ((y₀ - yt) / (x₀ - xt))) = (ChordUnit C x y x₀ y₀ x₁ y₁ * wq) * (((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * (PointFraction C x y a₀ b₀ - C.c ((y₀ - yt) / (x₀ - xt)))) := by ring
    rw [e1]
    refine norm_mul_sub_one_lt_one₄ C.toCe (norm_mul_sub_one_lt_one₄ C.toCe Up Uw) ?_
    have e2 : ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * (PointFraction C x y a₀ b₀ - C.c ((y₀ - yt) / (x₀ - xt))) - 1 = -((((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) - ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹)) * (PointFraction C x y a₀ b₀ - C.c ((y₀ - yt) / (x₀ - xt)))) := by linear_combination A0c
    rw [e2, norm_neg, mul_comm]; exact mlt hai0n hd01
  have hζU : ‖((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) * (PointFraction C x y a₁ b₁ - C.c ((y₁ - yt) / (x₁ - xt))) - 1‖ < 1 := by
    have e2 : ((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) * (PointFraction C x y a₁ b₁ - C.c ((y₁ - yt) / (x₁ - xt))) - 1 = (((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) - ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹)) * (PointFraction C x y a₁ b₁ - C.c ((y₁ - yt) / (x₁ - xt))) := by linear_combination A1c
    rw [e2, mul_comm]; exact mlt hai1n hd01
  have hdec : ChordUnit C x y x₀ y₀ x₁ y₁ = (ChordUnit C x y x₀ y₀ x₁ y₁ * wq * ((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * (PointFraction C x y a₀ b₀ - C.c ((y₀ - yt) / (x₀ - xt)))) * ChordUnit C x y a₀ b₀ a₁ b₁ * (((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) * (PointFraction C x y a₁ b₁ - C.c ((y₁ - yt) / (x₁ - xt)))) := by
    linear_combination (-ChordUnit C x y x₀ y₀ x₁ y₁ * ((((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) * (PointFraction C x y a₀ b₀ - C.c ((y₀ - yt) / (x₀ - xt)))) * (((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * (PointFraction C x y a₁ b₁ - C.c ((y₁ - yt) / (x₁ - xt)))))) * hwq + (-ChordUnit C x y x₀ y₀ x₁ y₁ * (((PointFraction C x y xt yt - PointFraction C x y x₁ y₁) * C.c (xt - x₁)⁻¹) * (PointFraction C x y a₁ b₁ - C.c ((y₁ - yt) / (x₁ - xt))))) * A0c +
      (-ChordUnit C x y x₀ y₀ x₁ y₁) * A1c
  have S_i0 := norm_coeff_inv_sub_const_le C hP1 H hb0 hi0 hi0n
  have S_it := norm_coeff_inv_sub_const_le C hP1 H hbt hit0 hit0n
  have S_iq1 := norm_coeff_inv_sub_const_le C hP1 H hbq1 hiq1 hiq1n
  have S_m0 := norm_coeff_translate_le_of_lt C hP2 H hb0 ((y₀ - yt) / (x₀ - xt)) y₀ hΛ0
  have S_l1 : ∀ j i, i < -(3 * e j : ℤ) → ‖C.co (y - C.c ((y₁ - yt) / (x₁ - xt)) * (x - C.c x₁) - C.c y₁) j i‖ ≤ ρ₀ := by
    have e1 : (y - C.c ((y₁ - yt) / (x₁ - xt)) * (x - C.c x₁) - C.c y₁) = y + C.c (-((y₁ - yt) / (x₁ - xt))) * (x - C.c x₁) + C.c (-y₁) := by
      simp only [map_neg]; ring
    rw [e1]; exact norm_coeff_translate_le_of_lt C hP2 H hb1 _ _ (by rw [norm_neg]; exact hΛ1)
  have P_a := hP2 r S K C.toLr (y + C.c ((y₀ - yt) / (x₀ - xt)) * (x - C.c x₀) + C.c y₀) i0 (fun j => -(3 * e j : ℤ)) (fun j => (2 * e j : ℤ)) ρ₀ h0ρ hml0 hi0n S_m0 S_i0
  have P_b := hP2 r S K C.toLr ((y + C.c ((y₀ - yt) / (x₀ - xt)) * (x - C.c x₀) + C.c y₀) * i0) it0 (fun j => -(3 * e j : ℤ) + (2 * e j : ℤ)) (fun j => (2 * e j : ℤ)) ρ₀
    h0ρ (mle hml0 hi0n) hit0n P_a S_it
  have P_c := hP2 r S K C.toLr (y - C.c ((y₁ - yt) / (x₁ - xt)) * (x - C.c x₁) - C.c y₁) iq1 (fun j => -(3 * e j : ℤ)) (fun j => (2 * e j : ℤ)) ρ₀ h0ρ hl1 hiq1n S_l1 S_iq1
  have P_d := hP2 r S K C.toLr ((y + C.c ((y₀ - yt) / (x₀ - xt)) * (x - C.c x₀) + C.c y₀) * i0 * it0) ((y - C.c ((y₁ - yt) / (x₁ - xt)) * (x - C.c x₁) - C.c y₁) * iq1)
    (fun j => -(3 * e j : ℤ) + (2 * e j : ℤ) + (2 * e j : ℤ)) (fun j => -(3 * e j : ℤ) + (2 * e j : ℤ)) ρ₀ h0ρ
    (mle (mle hml0 hi0n) hit0n) (mle hl1 hiq1n) P_b P_c
  have polarization_condition : ∀ j (n : ℤ), n < 0 → ‖C.co (((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) * (PointFraction C x y a₁ b₁ - C.c ((y₁ - yt) / (x₁ - xt))) - 1) j n‖ ≤ ρ₀ := by
    intro j n hn
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, laurent_coeff_one C.toLr, if_neg (ne_of_lt hn), sub_zero, A0a, A1b]
    exact P_d j n (by show n < -(3 * (e j : ℤ)) + 2 * (e j : ℤ) + 2 * (e j : ℤ) + (-(3 * (e j : ℤ)) + 2 * (e j : ℤ)); omega)
  have hcl := class_one_add_mem_filtration_of_polar_le C h0ρ hζU polarization_condition
  rw [add_sub_cancel] at hcl
  have hU_vq := norm_mul_sub_one_lt_one₄ C.toCe hvU Uq
  rw [hdec, coverClass_mul C (isUnit_of_norm_sub_one_lt_one C.toCe hU_vq) (isUnit_of_norm_sub_one_lt_one C.toCe hζU),
    coverClass_mul C (isUnit_of_norm_sub_one_lt_one C.toCe hvU) (isUnit_of_norm_sub_one_lt_one C.toCe Uq), class_eq_zero_of_mem_affine_subring C hvA hvU]
  have e3 : (0 : C.toCe.Q) + C.toCe.cl (ChordUnit C x y a₀ b₀ a₁ b₁) + C.toCe.cl (((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) * (PointFraction C x y a₁ b₁ - C.c ((y₁ - yt) / (x₁ - xt)))) - C.toCe.cl (ChordUnit C x y a₀ b₀ a₁ b₁) =
      C.toCe.cl (((PointFraction C x y xt yt - PointFraction C x y x₀ y₀) * C.c (xt - x₀)⁻¹) * (PointFraction C x y a₁ b₁ - C.c ((y₁ - yt) / (x₁ - xt)))) := by abel
  rw [e3]; exact hcl

end PadicSections.G.LocalCurveModels
