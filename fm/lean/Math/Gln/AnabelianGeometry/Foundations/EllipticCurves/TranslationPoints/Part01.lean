import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.BasePoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Statement
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LaurentUnitCriterion
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.NormBounds
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem coords_unique₂ {S : Type} [Field S] {la : S} {p : Pt la} {x y x' y' : S}
    (h : HasAffineCoordinates₂ p x y) (h' : HasAffineCoordinates₂ p x' y') : x = x' ∧ y = y' := by
  obtain ⟨hn, rfl⟩ := h
  obtain ⟨hn', h2⟩ := h'
  rw [WeierstrassCurve.Affine.Point.some.injEq] at h2
  exact ⟨h2.1, h2.2⟩

theorem ne_zero_of_coords {S : Type} [Field S] {la : S} {p : Pt la} {x y : S} (h : HasAffineCoordinates₂ p x y) : p ≠ 0 := by
  obtain ⟨hn, rfl⟩ := h
  intro h0; cases h0

theorem eq_zero_of_not_exists_coords {S : Type} [Field S] {la : S} (p : Pt la) (hn : ¬∃ x y, HasAffineCoordinates₂ p x y) : p = 0 := by
  cases p with
  | zero => rfl
  | some x y h => exact absurd ⟨x, y, h, rfl⟩ hn

theorem legendre_equation_of_coords {S : Type} [Field S] {la : S} {p : Pt la} {x y : S} (h : HasAffineCoordinates₂ p x y) :
    y ^ 2 = x * (x - 1) * (x - la) := by
  obtain ⟨hn, -⟩ := h
  have he := hn.1
  rw [WeierstrassCurve.Affine.equation_iff] at he
  simp only [LegendreAffineCurve] at he
  linear_combination he

theorem norm_x_le_norm_y_of_one_lt {S : Type} [NormedField S] [IsUltrametricDist S] {la : S} (hla : ‖la‖ = 1)
    {p : Pt la} {x y : S} (h : HasAffineCoordinates₂ p x y) (hx : 1 < ‖x‖) : ‖x‖ ≤ ‖y‖ := by
  have he := legendre_equation_of_coords h
  have h1 : ‖x - 1‖ = ‖x‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_one]; exact hx.ne')]
    rw [norm_neg, norm_one]; exact max_eq_left hx.le
  have h2 : ‖x - la‖ = ‖x‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, hla]; exact hx.ne')]
    rw [norm_neg, hla]; exact max_eq_left hx.le
  have h3 : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
    rw [← norm_pow, he, norm_mul, norm_mul, h1, h2]; ring
  by_contra hc'
  have hc := lt_of_not_ge hc'
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
  nlinarith [mul_lt_mul'' hc hc hy0 hy0]

theorem mem_nearOriginSubgroup_one {S : Type} [NormedField S] [IsUltrametricDist S] {la : S} (hla : ‖la‖ = 1)
    {δ : ℝ} {p : Pt la} (hp : p ∈ NearOriginSubgroup la δ) : p ∈ NearOriginSubgroup la 1 := by
  unfold NearOriginSubgroup at hp ⊢
  refine AddSubgroup.closure_mono ?_ hp
  intro q hq x y hc
  exact ⟨(hq x y hc).1, by rw [one_mul]; exact norm_x_le_norm_y_of_one_lt hla hc (hq x y hc).1⟩

section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

theorem coverFiltration_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : C.toCe.G ρ ≤ C.toCe.G ρ' := by
  unfold Ce.G
  exact AddSubgroup.closure_mono (Set.image_mono fun u hu => ⟨hu.1, hu.2.trans h⟩)

theorem coverClass_one : C.toCe.cl 1 = 0 := by
  unfold Ce.cl
  rw [dif_pos isUnit_one]
  have : (isUnit_one : IsUnit (1 : K)).unit = 1 := Units.ext rfl
  rw [this]; rfl

theorem class_mem_filtration_of_norm_sub_one_le {u : K} {δ : ℝ} (h : U1 u) (hδ : ‖u - 1‖ ≤ δ) : C.toCe.cl u ∈ C.toCe.G δ :=
  AddSubgroup.subset_closure ⟨u, ⟨h, hδ⟩, rfl⟩


theorem exists_inv_sub_const_of_isChordBasePoint {la : S} {x y : K} {e : Fin (r + 1) → ℕ} {ρ₀ : ℝ} (H : ChordMapHypotheses C la x y e ρ₀)
    {x₀ y₀ : S} (hb : IsChordBasePoint C x e x₀ y₀) : ∃ v, (x - C.c x₀) * v = 1 ∧ ‖v‖ ≤ 1 := by
  obtain ⟨-, h0, h1, -, -, -, -, -, hx1, -, -, htx, -, hlead⟩ := H
  obtain ⟨hx0, he, -⟩ := hb
  have : IsUltrametricDist S := C.toLr.ul.1
  have hco : ∀ j n, C.co (x - C.c x₀) j n = C.co x j n - (if n = 0 then x₀ else 0) := by
    intro j n; rw [map_sub, Pi.sub_apply, Pi.sub_apply, C.cs]
  have hxc : ∀ j n, ‖C.co x j n‖ ≤ 1 := fun j n => (C.nr x 1 zero_le_one).1 hx1 j n
  refine exists_inv_of_unit_leading_coeff C.toLr (isCompleteUltrametricRing_of_ce C.toCe) (x - C.c x₀) (fun j => -(2 * e j : ℤ)) ρ₀ h0 h1 ?_ ?_ ?_
  · intro j
    by_cases hj : e j = 0
    · have h00 : (-(2 * e j : ℤ)) = 0 := by simp [hj]
      show ∃ v, C.co (x - C.c x₀) j (-(2 * e j : ℤ)) * v = 1 ∧ ‖v‖ ≤ 1
      rw [hco, h00, if_pos rfl]
      have hn : ‖C.co x j 0 - x₀‖ = 1 := by rw [norm_sub_rev]; exact he j hj
      have hne : C.co x j 0 - x₀ ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
      exact ⟨(C.co x j 0 - x₀)⁻¹, mul_inv_cancel₀ hne, by rw [norm_inv, hn, inv_one]⟩
    · have hpos : 0 < e j := Nat.pos_of_ne_zero hj
      have hne0 : (-(2 * e j : ℤ)) ≠ 0 := by omega
      show ∃ v, C.co (x - C.c x₀) j (-(2 * e j : ℤ)) * v = 1 ∧ ‖v‖ ≤ 1
      rw [hco, if_neg hne0, sub_zero]
      have hn := hlead j hpos
      have hne : C.co x j (-(2 * e j : ℤ)) ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
      exact ⟨_, mul_inv_cancel₀ hne, by rw [norm_inv, hn, inv_one]⟩
  · intro j i
    rw [hco]
    split_ifs
    · exact ultrametric_norm_sub_le_of_le₈ (hxc j i) hx0
    · rw [sub_zero]; exact hxc j i
  · intro j i hi
    have hi0 : i ≠ 0 := by omega
    rw [hco, if_neg hi0, sub_zero]; exact htx j i hi

theorem norm_chordUnit_sub_one_le {la : S} {x y : K} {e : Fin (r + 1) → ℕ} {ρ₀ : ℝ} (H : ChordMapHypotheses C la x y e ρ₀)
    {x₀ y₀ x₁ y₁ : S} (hb : IsChordBasePoint C x e x₀ y₀) (hxs : ‖x₁ - x₀‖ < 1) (hys : ‖y₁ - y₀‖ < 1) :
    ‖(x₁ - x₀) / (y₁ + y₀)‖ < 1 ∧ ‖ChordUnit C x y x₀ y₀ x₁ y₁ - 1‖ ≤ ‖(x₁ - x₀) / (y₁ + y₀)‖ := by
  have : IsUltrametricDist S := C.toLr.ul.1
  have : IsUltrametricDist K := C.toCe.um.1
  obtain ⟨v, hv, hvn⟩ := exists_inv_sub_const_of_isChordBasePoint C H hb
  obtain ⟨-, -, -, htwo, -, -, -, -, -, hy1, -, -, -, -⟩ := H
  obtain ⟨-, -, hy0⟩ := hb
  have h2y : ‖2 * y₀‖ = 1 := by rw [norm_mul, htwo, hy0, one_mul]
  have hs : ‖y₁ + y₀‖ = 1 := by
    have e1 : y₁ + y₀ = 2 * y₀ + (y₁ - y₀) := by ring
    rw [e1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h2y]; exact hys.ne'), h2y]
    exact max_eq_left hys.le
  have hε : ‖(x₁ - x₀) / (y₁ + y₀)‖ = ‖x₁ - x₀‖ := by rw [norm_div, hs, div_one]
  refine ⟨by rw [hε]; exact hxs, ?_⟩
  unfold ChordUnit
  rw [ringInverse_eq_of_mul_eq_one₃ hv, sub_sub_cancel_left, norm_neg]
  have hyc : ‖y + C.c y₀‖ ≤ 1 := ultrametric_norm_add_le_of_le₁₁ hy1 ((norm_laurent_const_le C.toLr y₀).trans hy0.le)
  calc ‖C.c ((x₁ - x₀) / (y₁ + y₀)) * (y + C.c y₀) * v‖
        ≤ ‖C.c ((x₁ - x₀) / (y₁ + y₀))‖ * ‖y + C.c y₀‖ * ‖v‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖(x₁ - x₀) / (y₁ + y₀)‖ * 1 * 1 :=
          mul_le_mul (mul_le_mul (norm_laurent_const_le C.toLr _) hyc (norm_nonneg _) (norm_nonneg _)) hvn
            (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem isChordBasePoint_of_near {x : K} {e : Fin (r + 1) → ℕ} {x₀ y₀ x₁ y₁ : S} (hb : IsChordBasePoint C x e x₀ y₀)
    (hxs : ‖x₁ - x₀‖ < 1) (hys : ‖y₁ - y₀‖ < 1) : IsChordBasePoint C x e x₁ y₁ := by
  have : IsUltrametricDist S := C.toLr.ul.1
  obtain ⟨hx0, he, hy0⟩ := hb
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · have e1 : x₁ = x₀ + (x₁ - x₀) := by ring
    rw [e1]; exact ultrametric_norm_add_le_of_le₁₁ hx0 hxs.le
  · have e1 : x₁ - C.co x j 0 = (x₀ - C.co x j 0) + (x₁ - x₀) := by ring
    rw [e1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [he j hj]; exact hxs.ne'), he j hj]
    exact max_eq_left hxs.le
  · have e1 : y₁ = y₀ + (y₁ - y₀) := by ring
    rw [e1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hy0]; exact hys.ne'), hy0]
    exact max_eq_left hys.le

def ChordClassMap {la : S} (x y : K) (x₀ y₀ : S) (p₀ p : Pt la) : C.toCe.Q :=
  if h : ∃ x₁ y₁, HasAffineCoordinates₂ (p₀ + p) x₁ y₁ then -C.toCe.cl (ChordUnit C x y x₀ y₀ h.choose h.choose_spec.choose) else 0

theorem chordClassMap_eq_neg_class {la : S} {x y : K} {x₀ y₀ x₁ y₁ : S} {p₀ p : Pt la} (h : HasAffineCoordinates₂ (p₀ + p) x₁ y₁) :
    ChordClassMap C x y x₀ y₀ p₀ p = -C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁) := by
  have hex : ∃ x₁ y₁, HasAffineCoordinates₂ (p₀ + p) x₁ y₁ := ⟨x₁, y₁, h⟩
  unfold ChordClassMap
  rw [dif_pos hex]
  obtain ⟨e1, e2⟩ := coords_unique₂ hex.choose_spec.choose_spec h
  rw [e2, e1]

theorem chordClassMap_zero {la : S} {x y : K} {x₀ y₀ : S} {p₀ : Pt la} (h : HasAffineCoordinates₂ p₀ x₀ y₀) :
    ChordClassMap C x y x₀ y₀ p₀ 0 = 0 := by
  rw [chordClassMap_eq_neg_class C (p := 0) (by rw [add_zero]; exact h)]
  unfold ChordUnit
  rw [sub_self, zero_div, map_zero, zero_mul, zero_mul, sub_zero, coverClass_one, neg_zero]

end D

theorem chord_map_of_chain_rule_of_independence (hA : SmallTranslationBound) (hB : NearPointDifferenceSize) (hC : ChordClassChainRule) (hF : ChordClassBasePointIndependence) : ChordMapOnCovers := by
  intro r O S K _ _ _ D C la x y e ρ₀ hS h0 h1 htwo hla hla1 hx hy hx1 hy1 hc htx hty hlead
  have H : ChordMapHypotheses C la x y e ρ₀ := ⟨hS, h0, h1, htwo, hla, hla1, hx, hy, hx1, hy1, hc, htx, hty, hlead⟩
  have hu : IsUltrametricDist S := C.toLr.ul.1
  by_cases hb : ∃ (p₀ : Pt la) (x₀ y₀ : S), HasAffineCoordinates₂ p₀ x₀ y₀ ∧ IsChordBasePoint C x e x₀ y₀
  swap
  · refine ⟨0, fun p _ => ⟨zero_mem _, fun _ _ _ => zero_mem _, fun _ _ => by simp⟩, ?_⟩
    intro p₀ p₁ x₀ y₀ x₁ y₁ hp0 _ hx0 he hy0 _ _
    exact absurd ⟨p₀, x₀, y₀, hp0, hx0, he, hy0⟩ hb
  obtain ⟨ps, xs, ys, hps, hbs⟩ := hb
  set φ := ChordClassMap C x y xs ys ps with hφ
  have hEA : ∀ (q : Pt la) (a b : S), HasAffineCoordinates₂ q a b → IsChordBasePoint C x e a b → ∀ p ∈ NearOriginSubgroup la 1,
      ∃ a₁ b₁, HasAffineCoordinates₂ (q + p) a₁ b₁ ∧ ‖a₁ - a‖ < 1 ∧ ‖b₁ - b‖ < 1 :=
    fun q a b hq hb' p hp => hA S la hu htwo hla hla1 q a b hq hb'.1 hb'.2.2 p hp
  have hdiff : ∀ (q₀ q₁ : Pt la) (a₀ b₀ a₁ b₁ : S), HasAffineCoordinates₂ q₀ a₀ b₀ → HasAffineCoordinates₂ q₁ a₁ b₁ → IsChordBasePoint C x e a₀ b₀ →
      ‖a₁ - a₀‖ < 1 → ‖b₁ - b₀‖ < 1 → q₁ - q₀ ∈ NearOriginSubgroup la 1 := by
    intro q₀ q₁ a₀ b₀ a₁ b₁ hq0 hq1 hb0 hxs hys
    by_cases hne : q₁ = q₀
    · rw [hne, sub_self]; exact zero_mem _
    obtain ⟨xg, yg, hg, hg1, hg2, -⟩ := hB S la hu htwo hla hla1 q₀ q₁ a₀ b₀ a₁ b₁ hq0 hq1 hb0.1 hb0.2.2 hxs hys hne
    refine AddSubgroup.subset_closure ?_
    intro x' y' hc'
    obtain ⟨e1, e2⟩ := coords_unique₂ hg hc'
    rw [← e1, ← e2]
    exact ⟨hg1, by rw [one_mul]; exact hg2⟩
  have hadd : ∀ p ∈ NearOriginSubgroup la 1, ∀ p' ∈ NearOriginSubgroup la 1, φ (p + p') - φ p - φ p' ∈ C.toCe.G ρ₀ := by
    intro p hp p' hp'
    obtain ⟨a₁, b₁, h1c, h1x, h1y⟩ := hEA ps xs ys hps hbs p hp
    have hb1 := isChordBasePoint_of_near C hbs h1x h1y
    obtain ⟨a₂, b₂, h2c, h2x, h2y⟩ := hEA (ps + p) a₁ b₁ h1c hb1 p' hp'
    obtain ⟨c₁, d₁, h3c, h3x, h3y⟩ := hEA ps xs ys hps hbs p' hp'
    have h2c' : HasAffineCoordinates₂ (ps + (p + p')) a₂ b₂ := by rw [← add_assoc]; exact h2c
    rw [hφ, chordClassMap_eq_neg_class C h2c', chordClassMap_eq_neg_class C h1c, chordClassMap_eq_neg_class C h3c]
    have T1 := hC r O S K D C la x y e ρ₀ H ps (ps + p) (ps + p + p') xs ys a₁ b₁ a₂ b₂ hps h1c h2c hbs h1x h1y h2x h2y
    have T2 := hF r O S K D C la x y e ρ₀ H (ps + p) (ps + p + p') ps (ps + p') a₁ b₁ a₂ b₂ xs ys c₁ d₁ h1c h2c hps h3c
      hb1 hbs h2x h2y h3x h3y (by abel)
    have key : -C.toCe.cl (ChordUnit C x y xs ys a₂ b₂) - -C.toCe.cl (ChordUnit C x y xs ys a₁ b₁) -
        -C.toCe.cl (ChordUnit C x y xs ys c₁ d₁) =
      -((C.toCe.cl (ChordUnit C x y xs ys a₂ b₂) - C.toCe.cl (ChordUnit C x y xs ys a₁ b₁) -
          C.toCe.cl (ChordUnit C x y a₁ b₁ a₂ b₂)) +
        (C.toCe.cl (ChordUnit C x y a₁ b₁ a₂ b₂) - C.toCe.cl (ChordUnit C x y xs ys c₁ d₁))) := by abel
    rw [key]; exact neg_mem (add_mem T1 T2)
  have hval : ∀ p ∈ NearOriginSubgroup la 1, ∃ a₁ b₁, HasAffineCoordinates₂ (ps + p) a₁ b₁ ∧ ‖a₁ - xs‖ < 1 ∧ ‖b₁ - ys‖ < 1 ∧
      φ p = -C.toCe.cl (ChordUnit C x y xs ys a₁ b₁) := by
    intro p hp
    obtain ⟨a₁, b₁, h1c, h1x, h1y⟩ := hEA ps xs ys hps hbs p hp
    exact ⟨a₁, b₁, h1c, h1x, h1y, chordClassMap_eq_neg_class C h1c⟩
  have hphi0 : φ 0 = 0 := chordClassMap_zero C hps
  refine ⟨φ, fun p hp => ⟨?_, fun δ hδ hpδ => ?_, fun p' hp' => hadd p hp p' hp'⟩, ?_⟩
  · obtain ⟨a₁, b₁, -, h1x, h1y, hv⟩ := hval p hp
    obtain ⟨hε, hu1⟩ := norm_chordUnit_sub_one_le C H hbs h1x h1y
    rw [hv]; exact neg_mem (class_mem_filtration_of_norm_sub_one_le C (lt_of_le_of_lt hu1 hε) (hu1.trans hε.le))
  · have hsub : ∀ q ∈ NearOriginSubgroup la δ, q ∈ NearOriginSubgroup la 1 := fun q hq => mem_nearOriginSubgroup_one hla hq
    have hm : C.toCe.G ρ₀ ≤ C.toCe.G (max δ ρ₀) := coverFiltration_mono C (le_max_right _ _)
    clear hp
    unfold NearOriginSubgroup at hpδ hsub
    induction hpδ using AddSubgroup.closure_induction with
    | mem g hg =>
      by_cases hgc : ∃ xg yg, HasAffineCoordinates₂ g xg yg
      · obtain ⟨xg, yg, hgc⟩ := hgc
        have hg1 : g ∈ NearOriginSubgroup la 1 := hsub g (AddSubgroup.subset_closure hg)
        obtain ⟨a₁, b₁, h1c, h1x, h1y, hv⟩ := hval g hg1
        have hne : ps + g ≠ ps := by
          intro h; apply ne_zero_of_coords hgc; simpa using h
        obtain ⟨xg', yg', hg', hg'1, hg'2, hg'3⟩ :=
          hB S la hu htwo hla hla1 ps (ps + g) xs ys a₁ b₁ hps h1c hbs.1 hbs.2.2 h1x h1y hne
        rw [add_sub_cancel_left] at hg'
        obtain ⟨e1, e2⟩ := coords_unique₂ hgc hg'
        simp only [← e1, ← e2] at hg'3 hg'1 hg'2
        obtain ⟨hε, hu1⟩ := norm_chordUnit_sub_one_le C H hbs h1x h1y
        have hyg : 0 < ‖yg‖ := by linarith
        have hεδ : ‖(a₁ - xs) / (b₁ + ys)‖ ≤ δ := by
          have h5 := (hg xg yg hgc).2
          rw [hg'3] at h5
          exact le_of_mul_le_mul_right h5 hyg
        rw [hv]
        exact neg_mem (class_mem_filtration_of_norm_sub_one_le C (lt_of_le_of_lt hu1 hε) (hu1.trans (hεδ.trans (le_max_left _ _))))
      · rw [eq_zero_of_not_exists_coords g hgc, hphi0]; exact zero_mem _
    | zero => rw [hphi0]; exact zero_mem _
    | add a b ha hb iha ihb =>
      have e1 : φ (a + b) = (φ (a + b) - φ a - φ b) + φ a + φ b := by abel
      rw [e1]
      exact add_mem (add_mem (hm (hadd a (hsub a ha) b (hsub b hb))) iha) ihb
    | neg a ha iha =>
      have t := hadd a (hsub a ha) (-a) (neg_mem (hsub a ha))
      rw [add_neg_cancel, hphi0] at t
      have e1 : φ (-a) = -(0 - φ a - φ (-a)) - φ a := by abel
      rw [e1]; exact sub_mem (neg_mem (hm t)) iha
  · intro p₀ p₁ x₀ y₀ x₁ y₁ hp0 hp1 hx0 he hy0 hxs hys
    have hb0 : IsChordBasePoint C x e x₀ y₀ := ⟨hx0, he, hy0⟩
    have hd := hdiff p₀ p₁ x₀ y₀ x₁ y₁ hp0 hp1 hb0 hxs hys
    obtain ⟨a₁, b₁, h1c, h1x, h1y, hv⟩ := hval (p₁ - p₀) hd
    have T := hF r O S K D C la x y e ρ₀ H ps (ps + (p₁ - p₀)) p₀ p₁ xs ys a₁ b₁ x₀ y₀ x₁ y₁ hps h1c hp0 hp1 hbs hb0
      h1x h1y hxs hys (by abel)
    rw [hv]
    have e1 : -C.toCe.cl (ChordUnit C x y xs ys a₁ b₁) +
        C.toCe.cl (1 - C.c ((x₁ - x₀) / (y₁ + y₀)) * (y + C.c y₀) * Ring.inverse (x - C.c x₀)) =
      -(C.toCe.cl (ChordUnit C x y xs ys a₁ b₁) - C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁)) := by
      unfold ChordUnit; abel
    rw [e1]; exact neg_mem T

end PadicSections.G.LocalCurveModels
