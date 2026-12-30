import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GenericTranslation.ConditionPolynomial
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GenericTranslation.ThirdIntersection
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GenericTranslation.ConstantTerms
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels

theorem norm_y_eq_one_of_legendre_factors {S : Type} [NormedField S] {la X Y : S} (h : Y ^ 2 = X * (X - 1) * (X - la))
    (h0 : ‖X‖ = 1) (h1 : ‖X - 1‖ = 1) (h2 : ‖X - la‖ = 1) : ‖Y‖ = 1 := by
  have : ‖Y‖ ^ 2 = 1 := by rw [← norm_pow, h, norm_mul, norm_mul, h0, h1, h2]; norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this

theorem exists_generic_translation : BasePointsJoinedByTwoTranslations := by
  intro r O S K _ _ _ D C la x y e ρ₀ H p₀ q₀ x₀ y₀ a₀ b₀ hp0 hb0 hq0 hbq
  have hu : IsUltrametricDist S := C.toLr.ul.1
  obtain ⟨hAC, -, -, h2, hla, -⟩ := id H
  obtain ⟨hx₀, hX₀, hy₀⟩ := id hb0
  obtain ⟨ha₀, hXa, hb₀⟩ := id hbq
  have ex := legendre_equation_of_coords hp0
  have ea := legendre_equation_of_coords hq0
  have hJm : ∀ j, e j = 0 → C.co x j 0 ∈ (Finset.univ.filter (fun j => e j = 0)).image (fun j => C.co x j 0) :=
    fun j hj => Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩
  have hJ : ∀ c ∈ (Finset.univ.filter (fun j => e j = 0)).image (fun j => C.co x j 0),
      ‖c‖ ≤ 1 ∧ ‖x₀ - c‖ = 1 ∧ ‖a₀ - c‖ = 1 := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
    have hj' := (Finset.mem_filter.1 hj).2
    exact ⟨(constant_terms_on_curve_mod_maximal_ideal C H j hj').1, hX₀ j hj', hXa j hj'⟩
  obtain ⟨m, hm, hmx, hma, hf, hmJ, hT, hSs, hh⟩ := exists_unit_values_translate_polynomials _ h2 hla hx₀ hy₀ ex ha₀ hb₀ ea hJ
  obtain ⟨n, hn⟩ := IsAlgClosed.exists_pow_nat_eq (m * (m - 1) * (m - la)) (by norm_num : 0 < 2)
  have hn1 : ‖n‖ = 1 := by
    have : ‖n‖ ^ 2 = 1 := by rw [← norm_pow, hn, hf]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  have hn0 : 2 * n ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [norm_mul, h2, hn1, norm_zero] at this
    norm_num at this
  obtain ⟨Pm, hPm⟩ := exists_point_of_two_mul_ne_zero hn hn0
  have hmx0 : m ≠ x₀ := fun h => by rw [h, sub_self, norm_zero] at hmx; exact zero_ne_one hmx
  have hma0 : a₀ ≠ m := fun h => by rw [h, sub_self, norm_zero] at hma; exact zero_ne_one hma
  obtain ⟨xt, yt, hCt, hxt⟩ : ∃ xt yt, HasAffineCoordinates₂ (Pm + -p₀) xt yt ∧ xt = ((n - -y₀) / (m - x₀)) ^ 2 + (1 + la) - m - x₀ :=
    ⟨_, _, coords_add_chord hPm (coords_neg hp0) hmx0, rfl⟩
  obtain ⟨xs, ys, hCs, hxs⟩ : ∃ xs ys, HasAffineCoordinates₂ (q₀ + -Pm) xs ys ∧ xs = ((b₀ - -n) / (a₀ - m)) ^ 2 + (1 + la) - a₀ - m :=
    ⟨_, _, coords_add_chord hq0 (coords_neg hPm) hma0, rfl⟩
  have hxs' : xs = ((n - -b₀) / (m - a₀)) ^ 2 + (1 + la) - m - a₀ := by
    rw [hxs, div_pow, div_pow, show (a₀ - m) ^ 2 = (m - a₀) ^ 2 by ring, show (b₀ - -n) ^ 2 = (n - -b₀) ^ 2 by ring]
    ring
  have hxtl0 := norm_x_sub_point_le_one hla.le hx₀ hy₀.le hm hn1.le hmx
  have hxsl0 := norm_x_sub_point_le_one hla.le ha₀ hb₀.le hm hn1.le hma
  have hTn : ∀ c ∈ insert x₀ (insert 0 (insert 1 (insert la
      ((Finset.univ.filter (fun j => e j = 0)).image (fun j => C.co x j 0))))), ‖c‖ ≤ 1 := by
    intro c hc
    simp only [Finset.mem_insert] at hc
    rcases hc with rfl | rfl | rfl | rfl | hc
    exacts [hx₀, by simp, norm_one.le, hla.le, (hJ c hc).1]
  have hxtc : ∀ c ∈ insert x₀ (insert 0 (insert 1 (insert la
      ((Finset.univ.filter (fun j => e j = 0)).image (fun j => C.co x j 0))))), ‖xt - c‖ = 1 := fun c hc => by
    rw [hxt]
    exact norm_x_sub_eq_one_of_translateValuePolynomial h2 hmx hn ex hxtl0 (hTn c hc) hn1.le hy₀.le (hT c hc)
  have hxsc : ∀ c ∈ insert 0 (insert 1 (insert la
      ((Finset.univ.filter (fun j => e j = 0)).image (fun j => C.co x j 0)))), ‖xs - c‖ = 1 := fun c hc => by
    rw [hxs']
    exact norm_x_sub_eq_one_of_translateValuePolynomial h2 hma hn ea hxsl0 (hTn c (Finset.mem_insert_of_mem hc)) hn1.le hb₀.le (hSs c hc)
  have hxsm : ‖xs - m‖ = 1 := by
    rw [hxs']
    exact norm_x_sub_eq_one_of_translateFixedPolynomial h2 hma hn ea hxsl0 hm hn1.le hb₀.le hh
  have hyt : ‖yt‖ = 1 := norm_y_eq_one_of_legendre_factors (legendre_equation_of_coords hCt) (by simpa using hxtc 0 (by simp))
    (hxtc 1 (by simp)) (hxtc la (by simp))
  have hys : ‖ys‖ = 1 := norm_y_eq_one_of_legendre_factors (legendre_equation_of_coords hCs) (by simpa using hxsc 0 (by simp))
    (hxsc 1 (by simp)) (hxsc la (by simp))
  have hbpm : IsChordBasePoint C x e m n := ⟨hm, fun j hj => hmJ _ (hJm j hj), hn1⟩
  have hbpt : IsChordBasePoint C x e xt yt := ⟨by rw [hxt]; exact hxtl0, fun j hj => hxtc _ (by simp [hJm j hj]), hyt⟩
  have hbps : IsChordBasePoint C x e xs ys := ⟨by rw [hxs']; exact hxsl0, fun j hj => hxsc _ (by simp [hJm j hj]), hys⟩
  have hxt0 : ‖xt - x₀‖ = 1 := hxtc x₀ (Finset.mem_insert_self _ _)
  have ht3 : ((yt - y₀) / (xt - x₀)) ^ 2 + (1 + la) - x₀ - xt = m := by
    have hne : x₀ ≠ xt := fun h => by rw [← h, sub_self, norm_zero] at hxt0; exact zero_ne_one hxt0
    have hadd := coords_add_chord hp0 hCt hne
    rw [show p₀ + (Pm + -p₀) = Pm by abel] at hadd
    have := (coords_unique₂ hadd hPm).1
    rwa [← neg_sub yt y₀, ← neg_sub xt x₀, neg_div_neg_eq] at this
  have hs3 : ((ys - n) / (xs - m)) ^ 2 + (1 + la) - m - xs = a₀ := by
    have hne : m ≠ xs := fun h => by rw [← h, sub_self, norm_zero] at hxsm; exact zero_ne_one hxsm
    have hadd := coords_add_chord hPm hCs hne
    rw [show Pm + (q₀ + -Pm) = q₀ by abel] at hadd
    have := (coords_unique₂ hadd hq0).1
    rwa [← neg_sub ys n, ← neg_sub xs m, neg_div_neg_eq] at this
  have hgt1 : IsTranslationPoint C x y e x₀ y₀ xt yt := ⟨hbpt, hxt0, fun j hj => by
    obtain ⟨hX, hY, hXY⟩ := constant_terms_on_curve_mod_maximal_ideal C H j hj
    exact norm_chord_line_eval_eq_one ex (legendre_equation_of_coords hCt) hxt0 hx₀ hy₀.le hyt.le hX hY hXY (hX₀ j hj) (hbpt.2.1 j hj)
      (by rw [ht3]; exact hbpm.2.1 j hj)⟩
  have hgt2 : IsTranslationPoint C x y e m n xs ys := ⟨hbps, hxsm, fun j hj => by
    obtain ⟨hX, hY, hXY⟩ := constant_terms_on_curve_mod_maximal_ideal C H j hj
    exact norm_chord_line_eval_eq_one hn (legendre_equation_of_coords hCs) hxsm hm hn1.le hys.le hX hY hXY (hbpm.2.1 j hj) (hbps.2.1 j hj)
      (by rw [hs3]; exact hXa j hj)⟩
  refine ⟨Pm + -p₀, xt, yt, m, n, xs, ys, hCt, ?_, hbpm, hgt1, ?_, hgt2⟩
  · rw [show p₀ + (Pm + -p₀) = Pm by abel]; exact hPm
  · rw [show q₀ - (p₀ + (Pm + -p₀)) = q₀ + -Pm by abel]; exact hCs

end PadicSections.G.LocalCurveModels
