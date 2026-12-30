import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.ConstantNorms
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

theorem pointsAtApproxPower_of (hG1 : G1) : PointsAtApproxPower := by
  intro l f r _ k ρ R Ω κ _ _ _ P b a ε E S x' y' e hSh j w hw0 hw
  obtain ⟨hla1, hla2, h2n, hD⟩ := constant_norms_and_sub_mem_nearOrigin_iff hG1 E
  obtain ⟨hl2, -, hlaq2, -, -, -, hGa⟩ := E.ok
  have hp : l.Prime := Fact.out
  have hlρ : ‖(l : ℂ_[l])‖ ≤ ρ := by
    have h2 := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
    rw [show ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) by simp, Padic.norm_p] at h2
    rw [h2]; exact P.ul.2.2.1
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hlρ
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hodd : Odd (l ^ (2 * f)) := (hp.odd_of_ne_two hl2).pow
  have hlaq : (E.la : ℂ_[l]) ^ l ^ (2 * f) = E.la :=
    pow_pow_two_mul_eq_self₃ (by exact_mod_cast congrArg Subtype.val hlaq2) f
  have norms_le_uniformBound : ∀ {δ : ℝ}, δ < 1 → ∀ {D : Pt E.la.1} {x y : ℂ_[l]}, D ∈ NearOriginSubgroup E.la.1 δ → HasAffineCoordinates₂ D x y → 1 < ‖x‖ :=
    fun hδ _ _ _ hDe hC => one_lt_norm_x_of_mem_nearOriginSubgroup₃ hD h2n hla1 hla2 hδ hDe hC
  have hEbd : ∀ δ ≥ (0 : ℝ), ∀ g ∈ E.C.toCe.G δ, E.γ g ∈ NearOriginSubgroup E.la.1 δ := fun δ hδ g hg => by
    have h5 := hGa.2.2.1 δ hδ
    have h6 : E.γ g ∈ E.γ '' (E.C.toCe.G δ : Set _) := ⟨g, hg, rfl⟩
    rw [h5] at h6
    exact h6
  have hγ0 : E.γ 0 = 0 := by
    have h := hGa.2.1 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at h
    have h2 : E.γ 0 + 0 = E.γ 0 + E.γ 0 := by rw [add_zero]; exact h
    exact (add_left_cancel h2).symm
  have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
  subst hj
  have hptU : U1 (E.C.pt 0 w) := lt_of_le_of_lt (norm_pt_sub_one_le E.C.toLr 0 w) hw
  have hPE : E.γ (E.C.toCe.cl (E.C.pt 0 w)) ∈ NearOriginSubgroup E.la.1 ‖w‖ :=
    hEbd _ (norm_nonneg _) _ (AddSubgroup.subset_closure ⟨_, ⟨hptU, norm_pt_sub_one_le E.C.toLr 0 w⟩, rfl⟩)
  obtain ⟨xP, yP, hCP, hxP⟩ := hGa.2.2.2 w hw0 hw
  have hxP1 := norms_le_uniformBound hw hPE hCP
  have hx'1 : ‖x'‖ ≤ 1 := hSh.2.2.1
  have hk : ∀ j n, S.C.co x' j n ∈ k.1 := fun j n => ((hSh.2.2.2.2.2 j).1 n).1
  obtain ⟨x₀, hx₀1, hx₀s⟩ := exists_norm_sub_eq_one_forall_mem (insert 0 (insert 1 (insert (E.la : ℂ_[l])
      ((Finset.univ.filter fun j => e j = 0).image fun j => S.C.co x' j 0)))) (by
      intro c hc
      rcases Finset.mem_insert.1 hc with h | hc
      · rw [h, norm_zero]; exact zero_le_one
      rcases Finset.mem_insert.1 hc with h | hc
      · rw [h, norm_one]
      rcases Finset.mem_insert.1 hc with h | hc
      · rw [h, hla1]
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
      exact norm_coeff_le_one_of_norm_le_one S.C hx'1 j 0)
  have hx00 : ‖x₀‖ = 1 := by
    have h3 := hx₀s 0 (Finset.mem_insert_self _ _); rwa [sub_zero] at h3
  have hx01 : ‖x₀ - 1‖ = 1 := hx₀s 1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hx0l : ‖x₀ - E.la‖ = 1 := hx₀s _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hf0 : ‖x₀ * (x₀ - 1) * (x₀ - E.la)‖ = 1 := by rw [norm_mul, norm_mul, hx00, hx01, hx0l]; norm_num
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (x₀ * (x₀ - 1) * (x₀ - E.la)) two_pos
  have hy01 : ‖y₀‖ = 1 := by
    have h3 := congrArg norm hy₀
    rw [norm_pow, hf0] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  obtain ⟨p₀, hC0⟩ := exists_point_of_legendre_equation₂ h2n hla1 hla2 hy₀
  have hO : IsAwayFromConstantTerms S x' e x₀ := ⟨hx₀1, fun j hj => hx₀s _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩))))⟩
  obtain ⟨x₁, y₁, hC1⟩ : ∃ x₁ y₁, HasAffineCoordinates₂ (p₀ + E.γ (E.C.toCe.cl (E.C.pt 0 w))) x₁ y₁ := by
    cases hp1 : p₀ + E.γ (E.C.toCe.cl (E.C.pt 0 w)) with
    | zero =>
      exfalso
      have hPn : E.γ (E.C.toCe.cl (E.C.pt 0 w)) = -p₀ := eq_neg_of_add_eq_zero_right hp1
      have h3 := norms_le_uniformBound hw hPE (show HasAffineCoordinates₂ (E.γ (E.C.toCe.cl (E.C.pt 0 w))) x₀ (-y₀) by rw [hPn]; exact coords_neg₂ hC0)
      linarith
    | some x₁ y₁ hn1 => exact ⟨x₁, y₁, hn1, rfl⟩
  have hcl := (hD ‖w‖ hw p₀ _ x₀ y₀ x₁ y₁ hC0 hC1 hx₀1 (norm_nonneg _)).1 (by rw [sub_add_cancel_left]; exact neg_mem hPE)
  have hx10 : ‖x₁ - x₀‖ < 1 := by rw [norm_sub_rev]; exact lt_of_le_of_lt hcl.1 hw
  have hy10 : ‖y₁ - y₀‖ < 1 := by rw [norm_sub_rev]; exact lt_of_le_of_lt hcl.2 hw
  have hx11 : ‖x₁‖ ≤ 1 := by
    have e2 : x₁ = (x₁ - x₀) + x₀ := by ring
    rw [e2]; exact padicComplex_norm_add_le₂ hx10.le hx₀1
  have hy11 : ‖y₁‖ = 1 := norm_eq_one_of_norm_sub_lt_one₄ hy01 hy10
  have hB : ‖y₁ + y₀‖ = 1 := padicComplex_norm_add_eq_one_of_near hl2 hy01 hy10
  have hB0 : y₁ + y₀ ≠ 0 := fun h => by rw [h, norm_zero] at hB; exact zero_ne_one hB
  have e0 := legendre_equation_of_coords₂ hC0
  have e1 := legendre_equation_of_coords₂ hC1
  have hyp520 : x₁ ≠ x₀ := by
    intro hxx
    have hyy : y₁ = y₀ := sqrt_eq_of_norm_sub_lt_one hl2 hy01 hy10 e0 (by rw [← hxx]; exact e1)
    have h3 : p₀ + E.γ (E.C.toCe.cl (E.C.pt 0 w)) = p₀ := point_eq_of_coords_eq₂ hC1 (by rw [hxx, hyy]; exact hC0)
    have hP0 : E.γ (E.C.toCe.cl (E.C.pt 0 w)) = 0 := by simpa using h3
    rw [hP0] at hCP
    obtain ⟨_, h4⟩ := hCP
    cases h4
  have hD1 := coords_sub_chord hC1 hC0 hyp520
  rw [add_sub_cancel_left] at hD1
  obtain ⟨hXe, hYe⟩ := coords_unique₃ hCP hD1
  have hα1 : ‖(x₁ - x₀) / (y₁ + y₀)‖ < 1 := by rw [norm_div, hB, div_one]; exact hx10
  have h2x : ∀ x : ℂ_[l], ‖x‖ ≤ 1 → ‖x + x‖ ≤ 1 := fun x hx => padicComplex_norm_add_le₂ hx hx
  have hcn : ∀ u v : ℂ_[l], ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖1 + (E.la : ℂ_[l]) - 2 * u - v‖ ≤ 1 := fun u v hu hv => by
    rw [show 1 + (E.la : ℂ_[l]) - 2 * u - v = 1 + E.la + -(u + u) + -v by ring]
    exact padicComplex_norm_add_le₂ (padicComplex_norm_add_le₂ (padicComplex_norm_add_le₂ norm_one.le hla1.le) (by rw [norm_neg]; exact h2x u hu)) (by rw [norm_neg]; exact hv)
  have hcn1 : ∀ u v : ℂ_[l], ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖1 + (E.la : ℂ_[l]) - u - v‖ ≤ 1 := fun u v hu hv => by
    rw [show 1 + (E.la : ℂ_[l]) - u - v = 1 + E.la + -u + -v by ring]
    exact padicComplex_norm_add_le₂ (padicComplex_norm_add_le₂ (padicComplex_norm_add_le₂ norm_one.le hla1.le) (by rw [norm_neg]; exact hu)) (by rw [norm_neg]; exact hv)
  have hDn := norm_one_add_sq_mul_add_mul_cube_eq_one (hcn x₁ x₀ hx11 hx₀1) hy11.le hα1
  have hDn0 : 1 + ((x₁ - x₀) / (y₁ + y₀)) ^ 2 * (1 + (E.la : ℂ_[l]) - 2 * x₁ - x₀) + y₁ * ((x₁ - x₀) / (y₁ + y₀)) ^ 3 ≠ 0 :=
    fun h => by rw [h, norm_zero] at hDn; exact zero_ne_one hDn
  have hpar := chordParameter_eq_of_slope (lam := (E.la : ℂ_[l])) rfl hyp520 hB0 hDn0
  have hyP0 : yP ≠ 0 := fun h => by rw [h, mul_zero] at hxP; rw [hxP, norm_zero] at hxP1; linarith
  have hwR : w = (x₁ - x₀) / (y₁ + y₀) * (1 + (1 + (E.la : ℂ_[l]) - x₁ - x₀) * ((x₁ - x₀) / (y₁ + y₀)) ^ 2) /
      (1 + ((x₁ - x₀) / (y₁ + y₀)) ^ 2 * (1 + (E.la : ℂ_[l]) - 2 * x₁ - x₀) + y₁ * ((x₁ - x₀) / (y₁ + y₀)) ^ 3) := by
    have h5 : w = -xP / yP := by rw [hxP]; field_simp
    rw [h5, hXe, hYe]; exact hpar
  obtain ⟨y₀', hy₀'e, hy₀'c, hy₀'1⟩ := exists_point_near_frobenius_power hlρ hodd hρ0 hρ1 h2n hlaq hla1.le hx₀1 hy01 e0
  obtain ⟨y₁', hy₁'e, hy₁'c, hy₁'1⟩ := exists_point_near_frobenius_power hlρ hodd hρ0 hρ1 h2n hlaq hla1.le hx11 hy11 e1
  obtain ⟨p₀', hC0'⟩ := exists_point_of_legendre_equation₂ h2n hla1 hla2 hy₀'e
  obtain ⟨p₁', hC1'⟩ := exists_point_of_legendre_equation₂ h2n hla1 hla2 hy₁'e
  have hO' := isAwayFromConstantTerms_pow P S x' hx'1 hk e hlρ hodd hO
  have hx0q : ‖x₀ ^ l ^ (2 * f)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx₀1
  have hx10' : ‖x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)‖ < 1 := lt_of_le_of_lt (ultrametric_norm_pow_sub_pow_le hx11 hx₀1 _) hx10
  have hy10' : ‖y₁' - y₀'‖ < 1 := by
    have e2 : y₁' - y₀' = (y₁' - y₁ ^ l ^ (2 * f)) + ((y₁ ^ l ^ (2 * f) - y₀ ^ l ^ (2 * f)) + -(y₀' - y₀ ^ l ^ (2 * f))) := by ring
    rw [e2]
    refine lt_of_le_of_lt (padicComplex_norm_add_le₂ (hy₁'c.trans (le_max_left ρ ‖y₁ - y₀‖)) (padicComplex_norm_add_le₂
      ((ultrametric_norm_pow_sub_pow_le hy11.le hy01.le _).trans (le_max_right _ _)) (by rw [norm_neg]; exact hy₀'c.trans (le_max_left _ _))))
      (max_lt hρ1 hy10)
  have hα' := norm_chord_slope_sub_pow_le hl2 (2 * f) hlρ hx₀1 hy01 hy₀'1 hx10 hy10 hx10' hy10' (by rw [sub_self, norm_zero]; exact hρ0)
    hy₀'c (by rw [sub_self, norm_zero]; exact hρ0) hy₁'c
  have hB' : ‖y₁' + y₀'‖ = 1 := padicComplex_norm_add_eq_one_of_near hl2 hy₀'1 hy10'
  have hB0' : y₁' + y₀' ≠ 0 := fun h => by rw [h, norm_zero] at hB'; exact zero_ne_one hB'
  have hα1' : ‖(x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) / (y₁' + y₀')‖ < 1 := by rw [norm_div, hB', div_one]; exact hx10'
  have hR := isApproxFrobeniusPower_chordParameter hlρ hodd hρ0 hlaq hla1.le ⟨hα1.le, hα1'.le, hα'⟩ (isApproxFrobeniusPower_pow hρ0 hx₀1) (isApproxFrobeniusPower_pow hρ0 hx11)
    ⟨hy11.le, hy₁'1.le, hy₁'c⟩ hα1 hα1'
  rw [← hwR] at hR
  by_cases hxx' : x₁ ^ l ^ (2 * f) = x₀ ^ l ^ (2 * f)
  · have hyy' : y₁' = y₀' := sqrt_eq_of_norm_sub_lt_one hl2 hy₀'1 hy10' hy₀'e (by rw [← hxx']; exact hy₁'e)
    have hpp : p₁' = p₀' := point_eq_of_coords_eq₂ hC1' (by rw [hxx', hyy']; exact hC0')
    have h6 := hR.2.2
    rw [show (x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) / (y₁' + y₀') = 0 by rw [hxx', sub_self, zero_div]] at h6
    simp only [zero_mul, zero_div] at h6
    refine ⟨0, by simp, h6, p₀, _, p₀', p₁', x₀, y₀, x₁, y₁, x₀ ^ l ^ (2 * f), y₀', x₁ ^ l ^ (2 * f), y₁', hC0, hC1, hC0', hC1', hO, hO',
      hy01, hy₀'1, hx10, hy10, hx10', hy10', by rw [add_sub_cancel_left, sub_self]; exact zero_mem _, ?_,
      by rw [sub_self, norm_zero]; exact hρ0, hy₀'c, by rw [sub_self, norm_zero]; exact hρ0, hy₁'c⟩
    rw [hpp, sub_self, laurent_discPoint_zero, class_one_eq_zero, hγ0, sub_zero]
    exact zero_mem _
  · have hD1' := coords_sub_chord hC1' hC0' hxx'
    have hDn' := norm_one_add_sq_mul_add_mul_cube_eq_one (hcn (x₁ ^ l ^ (2 * f)) (x₀ ^ l ^ (2 * f)) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx11) hx0q) hy₁'1.le hα1'
    have hDn0' : 1 + ((x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) / (y₁' + y₀')) ^ 2 * (1 + (E.la : ℂ_[l]) - 2 * x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f))
        + y₁' * ((x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) / (y₁' + y₀')) ^ 3 ≠ 0 :=
      fun h => by rw [h, norm_zero] at hDn'; exact zero_ne_one hDn'
    have hpar' := chordParameter_eq_of_slope (lam := (E.la : ℂ_[l])) rfl hxx' hB0' hDn0'
    have hNn' := norm_one_add_mul_sq_eq_one₂ (hcn1 (x₁ ^ l ^ (2 * f)) (x₀ ^ l ^ (2 * f)) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx11) hx0q) hα1'
    have hα0' : (x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) / (y₁' + y₀') ≠ 0 := div_ne_zero (sub_ne_zero.2 hxx') hB0'
    set w' : ℂ_[l] := (x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) / (y₁' + y₀') * (1 + (1 + (E.la : ℂ_[l]) - x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) *
        ((x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) / (y₁' + y₀')) ^ 2) / (1 + ((x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) / (y₁' + y₀')) ^ 2 *
        (1 + (E.la : ℂ_[l]) - 2 * x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) + y₁' * ((x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) / (y₁' + y₀')) ^ 3)
      with hw'def
    have hw'n : ‖w'‖ = ‖(x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) / (y₁' + y₀')‖ := by
      rw [hw'def, norm_div, norm_mul, hDn', div_one, hNn', mul_one]
    have hw'1 : ‖w'‖ < 1 := by rw [hw'n]; exact hα1'
    have hw0' : w' ≠ 0 := fun h => by rw [h, norm_zero] at hw'n; exact hα0' (norm_eq_zero.1 hw'n.symm)
    obtain ⟨xQ, yQ, hCQ, hxQ⟩ := hGa.2.2.2 w' hw0' hw'1
    have hptU' := lt_of_le_of_lt (norm_pt_sub_one_le E.C.toLr 0 _) hw'1
    have hQE := hEbd _ (norm_nonneg _) _ (AddSubgroup.subset_closure ⟨_, ⟨hptU', norm_pt_sub_one_le E.C.toLr 0 _⟩, rfl⟩)
    have hxQ1 := norms_le_uniformBound hw'1 hQE hCQ
    have hmax : max ‖x₀ ^ l ^ (2 * f) - x₁ ^ l ^ (2 * f)‖ ‖y₀' - y₁'‖ < 1 :=
      max_lt (by rw [norm_sub_rev]; exact hx10') (by rw [norm_sub_rev]; exact hy10')
    have hcl' := (hD _ hmax p₀' p₁' _ _ _ _ hC0' hC1' hx0q (le_max_of_le_left (norm_nonneg _))).2 ⟨le_max_left _ _, le_max_right _ _⟩
    have hD'E : p₁' - p₀' ∈ NearOriginSubgroup E.la.1 (max ‖x₀ ^ l ^ (2 * f) - x₁ ^ l ^ (2 * f)‖ ‖y₀' - y₁'‖) := by
      have h7 := neg_mem hcl'; rwa [neg_sub] at h7
    have hX'1 := norms_le_uniformBound hmax hD'E hD1'
    have hY'0 : -(((y₁' + y₀') / (x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f))) * ((((y₁' + y₀') / (x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f))) ^ 2 +
        (1 + (E.la : ℂ_[l])) - x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) - x₁ ^ l ^ (2 * f)) + y₁') ≠ 0 := by
      intro h
      rw [h, div_zero] at hpar'
      exact hw0' hpar'.symm
    have hX'w : ((y₁' + y₀') / (x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f))) ^ 2 + (1 + (E.la : ℂ_[l])) - x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f) =
        -w' * -(((y₁' + y₀') / (x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f))) * ((((y₁' + y₀') / (x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f))) ^ 2 +
        (1 + (E.la : ℂ_[l])) - x₁ ^ l ^ (2 * f) - x₀ ^ l ^ (2 * f)) - x₁ ^ l ^ (2 * f)) + y₁') := by
      rw [← hpar', neg_div, neg_neg, div_mul_cancel₀ _ hY'0]
    have heq := point_eq_of_parameter_eq_of_one_lt_norm hla1 hCQ hD1' hw0' hxQ hX'w hxQ1 hX'1
    refine ⟨w', hw'1, hR.2.2, p₀, _, p₀', p₁', x₀, y₀, x₁, y₁, x₀ ^ l ^ (2 * f), y₀', x₁ ^ l ^ (2 * f), y₁', hC0, hC1, hC0', hC1', hO, hO',
      hy01, hy₀'1, hx10, hy10, hx10', hy10', by rw [add_sub_cancel_left, sub_self]; exact zero_mem _, by rw [← heq, sub_self]; exact zero_mem _,
      by rw [sub_self, norm_zero]; exact hρ0, hy₀'c, by rw [sub_self, norm_zero]; exact hρ0, hy₁'c⟩

end PadicSections.G.LocalCurveModels
